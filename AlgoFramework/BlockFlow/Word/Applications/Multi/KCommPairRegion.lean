import BlockFlow.Word.Applications.Multi.KCommPairMath

/-!
# General Directed `(s_i, t_i)`-Pair `k`-Commodity Flow: Compiled Solver (`Multi/KCommPairRegion.lean`)

Compiles and verifies the complete word-RAM solver for `KCommodityPairInput` by reusing
`KMultiBFS` (`buildCSRKeepRegion`, `runBFSKeepRegion`), `KMultiFlow` (`prepAllCommsKeepRegion`),
and `High.highSolverRegion`:

1. `pairToMultiRawKeepRegion` (`O(m + k + 1)`): slices `Code.encode d.sections` to the exact
   3-section `Code.encode d.toMultiflow.sections` prefix so `prepAllCommsKeepRegion` and
   `prepAllComms_spec` apply directly with zero duplication.
2. `pairAugmentStartFlowKeepRegion` (`O(k · (n + m) + 1)`): in the all-active case (`A_cnt = k`),
   runs one forward BFS per commodity and pushes `m - kepts[i]` along the parent path from
   `sink i` back to `src i`, yielding an integer starting flow `sf2` satisfying `PairStartSpec`
   (routing exactly `m` units per commodity with `1 ≤ sf2[i*m + e] ≤ 3*m + 1` on `E_i`).
3. `kPairEmitHighKeepRegion` (`O(k · (n + m) + log(m + 2) + 1)`): emits
   `Code.encode (PublicInput.encode (kPairToHigh ...))` via a single `OwnedTabulate`.
4. `kPairScatterPostRegion` (`O(k · m + 1)`): scatters the `M_keep` solved edge flows back into
   the `k * m`-length output list (preserving `denom` identically).
5. `kCommodityPairSolverRegion (a : ℕ)` & `tKCommodityPair (a : ℕ) : TKCommodityPair a`:
   composes all stages with `highSolverRegion a` and lifts via `solvesNearLinear_of_region`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Setup
open BlockFlow.Word.Applications
open BlockFlow.Word.Applications.Direct

/-! ## 1. `O(m + k + 1)` Prefix Slicer `pairToMultiRawKeepRegion` -/

private def pairToMultiWord (x : List ℕ × ℕ) (idx : ℕ) : ℕ :=
  if idx = 0 then 3 else x.1.getD idx 0

private def pairToMultiLen (x : List ℕ × ℕ) : ℕ := x.2

private def pairToMultiKeepFn (z : (List ℕ × ℕ) × ℕ) : ((List ℕ × ℕ) × ℕ) × ℕ :=
  (z, pairToMultiWord z.1 z.2)

private noncomputable def pairToMultiKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ) × ℕ => (z, pairToMultiWord z.1 z.2)) :=
  (verified_action(pairToMultiKeepFn)).congr (fun _ => rfl)

private noncomputable def pairToMultiKeepTree :
    InvariantProgram pairToMultiKeepRegion.plan.kernel := .infer _

private noncomputable def pairToMultiKeepBound :
    OutputBound (fun z : (List ℕ × ℕ) × ℕ => (z, pairToMultiWord z.1 z.2)) :=
  Classical.choice
    (pairToMultiKeepRegion.code.outputBound (ht := pairToMultiKeepRegion.growth)
      pairToMultiKeepRegion.plan.correct)

private noncomputable def pairToMultiTabPlan :
    Algorithm (fun x : List ℕ × ℕ =>
      (x, (List.range (pairToMultiLen x)).map (pairToMultiWord x))) :=
  OwnedTabulate.plan pairToMultiWord pairToMultiKeepRegion.plan pairToMultiLen

private instance : Growth pairToMultiTabPlan.cost := by
  letI := pairToMultiKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ =>
    pairToMultiLen x + 1 +
      OwnedTabulate.traverseWork pairToMultiWord pairToMultiKeepRegion.plan pairToMultiLen x)
  unfold OwnedTabulate.traverseWork pairToMultiLen
  infer_instance

private noncomputable def pairToMultiTabTree : InvariantProgram pairToMultiTabPlan.kernel :=
  OwnedTabulate.tree pairToMultiWord pairToMultiKeepRegion.plan pairToMultiLen
    pairToMultiKeepRegion.code pairToMultiKeepTree pairToMultiKeepBound

private noncomputable def pairToMultiTabRegion :
    VerifiedRegion (fun x : List ℕ × ℕ =>
      (x, (List.range (pairToMultiLen x)).map (pairToMultiWord x))) :=
  VerifiedRegion.ofPlan pairToMultiTabPlan (compile_invariant_region(pairToMultiTabTree))

private def pairToMultiPrep (raw : List ℕ) : List ℕ × ℕ :=
  (raw, 9 + 4 * raw.getD 4 0 + 1 + 3 * raw.getD 5 0)

private def pairToMultiUnpack (z : (List ℕ × ℕ) × List ℕ) : List ℕ × List ℕ :=
  (z.2, z.1.1)

/-- Retaining slicer: `raw ↦ (pairToMultiRaw raw, raw)`. -/
def pairToMultiRawKeep (raw : List ℕ) : List ℕ × List ℕ :=
  (pairToMultiRaw raw, raw)

/-- Compiled `O(m + k + 1)` region computing `pairToMultiRawKeep`. -/
noncomputable def pairToMultiRawKeepRegion : VerifiedRegion pairToMultiRawKeep :=
  ((verified_action(pairToMultiPrep))
    |>.thenDo pairToMultiTabRegion
    |>.thenDo (verified_action(pairToMultiUnpack))).congr (fun _ => rfl)

theorem pairToMultiRawKeepRegion_cost (raw : List ℕ) :
    pairToMultiRawKeepRegion.plan.cost raw =
      6 * (9 + 4 * raw.getD 4 0 + 1 + 3 * raw.getD 5 0) + 6 := by
  have hc := ownedTabulate_action_cost pairToMultiLen pairToMultiWord pairToMultiKeepRegion.plan
    (fun _ => rfl) (pairToMultiPrep raw)
  change (1 + pairToMultiTabRegion.plan.cost (pairToMultiPrep raw)) + 1 = _
  have htab : pairToMultiTabRegion.plan.cost (pairToMultiPrep raw) =
      6 * (9 + 4 * raw.getD 4 0 + 1 + 3 * raw.getD 5 0) + 4 := hc
  rw [htab]
  omega

/-- Combined preprocessing: slice to `KMultiflow` prefix and run `prepAllComms`, retaining `raw`. -/
def pairPrepKeep (raw : List ℕ) : MultiPrepResult × List ℕ :=
  (prepAllComms (pairToMultiRaw raw), raw)

/-- Compiled `O(k · (n + m) + 1)` region computing `pairPrepKeep`. -/
noncomputable def pairPrepKeepRegion : VerifiedRegion pairPrepKeep :=
  ((pairToMultiRawKeepRegion
    |>.thenDo (prepAllCommsKeepRegion.first (List ℕ)))
    |>.thenDo (verified_action(fun z : (MultiPrepResult × List ℕ) × List ℕ => (z.1.1, z.2)))).congr
    (fun _ => rfl)

theorem pairPrepKeepRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    pairPrepKeepRegion.plan.cost raw ≤
      350 * (k * n + k * m + n + m + k + 1) + 25 * m + 20 * k + 300 := by
  intro n m k
  have h1 := pairToMultiRawKeepRegion_cost raw
  have h2 := prepAllCommsKeepRegion_cost (pairToMultiRaw raw)
  dsimp only at h2
  have h3 : (pairToMultiRaw raw).getD 3 0 = n := by
    unfold pairToMultiRaw; dsimp only
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp [n]
  have h4 : (pairToMultiRaw raw).getD 4 0 = m := by
    unfold pairToMultiRaw; dsimp only
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp [m]
  have h5 : (pairToMultiRaw raw).getD 5 0 = k := by
    unfold pairToMultiRaw; dsimp only
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    simp [k]
  rw [h3, h4, h5] at h2
  change (pairToMultiRawKeepRegion.plan.cost raw +
    prepAllCommsKeepRegion.plan.cost (pairToMultiRaw raw)) + 1 ≤ _
  omega

/-! ## 2. `O(k · (n + m) + 1)` Path Augmentation `pairAugmentStartFlowKeepRegion` -/

/-- Inner path-push countdown state:
`((rem, v, src, base, delta, cap), (raw, par, sf))`. -/
private abbrev PathPushState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def pathPushRem (s : PathPushState) : ℕ := s.1.1
private def pathPushFlag (s : PathPushState) : ℕ :=
  if s.1.2.1 = s.1.2.2.1 then 1 else 0

private def pathPushStep (s : PathPushState) : PathPushState :=
  let rem := s.1.1
  let v := s.1.2.1
  let src := s.1.2.2.1
  let base := s.1.2.2.2.1
  let delta := s.1.2.2.2.2.1
  let cap := s.1.2.2.2.2.2
  let raw := s.2.1
  let par := s.2.2.1
  let sf := s.2.2.2
  let e := par.getD v 0
  let u := raw.getD (9 + 4 * e + 1) 0
  let cur := sf.getD (base + e) 0 + delta
  let nxt := if cap < cur then cap else cur
  ((rem - 1, u, src, base, delta, cap), (raw, par, sf.set (base + e) nxt))

private noncomputable def pathPushStepRegion : VerifiedRegion pathPushStep :=
  verified_action(pathPushStep)

private noncomputable def pathPushProbe :
    CheckedProbe (Countdown.more pathPushRem pathPushFlag) :=
  compile_checked_probe(Countdown.more pathPushRem pathPushFlag)

private def pathPushBound :
    IterationBound (Kernel.call pathPushStep pathPushStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK m s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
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
    exact ⟨by simpa using h11, h121, h1221, h12221, h122221, h122222, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hrem, hv, hsrc, hbase, hdel, hcap, hraw, hpar, hsf⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmpos : 0 < m := by omega
    have hu_ok : SizeOK m (s.2.1.getD (9 + 4 * s.2.2.1.getD s.1.2.1 0 + 1) 0) := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.rowGet hraw (SizeOK.nat_iff.mpr hmpos)
    have hnxt_ok : SizeOK m (if s.1.2.2.2.2.2 < s.2.2.2.getD
        (s.1.2.2.2.1 + s.2.2.1.getD s.1.2.1 0) 0 + s.1.2.2.2.2.1 then
        s.1.2.2.2.2.2 else s.2.2.2.getD (s.1.2.2.2.1 + s.2.2.1.getD s.1.2.1 0) 0 + s.1.2.2.2.2.1) := by
      apply SizeOK.nat_iff.mpr
      split_ifs <;> omega
    exact ⟨SizeOK.nat_iff.mpr (by unfold pathPushStep; dsimp only; omega),
      hu_ok, hsrc, hbase, hdel, hcap, hraw, hpar, SizeOK.rowSet hsf hnxt_ok⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hrem, hv, hsrc, hbase, hdel, hcap, hraw, hpar, hsf⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hsrc.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hbase.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hdel.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hpar.widen (by omega), hsf.widen (by omega)⟩⟩⟩

private instance : Growth pathPushRem := by unfold pathPushRem; infer_instance

private noncomputable def pathPushLoopRegion :
    VerifiedRegion (Countdown.output pathPushRem pathPushFlag pathPushStep) :=
  VerifiedRegion.countdown pathPushRem pathPushFlag pathPushStep pathPushStepRegion pathPushProbe
    (fun _ _ => rfl) pathPushBound

private theorem pathPush_raw (k : ℕ) (s : PathPushState) :
    (Countdown.run pathPushFlag pathPushStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · exact ih (pathPushStep s)
    · rfl

private theorem pathPush_sf_sizeOK (B : ℕ) (k : ℕ) (s : PathPushState)
    (hcap : s.1.2.2.2.2.2 < B) (hsf : SizeOK B s.2.2.2) :
    SizeOK B (Countdown.run pathPushFlag pathPushStep k s).2.2.2 := by
  induction k generalizing s with
  | zero => exact hsf
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · apply ih (pathPushStep s) hcap
      unfold pathPushStep; dsimp only
      refine SizeOK.rowSet hsf (SizeOK.nat_iff.mpr ?_)
      split_ifs <;> omega
    · exact hsf

/-- Outer augmentation loop state: `((rem, i, n, m), (raw, fwdOff, fwdAdj), (kepts, sf))`. -/
private abbrev AugAllState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ)

private def augAllRem (s : AugAllState) : ℕ := s.1.1
private def augAllFlag (_ : AugAllState) : ℕ := 0

private def augAllStep (s : AugAllState) : AugAllState :=
  let rem := s.1.1
  let i := s.1.2.1
  let n := s.1.2.2.1
  let m := s.1.2.2.2
  let raw := s.2.1.1
  let fwdOff := s.2.1.2.1
  let fwdAdj := s.2.1.2.2
  let kepts := s.2.2.1
  let sf := s.2.2.2
  let o := 9 + 4 * m + 1 + 3 * i
  let src := raw.getD (o + 1) 0
  let sink := raw.getD (o + 2) 0
  let bfsF := runBFS (raw, n, m, 2, src, fwdOff, fwdAdj)
  let delta := m - kepts.getD i 0
  let st := Countdown.output pathPushRem pathPushFlag pathPushStep
    ((n, sink, src, i * m, delta, 3 * m + 2), (raw, bfsF.2.2.1, sf))
  ((rem - 1, i + 1, n, m), (raw, fwdOff, fwdAdj), (kepts, st.2.2.2))

private abbrev AugRest1 := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private abbrev AugRest2 := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ

private def augOpen (s : AugAllState) : BfsInput × AugRest1 :=
  let i := s.1.2.1
  let n := s.1.2.2.1
  let m := s.1.2.2.2
  let raw := s.2.1.1
  let o := 9 + 4 * m + 1 + 3 * i
  ((raw, n, m, 2, raw.getD (o + 1) 0, s.2.1.2.1, s.2.1.2.2), (s.1, s.2.2))

private def augToPush (z : (BfsOutput × (List ℕ × List ℕ × List ℕ)) × AugRest1) :
    PathPushState × AugRest2 :=
  let bfsF := z.1.1
  let raw := z.1.2.1
  let fwdOff := z.1.2.2.1
  let fwdAdj := z.1.2.2.2
  let sc := z.2.1
  let i := sc.2.1
  let n := sc.2.2.1
  let m := sc.2.2.2
  let kepts := z.2.2.1
  let sf := z.2.2.2
  let o := 9 + 4 * m + 1 + 3 * i
  let src := raw.getD (o + 1) 0
  let sink := raw.getD (o + 2) 0
  let delta := m - kepts.getD i 0
  (((n, sink, src, i * m, delta, 3 * m + 2), (raw, bfsF.2.2.1, sf)),
   (sc, (fwdOff, fwdAdj), kepts))

private def augClose (z : PathPushState × AugRest2) : AugAllState :=
  let st := z.1
  let sc := z.2.1
  let csrs := z.2.2.1
  let kepts := z.2.2.2
  ((sc.1 - 1, sc.2.1 + 1, sc.2.2.1, sc.2.2.2), (st.2.1, csrs.1, csrs.2), (kepts, st.2.2.2))

private noncomputable def augAllStepRegion : VerifiedRegion augAllStep :=
  ((((verified_action(augOpen))
    |>.thenDo (runBFSKeepRegion.first AugRest1))
    |>.thenDo (verified_action(augToPush)))
    |>.thenDo (pathPushLoopRegion.first AugRest2)
    |>.thenDo (verified_action(augClose))).congr (fun s => by
      dsimp only [augAllStep, augOpen, augToPush, augClose, runBFSKeep,
        Countdown.output, pathPushRem]
      have hraw := pathPush_raw s.1.2.2.1
        ((s.1.2.2.1,
          s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 2) 0,
          s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
          s.1.2.1 * s.1.2.2.2,
          s.1.2.2.2 - s.2.2.1.getD s.1.2.1 0,
          3 * s.1.2.2.2 + 2),
         (s.2.1.1,
          (runBFS (s.2.1.1, s.1.2.2.1, s.1.2.2.2, 2,
            s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
            s.2.1.2.1, s.2.1.2.2)).2.2.1,
          s.2.2.2))
      rw [hraw])

private theorem augAllStepRegion_cost (s : AugAllState) :
    augAllStepRegion.plan.cost s ≤ 28 * (s.1.2.2.1 + s.1.2.2.2 + 1) + 40 := by
  have hc1 := runBFSKeepRegion_cost (augOpen s).1
  dsimp only [augOpen] at hc1
  have hc2 := countdown_charge_le_const_one pathPushFlag pathPushStep s.1.2.2.1
    (augToPush (runBFSKeep (augOpen s).1, (augOpen s).2)).1
  change ((((1 + runBFSKeepRegion.plan.cost (augOpen s).1) + 1) +
    Countdown.metered pathPushRem pathPushFlag pathPushStep (fun _ => 1)
      (augToPush (runBFSKeep (augOpen s).1, (augOpen s).2)).1) + 1) ≤ _
  unfold Countdown.metered
  dsimp only [augOpen, augToPush, pathPushRem] at hc1 hc2 ⊢
  omega

private noncomputable def augAllProbe : CheckedProbe (Countdown.more augAllRem augAllFlag) :=
  compile_checked_probe(Countdown.more augAllRem augAllFlag)

private def augAllEnv : Envelope where
  eval m i := 3 * m + 2 * i + 4
  mono hm hi := by omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    exact Growth.add (f := fun x => 3 * f x + 2 * g x) (g := fun _ => 4)

private def augAllBound :
    IterationBound (Kernel.call augAllStep augAllStepRegion.plan.cost) where
  cap := augAllEnv
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK (3 * m + 3) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, h1221, h1222, h21, h221,
      h222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hrem, hi, hn, hm, hgr, hkp, hsf⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hiv := SizeOK.nat_iff.mp hi
    have hmv := SizeOK.nat_iff.mp hm
    have hsf' := pathPush_sf_sizeOK (3 * m + 3) s.1.2.2.1
      ((s.1.2.2.1,
        s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 2) 0,
        s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
        s.1.2.1 * s.1.2.2.2,
        s.1.2.2.2 - s.2.2.1.getD s.1.2.1 0,
        3 * s.1.2.2.2 + 2),
       (s.2.1.1,
        (runBFS (s.2.1.1, s.1.2.2.1, s.1.2.2.2, 2,
          s.2.1.1.getD (9 + 4 * s.1.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
          s.2.1.2.1, s.2.1.2.2)).2.2.1,
        s.2.2.2)) (by dsimp only; omega) hsf
    exact ⟨SizeOK.nat_iff.mpr (by unfold augAllStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold augAllStep; dsimp only; omega),
      hn, hm, hgr, hkp, hsf'⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hrem, hi, hn, hm, hgr, hkp, hsf⟩ := hst
    change SizeOK (3 * m + 2 * k + 4) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hn.widen (by omega), hm.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hgr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hkp.widen (by omega), hsf.widen (by omega)⟩⟩⟩

private instance : Growth augAllRem := by unfold augAllRem; infer_instance

private noncomputable def augAllLoopRegion :
    VerifiedRegion (Countdown.output augAllRem augAllFlag augAllStep) :=
  VerifiedRegion.countdown augAllRem augAllFlag augAllStep augAllStepRegion augAllProbe
    (fun _ _ => rfl) augAllBound

private theorem augAll_raw_kepts (k : ℕ) (s : AugAllState) :
    (Countdown.run augAllFlag augAllStep k s).2.1.1 = s.2.1.1 ∧
    (Countdown.run augAllFlag augAllStep k s).2.2.1 = s.2.2.1 := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · exact ih (augAllStep s)
    · exact ⟨rfl, rfl⟩

/-- Augment `prep`'s `startFlows` into `sf2` routing `m` units on every commodity `i < k`. -/
def pairAugmentSF (prep : MultiPrepResult) (raw : List ℕ) : List ℕ :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let fwd := buildCSR (raw, n, m, 1)
  let st := Countdown.output augAllRem augAllFlag augAllStep
    ((k, 0, n, m), (raw, fwd.1, fwd.2), (prep.2.2.1, prep.2.2.2.2.2.2))
  st.2.2.2

/-- Replace `prep`'s `startFlows` with `pairAugmentSF prep raw`, retaining `raw` with zero aliasing. -/
def pairAugmentKeep (inp : MultiPrepResult × List ℕ) : MultiPrepResult × List ℕ :=
  let prep := inp.1
  let raw := inp.2
  ((prep.1, (prep.2.1, prep.2.2.1, prep.2.2.2.1, prep.2.2.2.2.1, prep.2.2.2.2.2.1,
    pairAugmentSF prep raw)), raw)

private abbrev AugKeepRest :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def augKeep0 (inp : MultiPrepResult × List ℕ) :
    (List ℕ × ℕ × ℕ × ℕ) × (AugKeepRest × (List ℕ × List ℕ)) :=
  let prep := inp.1
  let raw := inp.2
  ((raw, raw.getD 3 0, raw.getD 4 0, 1),
   ((prep.1, (prep.2.1, prep.2.2.2.1, prep.2.2.2.2.1, prep.2.2.2.2.2.1)),
    (prep.2.2.1, prep.2.2.2.2.2.2)))

private def augKeep1
    (z : ((List ℕ × List ℕ) × List ℕ) × (AugKeepRest × (List ℕ × List ℕ))) :
    AugAllState × AugKeepRest :=
  let fwd := z.1.1
  let raw := z.1.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  (((k, 0, n, m), (raw, fwd.1, fwd.2), z.2.2), z.2.1)

private def augKeep2 (z : AugAllState × AugKeepRest) : MultiPrepResult × List ℕ :=
  let st := z.1
  let r := z.2
  ((r.1, (r.2.1, st.2.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, st.2.2.2)), st.2.1.1)

/-- Compiled `O(k · (n + m) + 1)` region computing `pairAugmentKeep` without aliasing. -/
noncomputable def pairAugmentKeepRegion : VerifiedRegion pairAugmentKeep :=
  ((((verified_action(augKeep0))
    |>.thenDo (buildCSRKeepRegion.first (AugKeepRest × (List ℕ × List ℕ))))
    |>.thenDo (verified_action(augKeep1)))
    |>.thenDo (augAllLoopRegion.first AugKeepRest)
    |>.thenDo (verified_action(augKeep2))).congr (fun inp => by
      dsimp only [pairAugmentKeep, pairAugmentSF, augKeep0, augKeep1, augKeep2, buildCSRKeep,
        Countdown.output, augAllRem]
      have h := augAll_raw_kepts (inp.2.getD 5 0)
        ((inp.2.getD 5 0, 0, inp.2.getD 3 0, inp.2.getD 4 0),
         (inp.2, (buildCSR (inp.2, inp.2.getD 3 0, inp.2.getD 4 0, 1)).1,
          (buildCSR (inp.2, inp.2.getD 3 0, inp.2.getD 4 0, 1)).2),
         (inp.1.2.2.1, inp.1.2.2.2.2.2.2))
      rw [h.1, h.2])

theorem pairAugmentKeepRegion_cost (inp : MultiPrepResult × List ℕ) :
    let n := inp.2.getD 3 0
    let m := inp.2.getD 4 0
    let k := inp.2.getD 5 0
    pairAugmentKeepRegion.plan.cost inp ≤
      80 * (k * n + k * m + n + m + k + 1) + 60 := by
  intro n m k
  have hcsr := buildCSRKeepRegion_cost (inp.2, n, m, 1)
  have hloop : ∀ (rem : ℕ) (s : AugAllState), s.1.2.2.1 = n → s.1.2.2.2 = m →
      Countdown.charge augAllFlag augAllStep augAllStepRegion.plan.cost rem s ≤
        rem * (28 * (n + m + 1) + 42) + 1 := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [Countdown.charge]
    | succ rem ih =>
      intro s hn hm
      simp only [Countdown.charge, augAllFlag, if_true]
      have hs := augAllStepRegion_cost s
      rw [hn, hm] at hs
      have hih := ih (augAllStep s) hn hm
      have hmul : (rem + 1) * (28 * (n + m + 1) + 42) =
          (28 * (n + m + 1) + 42) + rem * (28 * (n + m + 1) + 42) := by ring
      omega
  have hl := hloop k
    ((k, 0, n, m),
     (inp.2, (buildCSR (inp.2, n, m, 1)).1, (buildCSR (inp.2, n, m, 1)).2),
     (inp.1.2.2.1, inp.1.2.2.2.2.2.2)) rfl rfl
  change ((((1 + buildCSRKeepRegion.plan.cost (inp.2, n, m, 1)) + 1) +
    Countdown.metered augAllRem augAllFlag augAllStep augAllStepRegion.plan.cost _) + 1) ≤ _
  unfold Countdown.metered
  dsimp only [augKeep0, augKeep1, augAllRem, buildCSRKeep]
  have hdist : k * (28 * (n + m + 1) + 42) = 28 * (k * n) + 28 * (k * m) + 70 * k := by ring
  dsimp only [n, m, k] at hcsr hl hdist ⊢
  omega

/-! ### Proof of `PairStartSpec` for `pairAugmentSF` -/

private theorem inflow_update_edge {n m : ℕ} (G : Digraph n m) (f : Fin m → ℤ)
    (e₀ : Fin m) (delta : ℤ) (v : Fin n) :
    G.inflow (fun e => if e = e₀ then f e + delta else f e) v =
      G.inflow f v + (if G.head e₀ = v then delta else 0) -
        (if G.tail e₀ = v then delta else 0) := by
  unfold Digraph.inflow
  have h1 : ∀ e : Fin m,
      ((if G.head e = v then (if e = e₀ then f e + delta else f e) else 0) -
       (if G.tail e = v then (if e = e₀ then f e + delta else f e) else 0)) =
      ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) +
      (if e = e₀ then (if G.head e₀ = v then delta else 0) -
        (if G.tail e₀ = v then delta else 0) else 0) := by
    intro e
    by_cases he : e = e₀
    · subst he; split_ifs <;> ring
    · simp [he]
  simp_rw [h1, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ e₀]
  simp only [Finset.mem_univ, if_true]
  ring

private theorem inflow_nat_cast_real {n m : ℕ} (G : Digraph n m) (f : Fin m → ℕ) (v : Fin n) :
    G.inflow (fun e => (f e : ℝ)) v = ((G.inflow (R := ℤ) (fun e => (f e : ℤ)) v : ℤ) : ℝ) := by
  unfold Digraph.inflow
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

private theorem pairAugmentSF_spec (d : KCommodityPairData) (hv : d.Valid)
    {prep : MultiPrepResult} (hspec : MultiPrepSpec d.toMultiflow prep)
    (hAll : prep.1.1 = d.k) :
    PairStartSpec d prep (pairAugmentSF prep (Formalgo.Code.encode (Value := ℕ) d.sections)) := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hact := kPair_allActive_ids hv hspec hAll
  have hids := hact.1
  have hm : 1 ≤ d.m := hact.2.1
  have hhdr := kPairHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧ _ at hhdr
  have htail : ∀ e : Fin d.m, raw.getD (9 + 4 * e.val + 1) 0 = (d.tail e).val :=
    fun e => (kPairEdge_getD d e).1
  have hhead : ∀ e : Fin d.m, raw.getD (9 + 4 * e.val + 2) 0 = (d.head e).val :=
    fun e => (kPairEdge_getD d e).2.1
  have hcsr : CSRSpec d.tail (buildCSR (raw, d.n, d.m, 1)).1 (buildCSR (raw, d.n, d.m, 1)).2 :=
    buildCSR_spec raw 1 d.tail htail
  -- Single-commodity path-push correctness by strong induction on queue position `j`
  have hpush_comm : ∀ (i0 : Fin d.k) (sf_in : List ℕ),
      sf_in.length = d.k * d.m →
      (∀ e : Fin d.m, sf_in.getD (i0.val * d.m + e.val) 0 =
        prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0) →
      let bfsF := runBFS (raw, d.n, d.m, 2, (d.src i0).val,
        (buildCSR (raw, d.n, d.m, 1)).1, (buildCSR (raw, d.n, d.m, 1)).2)
      let delta := d.m - prep.2.2.1.getD i0.val 0
      let sf_out := (Countdown.output pathPushRem pathPushFlag pathPushStep
        ((d.n, (d.sink i0).val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
         (raw, bfsF.2.2.1, sf_in))).2.2.2
      sf_out.length = d.k * d.m ∧
      (∀ i' : Fin d.k, i' ≠ i0 → ∀ e : Fin d.m,
        sf_out.getD (i'.val * d.m + e.val) 0 = sf_in.getD (i'.val * d.m + e.val) 0) ∧
      (∀ e : Fin d.m,
        (0 < sf_out.getD (i0.val * d.m + e.val) 0 ↔
          0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0) ∧
        sf_out.getD (i0.val * d.m + e.val) 0 ≤ 3 * d.m + 1) ∧
      (∀ v : Fin d.n,
        d.graph.inflow (fun e => (sf_out.getD (i0.val * d.m + e.val) 0 : ℤ)) v =
          if v = d.sink i0 then (d.m : ℤ)
          else if v = d.src i0 then -(d.m : ℤ)
          else 0) := by
    intro i0 sf_in hslen hsf_in bfsF delta sf_out
    have hbfs : BFSSpec d.tail d.head (d.src i0) bfsF :=
      runBFS_spec raw (buildCSR (raw, d.n, d.m, 1)).1 (buildCSR (raw, d.n, d.m, 1)).2
        2 d.tail d.head (d.src i0) hcsr hhead
    have hact_i := hspec.active_flow i0.val (by omega)
    have hid_i : (⟨prep.2.1.getD i0.val 0, hspec.ids_lt i0.val (by omega)⟩ : Fin d.k) = i0 :=
      Fin.ext (hids i0.val i0.isLt)
    dsimp only [KCommodityPairData.toMultiflow] at hact_i
    rw [hid_i, hids i0.val i0.isLt] at hact_i
    obtain ⟨R, B, hRs, hRt, hBt, hRcl, hBcl, hsupp, hcons_i, hsrc_i, hsink_i⟩ := hact_i
    change ∀ v : Fin d.n, v ≠ d.src i0 → v ≠ d.sink i0 →
      d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℤ)) v = 0 at hcons_i
    change d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℤ)) (d.src i0) =
      -(prep.2.2.1.getD i0.val 0 : ℤ) at hsrc_i
    change d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℤ)) (d.sink i0) =
      (prep.2.2.1.getD i0.val 0 : ℤ) at hsink_i
    have hkp : 1 ≤ prep.2.2.1.getD i0.val 0 ∧ prep.2.2.1.getD i0.val 0 ≤ d.m :=
      hspec.kepts_pos i0.val (by omega)
    -- Every vertex in `bfsF`'s queue satisfies `R`
    have hqueue_R : ∀ j, (hj : j < bfsF.2.2.2) → R ⟨bfsF.2.1.getD j 0, hbfs.queue_lt j hj⟩ := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        by_cases hj0 : j = 0
        · subst hj0
          have hq0 : (⟨bfsF.2.1.getD 0 0, hbfs.queue_lt 0 hj⟩ : Fin d.n) = d.src i0 :=
            Fin.ext hbfs.queue_zero
          rw [hq0]; exact hRs
        · obtain ⟨e, _, hhe, j', hj'lt, hte⟩ := hbfs.parent_tree j (by omega) hj
          have hR_tail : R (d.tail e) := by
            have heq : d.tail e = ⟨bfsF.2.1.getD j' 0, hbfs.queue_lt j' (by omega)⟩ := Fin.ext hte
            rw [heq]; exact ih j' hj'lt (by omega)
          have heq_h : d.head e = ⟨bfsF.2.1.getD j 0, hbfs.queue_lt j hj⟩ := Fin.ext hhe
          rw [← heq_h]; exact hRcl e hR_tail
    -- `sink i0` is visited by `bfsF` (otherwise `R_bfs` separates `src` from `sink`, contradicting `kepts ≥ 1`)
    have hsink_vis : bfsF.1.getD (d.sink i0).val 0 = 1 := by
      by_contra hne
      have hcut := kMulti_cut_inflow_le_zero d.graph (d.src i0) (d.sink i0)
        (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℝ))
        (fun _ => Nat.cast_nonneg _)
        (fun v hvs hvt => by
          rw [inflow_nat_cast_real, hcons_i v hvs hvt]; simp)
        (by
          have h1 : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℝ)) (d.src i0) =
              -(prep.2.2.1.getD i0.val 0 : ℝ) := by
            rw [inflow_nat_cast_real, hsrc_i]; simp
          have h2 : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℝ)) (d.sink i0) =
              (prep.2.2.1.getD i0.val 0 : ℝ) := by
            rw [inflow_nat_cast_real, hsink_i]; simp
          rw [h1, h2])
        (fun v => bfsF.1.getD v.val 0 = 1) hbfs.vis_root hne hbfs.closed
      have h2 : d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℝ)) (d.sink i0) =
          (prep.2.2.1.getD i0.val 0 : ℝ) := by
        rw [inflow_nat_cast_real, hsink_i]; simp
      rw [h2] at hcut
      have hpos : (1 : ℝ) ≤ (prep.2.2.1.getD i0.val 0 : ℝ) := by exact_mod_cast hkp.1
      linarith
    obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := hbfs.vis_in_queue (d.sink i0) hsink_vis
    -- Strong induction on queue position `j`
    have hwalk : ∀ j, (hj : j < bfsF.2.2.2) →
        ∀ (rem : ℕ) (sf_cur : List ℕ),
          j ≤ rem →
          let vj : Fin d.n := ⟨bfsF.2.1.getD j 0, hbfs.queue_lt j hj⟩
          B vj →
          sf_cur.length = d.k * d.m →
          (∀ i' : Fin d.k, i' ≠ i0 → ∀ e : Fin d.m,
            sf_cur.getD (i'.val * d.m + e.val) 0 = sf_in.getD (i'.val * d.m + e.val) 0) →
          (∀ e : Fin d.m,
            (0 < sf_cur.getD (i0.val * d.m + e.val) 0 ↔
              0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0) ∧
            sf_cur.getD (i0.val * d.m + e.val) 0 ≤ 3 * d.m + 1) →
          (∀ e : Fin d.m, ∀ j' ≤ j, (d.head e).val = bfsF.2.1.getD j' 0 →
            sf_cur.getD (i0.val * d.m + e.val) 0 = prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0) →
          let fin := (Countdown.run pathPushFlag pathPushStep rem
            ((rem, vj.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
             (raw, bfsF.2.2.1, sf_cur))).2.2.2
          fin.length = d.k * d.m ∧
          (∀ i' : Fin d.k, i' ≠ i0 → ∀ e : Fin d.m,
            fin.getD (i'.val * d.m + e.val) 0 = sf_in.getD (i'.val * d.m + e.val) 0) ∧
          (∀ e : Fin d.m,
            (0 < fin.getD (i0.val * d.m + e.val) 0 ↔
              0 < prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0) ∧
            fin.getD (i0.val * d.m + e.val) 0 ≤ 3 * d.m + 1) ∧
          (∀ v : Fin d.n,
            d.graph.inflow (fun e => (fin.getD (i0.val * d.m + e.val) 0 : ℤ)) v =
              d.graph.inflow (fun e => (sf_cur.getD (i0.val * d.m + e.val) 0 : ℤ)) v +
              (if v = vj then (delta : ℤ) else 0) -
              (if v = d.src i0 then (delta : ℤ) else 0)) := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj rem sf_cur hrem vj hBvj hlen hoth hsup hfresh
        by_cases hj0 : j = 0
        · subst hj0
          have hvj_src : vj = d.src i0 := Fin.ext hbfs.queue_zero
          have hfin_eq : (Countdown.run pathPushFlag pathPushStep rem
              ((rem, vj.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
               (raw, bfsF.2.2.1, sf_cur))).2.2.2 = sf_cur := by
            cases rem with
            | zero => rfl
            | succ r => simp [Countdown.run, pathPushFlag, hvj_src]
          refine ⟨by rw [hfin_eq]; exact hlen,
            fun i' hi' e => by rw [hfin_eq]; exact hoth i' hi' e,
            fun e => by rw [hfin_eq]; exact hsup e,
            fun v => by rw [hfin_eq, hvj_src]; split_ifs <;> ring⟩
        · have hj1 : 1 ≤ j := by omega
          have hrem_pos : 1 ≤ rem := by omega
          obtain ⟨rem', rfl⟩ : ∃ rem', rem = rem' + 1 := ⟨rem - 1, by omega⟩
          have hvj_ne : vj.val ≠ (d.src i0).val := by
            intro hEq
            have := hbfs.queue_inj j 0 hj hbfs.qTail_pos (hEq.trans hbfs.queue_zero.symm)
            omega
          obtain ⟨e₀, hpar_e, hhe₀, j', hj'lt, hte₀⟩ := hbfs.parent_tree j hj1 hj
          let u : Fin d.n := ⟨bfsF.2.1.getD j' 0, hbfs.queue_lt j' (by omega)⟩
          have hhead_e₀ : d.head e₀ = vj := Fin.ext hhe₀
          have htail_e₀ : d.tail e₀ = u := Fin.ext hte₀
          have hRu : R (d.tail e₀) := by rw [htail_e₀]; exact hqueue_R j' (by omega)
          have hBv : B (d.head e₀) := by rw [hhead_e₀]; exact hBvj
          have hBu : B u := by rw [← htail_e₀]; exact hBcl e₀ hBv
          have he₀_fresh : sf_cur.getD (i0.val * d.m + e₀.val) 0 =
              prep.2.2.2.2.2.2.getD (i0.val * d.m + e₀.val) 0 :=
            hfresh e₀ j le_rfl hhe₀
          have he₀_range := (hsupp e₀).1 ⟨hRu, hBv⟩
          have hcur_le : sf_cur.getD (i0.val * d.m + e₀.val) 0 + delta ≤ 3 * d.m + 1 := by
            rw [he₀_fresh]; dsimp only [delta]; omega
          have hstep_eq : pathPushStep
              ((rem' + 1, vj.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
               (raw, bfsF.2.2.1, sf_cur)) =
              ((rem', u.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
               (raw, bfsF.2.2.1,
                sf_cur.set (i0.val * d.m + e₀.val) (sf_cur.getD (i0.val * d.m + e₀.val) 0 + delta))) := by
            unfold pathPushStep; dsimp only
            have hpar' : bfsF.2.2.1.getD vj.val 0 = e₀.val := hpar_e
            rw [hpar', htail e₀, if_neg (by omega)]
            simp only [Nat.add_sub_cancel, htail_e₀]
          set sf_nxt := sf_cur.set (i0.val * d.m + e₀.val)
            (sf_cur.getD (i0.val * d.m + e₀.val) 0 + delta)
          have hflat_e₀ : i0.val * d.m + e₀.val < sf_cur.length := by
            rw [hlen]; exact kMulti_flat_lt i0.isLt e₀.isLt
          have hsf_nxt_get : ∀ (i' : Fin d.k) (e : Fin d.m),
              sf_nxt.getD (i'.val * d.m + e.val) 0 =
                if i' = i0 ∧ e = e₀ then sf_cur.getD (i0.val * d.m + e₀.val) 0 + delta
                else sf_cur.getD (i'.val * d.m + e.val) 0 := fun i' e => by
            dsimp only [sf_nxt]
            by_cases hpair : i' = i0 ∧ e = e₀
            · rcases hpair with ⟨rfl, rfl⟩
              rw [if_pos ⟨rfl, rfl⟩, List.getD_eq_getElem?_getD,
                List.getElem?_set_self hflat_e₀, Option.getD_some]
            · rw [if_neg hpair]
              have hidx_ne : i0.val * d.m + e₀.val ≠ i'.val * d.m + e.val := by
                intro hEq
                have hq : i0.val = i'.val := by
                  have h1 := congrArg (· / d.m) hEq
                  rw [Nat.mul_comm i0.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e₀.isLt,
                    Nat.add_zero, Nat.mul_comm i'.val d.m, Nat.mul_add_div hm,
                    Nat.div_eq_of_lt e.isLt, Nat.add_zero] at h1
                  exact h1
                have hr : e₀.val = e.val := by
                  have h1 := congrArg (· % d.m) hEq
                  rw [Nat.mul_comm i0.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e₀.isLt,
                    Nat.mul_comm i'.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt] at h1
                  exact h1
                exact hpair ⟨Fin.ext hq.symm, Fin.ext hr.symm⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hidx_ne,
                ← List.getD_eq_getElem?_getD]
          have hrun_eq : Countdown.run pathPushFlag pathPushStep (rem' + 1)
              ((rem' + 1, vj.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
               (raw, bfsF.2.2.1, sf_cur)) =
              Countdown.run pathPushFlag pathPushStep rem'
                ((rem', u.val, (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
                 (raw, bfsF.2.2.1, sf_nxt)) := by
            simp only [Countdown.run, pathPushFlag, if_neg hvj_ne, if_true]
            rw [hstep_eq]
          have hrec := ih j' hj'lt (by omega) rem' sf_nxt (by omega) hBu
            (by simp [sf_nxt, hlen])
            (fun i' hi' e => by rw [hsf_nxt_get, if_neg (fun h => hi' h.1)]; exact hoth i' hi' e)
            (fun e => by
              rw [hsf_nxt_get]
              by_cases he : e = e₀
              · subst he; rw [if_pos ⟨rfl, rfl⟩]
                exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, hcur_le⟩
              · rw [if_neg (fun h => he h.2)]; exact hsup e)
            (fun e j'' hj'' hhe => by
              have hne : e ≠ e₀ := by
                intro hEq; subst hEq
                have := hbfs.queue_inj j'' j (by omega) hj (hhe.symm.trans hhe₀)
                omega
              rw [hsf_nxt_get, if_neg (fun h => hne h.2)]
              exact hfresh e j'' (by omega) hhe)
          rw [hrun_eq]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun v => ?_⟩
          rw [hrec.2.2.2 v]
          have hfn_nxt : (fun e : Fin d.m => (sf_nxt.getD (i0.val * d.m + e.val) 0 : ℤ)) =
              fun e : Fin d.m =>
                if e = e₀ then (sf_cur.getD (i0.val * d.m + e.val) 0 : ℤ) + (delta : ℤ)
                else (sf_cur.getD (i0.val * d.m + e.val) 0 : ℤ) := by
            funext e
            rw [hsf_nxt_get]
            by_cases he : e = e₀
            · subst he; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]; push_cast; rfl
            · rw [if_neg (fun h => he h.2), if_neg he]
          have hgh : d.graph.head e₀ = vj := hhead_e₀
          have hgt : d.graph.tail e₀ = u := htail_e₀
          rw [hfn_nxt, inflow_update_edge, hgh, hgt]
          change (((d.graph.inflow _ v + (if vj = v then (delta : ℤ) else 0)) -
              (if u = v then (delta : ℤ) else 0)) +
              (if v = u then (delta : ℤ) else 0)) -
              (if v = d.src i0 then (delta : ℤ) else 0) = _
          have h1 : (if vj = v then (delta : ℤ) else 0) = if v = vj then (delta : ℤ) else 0 := by
            by_cases h : v = vj
            · rw [if_pos h.symm, if_pos h]
            · rw [if_neg (Ne.symm h), if_neg h]
          have h2 : (if u = v then (delta : ℤ) else 0) = if v = u then (delta : ℤ) else 0 := by
            by_cases h : v = u
            · rw [if_pos h.symm, if_pos h]
            · rw [if_neg (Ne.symm h), if_neg h]
          rw [h1, h2]
          ring
    have hfin := hwalk j₀ hj₀_lt d.n sf_in (by have := hbfs.qTail_le; omega)
      (by
        have heq : (⟨bfsF.2.1.getD j₀ 0, hbfs.queue_lt j₀ hj₀_lt⟩ : Fin d.n) = d.sink i0 :=
          Fin.ext hj₀_eq
        rw [heq]; exact hBt)
      hslen (fun _ _ _ => rfl)
      (fun e => by
        rw [hsf_in e]
        refine ⟨Iff.rfl, ?_⟩
        by_cases hRB : R (d.tail e) ∧ B (d.head e)
        · have := ((hsupp e).1 hRB).2; omega
        · have := (hsupp e).2 hRB; omega)
      (fun e _ _ _ => hsf_in e)
    have hvj₀ : (⟨bfsF.2.1.getD j₀ 0, hbfs.queue_lt j₀ hj₀_lt⟩ : Fin d.n) = d.sink i0 :=
      Fin.ext hj₀_eq
    have hsf_out_eq : sf_out = (Countdown.run pathPushFlag pathPushStep d.n
        ((d.n, (⟨bfsF.2.1.getD j₀ 0, hbfs.queue_lt j₀ hj₀_lt⟩ : Fin d.n).val,
          (d.src i0).val, i0.val * d.m, delta, 3 * d.m + 2),
         (raw, bfsF.2.2.1, sf_in))).2.2.2 := by
      dsimp only [sf_out, Countdown.output, pathPushRem]
      rw [hj₀_eq]
    rw [hsf_out_eq]
    refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, fun v => ?_⟩
    rw [hfin.2.2.2 v, hvj₀]
    have hin_orig : d.graph.inflow (fun e => (sf_in.getD (i0.val * d.m + e.val) 0 : ℤ)) v =
        d.graph.inflow (fun e => (prep.2.2.2.2.2.2.getD (i0.val * d.m + e.val) 0 : ℤ)) v := by
      congr 1; funext e; rw [hsf_in e]
    rw [hin_orig]
    by_cases hvt : v = d.sink i0
    · subst hvt
      rw [if_pos rfl, if_pos rfl, if_neg (hv.distinct i0).symm, hsink_i]
      dsimp only [delta]; omega
    · by_cases hvs : v = d.src i0
      · subst hvs
        rw [if_neg hvt, if_pos rfl, if_neg hvt, if_pos rfl, hsrc_i]
        dsimp only [delta]; omega
      · rw [if_neg hvt, if_neg hvs, if_neg hvt, if_neg hvs, hcons_i v hvs hvt]; ring
  -- Outer loop induction over `i = 0 .. k`
  have houter : ∀ (rem idx : ℕ) (sf : List ℕ),
      idx + rem = d.k →
      sf.length = d.k * d.m →
      (∀ i : Fin d.k, idx ≤ i.val → ∀ e : Fin d.m,
        sf.getD (i.val * d.m + e.val) 0 = prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0) →
      (∀ i : Fin d.k, i.val < idx →
        (∀ e : Fin d.m,
          (0 < sf.getD (i.val * d.m + e.val) 0 ↔
            0 < prep.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0) ∧
          sf.getD (i.val * d.m + e.val) 0 ≤ 3 * d.m + 1) ∧
        (∀ v : Fin d.n,
          d.graph.inflow (fun e => (sf.getD (i.val * d.m + e.val) 0 : ℤ)) v =
            if v = d.sink i then (d.m : ℤ)
            else if v = d.src i then -(d.m : ℤ)
            else 0)) →
      PairStartSpec d prep
        (Countdown.run augAllFlag augAllStep rem
          ((rem, idx, d.n, d.m),
           (raw, (buildCSR (raw, d.n, d.m, 1)).1, (buildCSR (raw, d.n, d.m, 1)).2),
           (prep.2.2.1, sf))).2.2.2 := by
    intro rem
    induction rem with
    | zero =>
      intro idx sf hsum hlen _ hdone
      have hidx : idx = d.k := by omega
      subst hidx
      exact ⟨hlen, fun i e => ((hdone i i.isLt).1 e).1,
        fun i e => ((hdone i i.isLt).1 e).2, fun i v => (hdone i i.isLt).2 v⟩
    | succ rem ih =>
      intro idx sf hsum hlen hrem_eq hdone
      simp only [Countdown.run, augAllFlag, if_true]
      let i0 : Fin d.k := ⟨idx, by omega⟩
      have hterm := kPairTerm_getD d i0
      change raw.getD (9 + 4 * d.m + 1 + 3 * idx + 1) 0 = (d.src i0).val ∧
        raw.getD (9 + 4 * d.m + 1 + 3 * idx + 2) 0 = (d.sink i0).val at hterm
      unfold augAllStep; dsimp only
      rw [hterm.1, hterm.2]
      have hpc := hpush_comm i0 sf hlen (hrem_eq i0 le_rfl)
      simp only [Nat.add_sub_cancel]
      refine ih (idx + 1) _ (by omega) hpc.1 ?_ ?_
      · intro i hi e
        rw [hpc.2.1 i (fun h => by have := congrArg Fin.val h; dsimp only [i0] at this; omega) e]
        exact hrem_eq i (by omega) e
      · intro i hi
        by_cases hie : i.val = idx
        · have heq : i = i0 := Fin.ext hie
          subst heq
          exact ⟨hpc.2.2.1, hpc.2.2.2⟩
        · have hne : i ≠ i0 := fun h => hie (congrArg Fin.val h)
          have hprev := hdone i (by omega)
          have heq_i : ∀ e : Fin d.m,
              (Countdown.output pathPushRem pathPushFlag pathPushStep
                ((d.n, (d.sink i0).val, (d.src i0).val, idx * d.m,
                  d.m - prep.2.2.1.getD idx 0, 3 * d.m + 2),
                 (raw, (runBFS (raw, d.n, d.m, 2, (d.src i0).val,
                   (buildCSR (raw, d.n, d.m, 1)).1, (buildCSR (raw, d.n, d.m, 1)).2)).2.2.1,
                  sf))).2.2.2.getD (i.val * d.m + e.val) 0 =
              sf.getD (i.val * d.m + e.val) 0 := hpc.2.1 i hne
          refine ⟨fun e => by rw [heq_i e]; exact hprev.1 e, fun v => ?_⟩
          have hfn := funext fun e : Fin d.m => congrArg (Nat.cast (R := ℤ)) (heq_i e)
          exact (congrArg (fun g => d.graph.inflow g v) hfn).trans (hprev.2 v)
  unfold pairAugmentSF
  dsimp only [Countdown.output, augAllRem]
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1]
  exact houter d.k 0 prep.2.2.2.2.2.2 (by omega) hspec.sf_len (fun _ _ _ => rfl) (fun _ h => by omega)

/-! ## 3. Exact Flat-Stream Emitter `kPairEmitHighKeepRegion` (`O(k · (n + m) + log(m + 2) + 1)`) -/

/-- Packed scalar parameters: `(n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)`. -/
private abbrev KPairParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Total length of `Code.encode (Value := ℕ) (kPairHighData ...).sections`. -/
def kPairHighLen (n k M K : ℕ) : ℕ :=
  9 + 9 * M + (1 + 3 * (k * n)) + 4 + (1 + 3 * M) + (1 + 2 * K) + 15 * K + 5

/-- Closed-form `idx`-th word of `Code.encode (Value := ℕ) (kPairHighData ...).sections`. -/
def kPairHighWord (x : (MultiPrepResult × List ℕ) × KPairParams) (idx : ℕ) : ℕ :=
  let prep := x.1.1
  let raw := x.1.2
  let M := prep.1.2.1
  let K := prep.1.2.2
  let gOfE := prep.2.2.2.1
  let eOfG := prep.2.2.2.2.1
  let koi := prep.2.2.2.2.2.1
  let sf2 := prep.2.2.2.2.2.2
  let n := x.2.1
  let m := x.2.2.1
  let k := x.2.2.2.1
  let S := x.2.2.2.2.2.1
  let U_h := x.2.2.2.2.2.2.1
  let eps_h := x.2.2.2.2.2.2.2.1
  let upper_h := x.2.2.2.2.2.2.2.2.1
  let pExp := x.2.2.2.2.2.2.2.2.2.1
  let hi_h := x.2.2.2.2.2.2.2.2.2.2
  let n_h := k * n
  let offDem := 9 + 9 * M
  let offBlkHdr := offDem + 1 + 3 * n_h
  let offGrp := offBlkHdr + 4
  let offBlk := offGrp + 1 + 3 * M
  let offCirc := offBlk + 1 + 2 * K
  let offHi := offCirc + 15 * K
  let demBase := 9 + 4 * m + 1 + 3 * k + 2
  if idx < 9 then
    if idx = 0 then K + 7
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then n_h
    else if idx = 4 then M
    else if idx = 5 then U_h
    else if idx = 6 then eps_h
    else if idx = 7 then 1
    else M
  else if idx < offDem then
    let rel := idx - 9
    let e' := rel / 9
    let r := rel % 9
    let orig := koi.getD e' 0
    let i := orig / m
    let e := orig % m
    if r = 0 then 8
    else if r = 1 then i * n + raw.getD (9 + 4 * e + 1) 0
    else if r = 2 then i * n + raw.getD (9 + 4 * e + 2) 0
    else if r = 3 then 0
    else if r = 4 then 0
    else if r = 5 then upper_h
    else if r = 6 then 0
    else if r = 7 then sf2.getD orig 0 * raw.getD (demBase + 2 * i) 0 * S
    else 0
  else if idx < offBlkHdr then
    let rel := idx - offDem
    if rel = 0 then n_h
    else
      let v' := (rel - 1) / 3
      let r := (rel - 1) % 3
      let i := v' / n
      let v := v' % n
      let o := 9 + 4 * m + 1 + 3 * i
      let src := raw.getD (o + 1) 0
      let sink := raw.getD (o + 2) 0
      let dem := raw.getD (demBase + 2 * i) 0
      if r = 0 then 2
      else if r = 1 then if v = sink then dem * m * S else 0
      else if v = sink then 0 else if v = src then dem * m * S else 0
  else if idx < offGrp then
    let rel := idx - offBlkHdr
    if rel = 0 then 1
    else if rel = 1 then 2
    else K
  else if idx < offBlk then
    let rel := idx - offGrp
    if rel = 0 then M
    else
      let e' := (rel - 1) / 3
      let r := (rel - 1) % 3
      if r = 0 then 2
      else if r = 1 then gOfE.getD (koi.getD e' 0 % m) 0
      else U_h
  else if idx < offCirc then
    let rel := idx - offBlk
    if rel = 0 then K
    else
      let b := (rel - 1) / 2
      let r := (rel - 1) % 2
      if r = 0 then 1 else b
  else if idx < offHi then
    let rel := idx - offCirc
    let b := rel / 15
    let r := rel % 15
    if r = 0 then 4
    else if r = 1 then 1
    else if r = 2 then 2
    else if r = 3 then 3
    else if r = 4 then 0
    else if r = 5 then b
    else if r = 6 then 0
    else if r = 7 then 3
    else if r = 8 then 1
    else if r = 9 then raw.getD (9 + 4 * eOfG.getD b 0 + 3) 0 * (S * m)
    else if r = 10 then 0
    else if r = 11 then 3
    else if r = 12 then 4
    else if r = 13 then 0
    else 1
  else
    let rel := idx - offHi
    if rel = 0 then 1
    else if rel = 1 then 3
    else if rel = 2 then pExp
    else if rel = 3 then 1
    else hi_h

private def kPairWordKeepFn (z : ((MultiPrepResult × List ℕ) × KPairParams) × ℕ) :
    (((MultiPrepResult × List ℕ) × KPairParams) × ℕ) × ℕ :=
  (z, kPairHighWord z.1 z.2)

private noncomputable def kPairWordKeepRegion :
    VerifiedRegion (fun z : ((MultiPrepResult × List ℕ) × KPairParams) × ℕ =>
      (z, kPairHighWord z.1 z.2)) :=
  (verified_action(kPairWordKeepFn)).congr (fun _ => rfl)

private noncomputable def kPairWordKeepTree :
    InvariantProgram kPairWordKeepRegion.plan.kernel := .infer _

private noncomputable def kPairWordKeepBound :
    OutputBound (fun z : ((MultiPrepResult × List ℕ) × KPairParams) × ℕ =>
      (z, kPairHighWord z.1 z.2)) :=
  Classical.choice
    (kPairWordKeepRegion.code.outputBound (ht := kPairWordKeepRegion.growth)
      kPairWordKeepRegion.plan.correct)

private def kPairHighLenOf (x : (MultiPrepResult × List ℕ) × KPairParams) : ℕ :=
  kPairHighLen x.2.1 x.2.2.2.1 x.1.1.1.2.1 x.1.1.1.2.2

private noncomputable def kPairTabPlan :
    Algorithm (fun x : (MultiPrepResult × List ℕ) × KPairParams =>
      (x, (List.range (kPairHighLenOf x)).map (kPairHighWord x))) :=
  OwnedTabulate.plan kPairHighWord kPairWordKeepRegion.plan kPairHighLenOf

private instance : Growth kPairTabPlan.cost := by
  letI := kPairWordKeepRegion.growth
  change Growth (fun x : (MultiPrepResult × List ℕ) × KPairParams =>
    kPairHighLenOf x + 1 +
      OwnedTabulate.traverseWork kPairHighWord kPairWordKeepRegion.plan kPairHighLenOf x)
  unfold OwnedTabulate.traverseWork kPairHighLenOf kPairHighLen
  infer_instance

private noncomputable def kPairTabTree : InvariantProgram kPairTabPlan.kernel :=
  OwnedTabulate.tree kPairHighWord kPairWordKeepRegion.plan kPairHighLenOf
    kPairWordKeepRegion.code kPairWordKeepTree kPairWordKeepBound

private noncomputable def kPairTabRegion :
    VerifiedRegion (fun x : (MultiPrepResult × List ℕ) × KPairParams =>
      (x, (List.range (kPairHighLenOf x)).map (kPairHighWord x))) :=
  VerifiedRegion.ofPlan kPairTabPlan (compile_invariant_region(kPairTabTree))

/-- Pure emitter computing `Code.encode (PublicInput.encode (kPairToHigh ...))`. -/
def kPairEmitHigh (prep2 : MultiPrepResult) (raw : List ℕ) : List ℕ :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let clogM := (Arith.clogAndPow2 (m + 2)).1
  let M_mult := (k + 1) * (3 * m + 2) * U * U
  let S := 8 * M_mult
  let U_h := S * m * U
  let eps_h := 4 * M_mult * m * U
  let upper_h := 8 * k * U * U * U * U_h
  let pExp := 4 * (U / eps + 1) * (clogM + 1)
  let hi_h := 8 * k * U * U * U_h
  let params : KPairParams := (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)
  (List.range (kPairHighLen n k prep2.1.2.1 prep2.1.2.2)).map
    (kPairHighWord ((prep2, raw), params))

/-- Retaining emitter: `(prep2, raw) ↦ (kPairEmitHigh prep2 raw, (prep2, raw))`. -/
def kPairEmitHighKeep (inp : MultiPrepResult × List ℕ) :
    List ℕ × (MultiPrepResult × List ℕ) :=
  (kPairEmitHigh inp.1 inp.2, inp)

private def kPairEmitPrep0 (inp : MultiPrepResult × List ℕ) :
    ℕ × (MultiPrepResult × List ℕ) :=
  (inp.2.getD 4 0 + 2, inp)

private def kPairEmitPrep1 (z : (ℕ × ℕ) × (MultiPrepResult × List ℕ)) :
    (MultiPrepResult × List ℕ) × KPairParams :=
  let clogM := z.1.1
  let prep2 := z.2.1
  let raw := z.2.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let M_mult := (k + 1) * (3 * m + 2) * U * U
  let S := 8 * M_mult
  let U_h := S * m * U
  let eps_h := 4 * M_mult * m * U
  let upper_h := 8 * k * U * U * U * U_h
  let pExp := 4 * (U / eps + 1) * (clogM + 1)
  let hi_h := 8 * k * U * U * U_h
  ((prep2, raw), (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h))

private def kPairEmitUnpack (z : ((MultiPrepResult × List ℕ) × KPairParams) × List ℕ) :
    List ℕ × (MultiPrepResult × List ℕ) :=
  (z.2, z.1.1)

/-- Compiled `O(k · (n + m) + log(m + 2) + 1)` region computing `kPairEmitHighKeep`. -/
noncomputable def kPairEmitHighKeepRegion : VerifiedRegion kPairEmitHighKeep :=
  ((verified_action(kPairEmitPrep0))
    |>.thenDo (Arith.clogAndPow2Region.first (MultiPrepResult × List ℕ))
    |>.thenDo (verified_action(kPairEmitPrep1))
    |>.thenDo kPairTabRegion
    |>.thenDo (verified_action(kPairEmitUnpack))).congr (fun _ => rfl)

theorem kPairEmitHighKeepRegion_cost (inp : MultiPrepResult × List ℕ) :
    let n := inp.2.getD 3 0
    let m := inp.2.getD 4 0
    let k := inp.2.getD 5 0
    kPairEmitHighKeepRegion.plan.cost inp ≤
      6 * kPairHighLen n k inp.1.1.2.1 inp.1.1.2.2 + 6 * Nat.log2 (m + 2) + 30 := by
  intro n m k
  have hc1 := Arith.clogAndPow2Region_cost (m + 2)
  have hc2 := ownedTabulate_action_cost kPairHighLenOf kPairHighWord kPairWordKeepRegion.plan
    (fun _ => rfl) (kPairEmitPrep1 (Arith.clogAndPow2 (m + 2), inp))
  change ((((1 + Arith.clogAndPow2Region.plan.cost (m + 2)) + 1) +
    kPairTabRegion.plan.cost (kPairEmitPrep1 (Arith.clogAndPow2 (m + 2), inp))) + 1) ≤ _
  have htab : kPairTabRegion.plan.cost (kPairEmitPrep1 (Arith.clogAndPow2 (m + 2), inp)) =
      6 * kPairHighLen n k inp.1.1.2.1 inp.1.1.2.2 + 4 := hc2
  rw [htab]
  omega

private theorem pair_flatMap_encodeSec_getD {k w : ℕ} (f : Fin k → List (List ℕ))
    (hw : ∀ i, (encodeSec (f i)).length = w) (i : Fin k) (off : ℕ) (hoff : off < w) :
    ((List.ofFn f).flatMap encodeSec).getD (i.val * w + off) 0 =
      (encodeSec (f i)).getD off 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw 0]; exact hoff),
        ← List.getD_eq_getElem?_getD]
    | succ i' =>
      simp only [Fin.val_succ]
      have hge : (encodeSec (f 0)).length ≤ (i'.val + 1) * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have hsub : (i'.val + 1) * w + off - (encodeSec (f 0)).length = i'.val * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun x => f x.succ) (fun x => hw x.succ) i'

private theorem pair_flatMap_len_at {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ a, (f a).length = w) (a : Fin k) :
    ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * (w + 1)) 0 = w := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases a using Fin.cases with
    | zero => simp [hw 0]
    | succ a' =>
      have hlen0 : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen0, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega)]
      have hsub : (a'.val + 1) * (w + 1) - ((f 0).length :: f 0).length = a'.val * (w + 1) := by
        rw [hlen0, Nat.add_mul, Nat.one_mul]; omega
      rw [Fin.val_succ, hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun z => f z.succ) (fun z => hw z.succ) a'

set_option maxHeartbeats 1600000 in
/-- Exactness of `kPairEmitHigh`: emits `Code.encode (PublicInput.encode (kPairToHigh ...))`. -/
theorem kPairEmitHigh_eq (x : KCommodityPairInput)
    {prep : MultiPrepResult} (hspec : MultiPrepSpec x.1.toMultiflow prep)
    (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let prep2 : MultiPrepResult :=
      (prep.1, (prep.2.1, prep.2.2.1, prep.2.2.2.1, prep.2.2.2.2.1, prep.2.2.2.2.2.1, sf2))
    kPairEmitHigh prep2 raw =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kPairToHigh x hspec hAll hsf2)) := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hAll hsf2 ⊢
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  let prep2 : MultiPrepResult :=
    (prep.1, (prep.2.1, prep.2.2.1, prep.2.2.2.1, prep.2.2.2.2.1, prep.2.2.2.2.2.1, sf2))
  set h := kPairHighData d hv prep hspec hAll sf2 hsf2
  have hm : 1 ≤ d.m := (kPair_allActive_ids hv hspec hAll).2.1
  have hn : 1 ≤ d.n := by have := kPair_n_ge_two hv; omega
  have hUh_pos : 1 ≤ kPairUh d := kPairUh_pos hv hm
  have hhdr := kPairHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧
    raw.getD 6 0 = d.U ∧ raw.getD 7 0 = d.eps at hhdr
  set M := prep.1.2.1
  set K := prep.1.2.2
  set S := kPairScale d
  set U_h := kPairUh d
  set eps_h := 4 * kPairMult d * d.m * d.U
  set upper_h := 8 * d.k * d.U ^ 3 * U_h
  set hi_h := 8 * d.k * d.U ^ 2 * U_h
  set n_h := d.k * d.n
  let secHdr : List ℕ := [K + 7, 1, 5, n_h, M, U_h, eps_h, 1, M]
  let secEdge : List ℕ := (List.ofFn h.toNetData.edgeRow).flatMap (fun r => r.length :: r)
  let secDem : List ℕ := encodeSec (List.ofFn fun v => NetData.signed (h.demand v))
  let secBlkHdr : List ℕ := [1, 2, K, K]
  let secGrp : List ℕ := encodeSec (List.ofFn fun e' : Fin h.m => [(h.group e').val, h.coeff e'])
  let secBlk : List ℕ := encodeSec (List.ofFn fun j : Fin h.J => [(h.block j).val])
  let secCirc : List ℕ :=
    (List.ofFn fun b : Fin K => circuitRows h.U (h.cost b).circuit).flatMap encodeSec
  let secHi : List ℕ := [1, 3, d.pExp, 1, hi_h]
  have hcirc_b (b : Fin K) :
      encodeSec (circuitRows h.U (h.cost b).circuit) =
        [4, 1, 2, 3, 0, b.val, 0, 3, 1,
          d.cap ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩ * (S * d.m),
          0, 3, 4, 0, 1] := by
    dsimp only [h, kPairHighData, divBlockCost]
    rw [divCircuit_rows U_h hUh_pos K b _]
    rfl
  have htarget : Formalgo.Code.encode (Value := ℕ) h.sections =
      secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc ++ secHi := by
    rw [code_encode_sections]
    have hseclen : h.sections.length = K + 7 := by
      unfold HighData.sections CircData.sections NetData.sections
      simp [h, kPairHighData, K]
    rw [hseclen]
    unfold HighData.sections CircData.sections NetData.sections
    simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    dsimp only [secHdr, secEdge, secDem, secBlkHdr, secGrp, secBlk, secCirc, secHi]
    have h1 : encodeSec [[h.n, h.m, h.U, h.eps, h.delta]] =
        [1, 5, n_h, M, U_h, eps_h, 1] := rfl
    have h2 : encodeSec (List.ofFn h.toNetData.edgeRow) = M :: secEdge := by
      unfold encodeSec; simp [secEdge, h, kPairHighData, M]
    have h3 : encodeSec [[h.J, h.K]] = [1, 2, K, K] := rfl
    have h4 : encodeSec [[h.p, h.lo, h.hi]] = [1, 3, d.pExp, 1, hi_h] := rfl
    rw [h1, h2, h3, h4]
    simp [List.cons_append]; rfl
  have hlenHdr : secHdr.length = 9 := rfl
  have hlenEdge : secEdge.length = 9 * M := by
    have := flatMap_ofFn_uniform_length (w := 8) h.toNetData.edgeRow
      (fun e => by simp [NetData.edgeRow, NetData.signed])
    dsimp only [secEdge]; rw [this]; dsimp only [h, kPairHighData, M]; ring
  have hlenDem : secDem.length = 1 + 3 * n_h := by
    unfold secDem encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => by simp [NetData.signed])]
    dsimp only [h, kPairHighData, n_h]; ring
  have hlenBlkHdr : secBlkHdr.length = 4 := rfl
  have hlenGrp : secGrp.length = 1 + 3 * M := by
    unfold secGrp encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    dsimp only [h, kPairHighData, M]; ring
  have hlenBlk : secBlk.length = 1 + 2 * K := by
    unfold secBlk encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)]
    dsimp only [h, kPairHighData, K]; ring
  have hlenCirc : secCirc.length = 15 * K := by
    dsimp only [secCirc]; rw [List.length_flatMap]
    have hmap : (List.ofFn fun b : Fin K => circuitRows h.U (h.cost b).circuit).map
        (fun s => (encodeSec s).length) = List.replicate K 15 := by
      apply List.ext_getElem
      · simp
      · intro idx _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        exact congrArg List.length (hcirc_b ⟨idx, by simpa using h2⟩)
    rw [hmap, List.sum_replicate, smul_eq_mul]; ring
  have hlenHi : secHi.length = 5 := rfl
  have htarget_len : (Formalgo.Code.encode (Value := ℕ) h.sections).length =
      kPairHighLen d.n d.k M K := by
    rw [htarget]
    simp only [List.length_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, hlenBlk,
      hlenCirc, hlenHi]
    rfl
  have hemit_simp : kPairEmitHigh prep2 raw =
      (List.range (kPairHighLen d.n d.k M K)).map
        (kPairHighWord ((prep2, raw), (d.n, d.m, d.k, d.U, S, U_h, eps_h, upper_h, d.pExp, hi_h))) := by
    unfold kPairEmitHigh
    dsimp only
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2, Arith.clogAndPow2_fst]
    have hS_eq : 8 * ((d.k + 1) * (3 * d.m + 2) * d.U * d.U) = S := by
      dsimp only [S, kPairScale, kPairMult]; ring
    have hUh_eq : S * d.m * d.U = U_h := rfl
    have heps_eq : 4 * ((d.k + 1) * (3 * d.m + 2) * d.U * d.U) * d.m * d.U = eps_h := by
      dsimp only [eps_h, kPairMult]; ring
    have hup_eq : 8 * d.k * d.U * d.U * d.U * U_h = upper_h := by
      dsimp only [upper_h]; ring
    have hhi_eq : 8 * d.k * d.U * d.U * U_h = hi_h := by
      dsimp only [hi_h]; ring
    rw [hS_eq, hUh_eq, heps_eq, hup_eq, hhi_eq]
    rfl
  change kPairEmitHigh prep2 raw = Formalgo.Code.encode (Value := ℕ) h.sections
  rw [hemit_simp]
  apply List.ext_getElem
  · simp [htarget_len]
  · intro idx h1 h2
    have hidx : idx < kPairHighLen d.n d.k M K := by simpa using h1
    rw [List.getElem_map, List.getElem_range]
    have hrhs_get : (Formalgo.Code.encode (Value := ℕ) h.sections)[idx]'h2 =
        (Formalgo.Code.encode (Value := ℕ) h.sections).getD idx 0 :=
      (List.getD_eq_getElem _ _ h2).symm
    rw [hrhs_get, htarget]
    have hget_l : ∀ (A B : List ℕ) (j : ℕ), j < A.length → (A ++ B).getD j 0 = A.getD j 0 :=
      fun A B j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]
    have hget_r : ∀ (A B : List ℕ) (j : ℕ), A.length ≤ j →
        (A ++ B).getD j 0 = B.getD (j - A.length) 0 :=
      fun A B j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj, ← List.getD_eq_getElem?_getD]
    set offDem := 9 + 9 * M
    set offBlkHdr := offDem + 1 + 3 * n_h
    set offGrp := offBlkHdr + 4
    set offBlk := offGrp + 1 + 3 * M
    set offCirc := offBlk + 1 + 2 * K
    set offHi := offCirc + 15 * K
    have hlen1 : secHdr.length = 9 := hlenHdr
    have hlen2 : (secHdr ++ secEdge).length = offDem := by
      simp [hlenHdr, hlenEdge, offDem]
    have hlen3 : (secHdr ++ secEdge ++ secDem).length = offBlkHdr := by
      simp [hlenHdr, hlenEdge, hlenDem, offBlkHdr, offDem]; omega
    have hlen4 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr).length = offGrp := by
      simp [hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, offGrp, offBlkHdr, offDem]; omega
    have hlen5 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp).length = offBlk := by
      simp [hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, offBlk, offGrp, offBlkHdr, offDem]; omega
    have hlen6 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk).length = offCirc := by
      simp [hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, hlenBlk,
        offCirc, offBlk, offGrp, offBlkHdr, offDem]; omega
    have hlen7 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++ secCirc).length =
        offHi := by
      simp [hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, hlenBlk, hlenCirc,
        offHi, offCirc, offBlk, offGrp, offBlkHdr, offDem]; omega
    unfold kPairHighWord
    dsimp only [prep2]
    by_cases h1 : idx < 9
    · rw [if_pos h1]
      rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
        hget_l _ _ _ (by rw [hlen5]; omega), hget_l _ _ _ (by rw [hlen4]; omega),
        hget_l _ _ _ (by rw [hlen3]; omega), hget_l _ _ _ (by rw [hlen2]; omega),
        hget_l _ _ _ (by rw [hlen1]; omega)]
      interval_cases idx <;> rfl
    · rw [if_neg h1]
      by_cases h2' : idx < offDem
      · rw [if_pos h2']
        rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
          hget_l _ _ _ (by rw [hlen5]; omega), hget_l _ _ _ (by rw [hlen4]; omega),
          hget_l _ _ _ (by rw [hlen3]; omega), hget_l _ _ _ (by rw [hlen2]; omega),
          hget_r _ _ _ (by rw [hlen1]; omega), hlen1]
        set rel := idx - 9
        set e'Val := rel / 9
        set r := rel % 9
        have he'Lt : e'Val < M := by omega
        let e' : Fin h.m := ⟨e'Val, he'Lt⟩
        have hr_lt : r < 9 := Nat.mod_lt _ (by decide)
        have hrel_eq : rel = e'.val * 9 + r := by
          dsimp only [e', e'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rel 9).symm
        by_cases hr0 : r = 0
        · rw [if_pos hr0, show rel = e'.val * 9 by omega]
          exact (pair_flatMap_len_at (w := 8) h.toNetData.edgeRow
            (fun _ => by simp [NetData.edgeRow, NetData.signed]) e').symm
        · rw [if_neg hr0, show rel = e'.val * (8 + 1) + 1 + (r - 1) by omega]
          dsimp only [secEdge]
          rw [flatMap_ofFn_uniform_getD (w := 8) h.toNetData.edgeRow
            (fun _ => by simp [NetData.edgeRow, NetData.signed]) e' (r - 1) (by omega)]
          set orig := prep.2.2.2.2.2.1.getD e'Val 0
          have horig : orig < d.k * d.m := hspec.koi_lt e'Val he'Lt
          let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
          let e0 : Fin d.m := ⟨orig % d.m, Nat.mod_lt _ hm⟩
          have hedg := kPairEdge_getD d e0
          change raw.getD (9 + 4 * e0.val + 1) 0 = (d.tail e0).val ∧
            raw.getD (9 + 4 * e0.val + 2) 0 = (d.head e0).val ∧ _ at hedg
          have hdem_i := kPairDemand_getD d i0
          change raw.getD (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i0.val) 0 = d.demand i0 at hdem_i
          have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
          rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr
          · rw [hr, if_pos rfl]
            change i0.val * d.n + raw.getD (9 + 4 * e0.val + 1) 0 = (h.tail e').val
            rw [hedg.1]; rfl
          · rw [hr, if_neg (by decide : ¬ (2 = 1)), if_pos rfl]
            change i0.val * d.n + raw.getD (9 + 4 * e0.val + 2) 0 = (h.head e').val
            rw [hedg.2.1]; rfl
          · rw [hr, if_neg (by decide : ¬ (3 = 1)), if_neg (by decide : ¬ (3 = 2)), if_pos rfl]; rfl
          · rw [hr, if_neg (by decide : ¬ (4 = 1)), if_neg (by decide : ¬ (4 = 2)),
              if_neg (by decide : ¬ (4 = 3)), if_pos rfl]; rfl
          · rw [hr, if_neg (by decide : ¬ (5 = 1)), if_neg (by decide : ¬ (5 = 2)),
              if_neg (by decide : ¬ (5 = 3)), if_neg (by decide : ¬ (5 = 4)), if_pos rfl]
            change upper_h = (h.upper e').toNat
            dsimp only [h, kPairHighData, upper_h]
            exact (Int.toNat_natCast _).symm
          · rw [hr, if_neg (by decide : ¬ (6 = 1)), if_neg (by decide : ¬ (6 = 2)),
              if_neg (by decide : ¬ (6 = 3)), if_neg (by decide : ¬ (6 = 4)),
              if_neg (by decide : ¬ (6 = 5)), if_pos rfl]
            change 0 = (-h.upper e').toNat
            dsimp only [h, kPairHighData]
            exact (Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))).symm
          · rw [hr, if_neg (by decide : ¬ (7 = 1)), if_neg (by decide : ¬ (7 = 2)),
              if_neg (by decide : ¬ (7 = 3)), if_neg (by decide : ¬ (7 = 4)),
              if_neg (by decide : ¬ (7 = 5)), if_neg (by decide : ¬ (7 = 6)), if_pos rfl]
            change sf2.getD orig 0 * raw.getD (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i0.val) 0 * S =
              (h.start e').toNat
            rw [hdem_i]
            dsimp only [h, kPairHighData, e']
            exact (Int.toNat_natCast _).symm
          · rw [hr, if_neg (by decide : ¬ (8 = 1)), if_neg (by decide : ¬ (8 = 2)),
              if_neg (by decide : ¬ (8 = 3)), if_neg (by decide : ¬ (8 = 4)),
              if_neg (by decide : ¬ (8 = 5)), if_neg (by decide : ¬ (8 = 6)),
              if_neg (by decide : ¬ (8 = 7))]
            change 0 = (-h.start e').toNat
            dsimp only [h, kPairHighData, e']
            exact (Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))).symm
      · rw [if_neg h2']
        by_cases h3 : idx < offBlkHdr
        · rw [if_pos h3]
          rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
            hget_l _ _ _ (by rw [hlen5]; omega), hget_l _ _ _ (by rw [hlen4]; omega),
            hget_l _ _ _ (by rw [hlen3]; omega), hget_r _ _ _ (by rw [hlen2]; omega), hlen2]
          set rel := idx - offDem
          by_cases hrel0 : rel = 0
          · rw [if_pos hrel0, hrel0]
            simp only [secDem, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
          · rw [if_neg hrel0]
            set v'Val := (rel - 1) / 3
            set r := (rel - 1) % 3
            have hv'Lt : v'Val < n_h := by omega
            let v' : Fin h.n := ⟨v'Val, hv'Lt⟩
            have hsec_sub : secDem.getD rel 0 =
                ((List.ofFn fun v : Fin h.n => NetData.signed (h.demand v)).flatMap
                  (fun row => row.length :: row)).getD (rel - 1) 0 := by
              unfold secDem encodeSec
              conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
              rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
            rw [hsec_sub]
            have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
            have hrel_eq : rel - 1 = v'.val * 3 + r := by
              dsimp only [v', v'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 3).symm
            by_cases hr0 : r = 0
            · rw [if_pos hr0, show rel - 1 = v'.val * 3 by omega]
              exact (pair_flatMap_len_at (w := 2) _ (fun _ => by simp [NetData.signed]) v').symm
            · rw [if_neg hr0, show rel - 1 = v'.val * (2 + 1) + 1 + (r - 1) by omega]
              rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => by simp [NetData.signed]) v'
                (r - 1) (by omega)]
              let i0 : Fin d.k := ⟨v'Val / d.n, kMulti_div_lt hn hv'Lt⟩
              let v0 : Fin d.n := ⟨v'Val % d.n, Nat.mod_lt _ hn⟩
              have hterm := kPairTerm_getD d i0
              change raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 1) 0 = (d.src i0).val ∧
                raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 2) 0 = (d.sink i0).val at hterm
              have hdem_i := kPairDemand_getD d i0
              change raw.getD (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i0.val) 0 = d.demand i0 at hdem_i
              have hv_sink : (v0.val = (d.sink i0).val) ↔ (v0 = d.sink i0) :=
                ⟨fun hEq => Fin.ext hEq, fun hEq => congrArg Fin.val hEq⟩
              have hv_src : (v0.val = (d.src i0).val) ↔ (v0 = d.src i0) :=
                ⟨fun hEq => Fin.ext hEq, fun hEq => congrArg Fin.val hEq⟩
              rcases (by omega : r = 1 ∨ r = 2) with hr | hr
              · rw [hr, if_pos rfl]
                change (if v0.val = raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 2) 0 then
                    raw.getD (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i0.val) 0 * d.m * S else 0) =
                  (h.demand v').toNat
                rw [hterm.2, hdem_i]
                change (if v0.val = (d.sink i0).val then d.demand i0 * d.m * S else 0) =
                  (if v0 = d.sink i0 then ((d.demand i0 * d.m * S : ℕ) : ℤ)
                   else if v0 = d.src i0 then -((d.demand i0 * d.m * S : ℕ) : ℤ) else 0).toNat
                by_cases htk : v0 = d.sink i0
                · rw [if_pos (hv_sink.mpr htk), if_pos htk, Int.toNat_natCast]
                · rw [if_neg (fun hEq => htk (hv_sink.mp hEq)), if_neg htk]
                  by_cases hsr : v0 = d.src i0
                  · rw [if_pos hsr]
                    exact (Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))).symm
                  · rw [if_neg hsr]; rfl
              · rw [hr, if_neg (by decide : ¬ (2 = 1))]
                change (if v0.val = raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 2) 0 then 0
                    else if v0.val = raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 1) 0 then
                      raw.getD (9 + 4 * d.m + 1 + 3 * d.k + 2 + 2 * i0.val) 0 * d.m * S else 0) =
                  (-h.demand v').toNat
                rw [hterm.1, hterm.2, hdem_i]
                change (if v0.val = (d.sink i0).val then 0
                    else if v0.val = (d.src i0).val then d.demand i0 * d.m * S else 0) =
                  (-(if v0 = d.sink i0 then ((d.demand i0 * d.m * S : ℕ) : ℤ)
                     else if v0 = d.src i0 then -((d.demand i0 * d.m * S : ℕ) : ℤ) else 0)).toNat
                by_cases htk : v0 = d.sink i0
                · rw [if_pos (hv_sink.mpr htk), if_pos htk]
                  exact (Int.toNat_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))).symm
                · rw [if_neg (fun hEq => htk (hv_sink.mp hEq)), if_neg htk]
                  by_cases hsr : v0 = d.src i0
                  · rw [if_pos (hv_src.mpr hsr), if_pos hsr, neg_neg, Int.toNat_natCast]
                  · rw [if_neg (fun hEq => hsr (hv_src.mp hEq)), if_neg hsr]; rfl
        · rw [if_neg h3]
          by_cases h4 : idx < offGrp
          · rw [if_pos h4]
            rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
              hget_l _ _ _ (by rw [hlen5]; omega), hget_l _ _ _ (by rw [hlen4]; omega),
              hget_r _ _ _ (by rw [hlen3]; omega), hlen3]
            have hrel_lt : idx - offBlkHdr < 4 := by omega
            generalize idx - offBlkHdr = rel at hrel_lt ⊢
            interval_cases rel <;> rfl
          · rw [if_neg h4]
            by_cases h5 : idx < offBlk
            · rw [if_pos h5]
              rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
                hget_l _ _ _ (by rw [hlen5]; omega), hget_r _ _ _ (by rw [hlen4]; omega), hlen4]
              set rel := idx - offGrp
              by_cases hrel0 : rel = 0
              · rw [if_pos hrel0, hrel0]
                simp only [secGrp, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
              · rw [if_neg hrel0]
                set e'Val := (rel - 1) / 3
                set r := (rel - 1) % 3
                have he'Lt : e'Val < M := by omega
                let e' : Fin h.m := ⟨e'Val, he'Lt⟩
                have hsec_sub : secGrp.getD rel 0 =
                    ((List.ofFn fun a : Fin h.m => [(h.group a).val, h.coeff a]).flatMap
                      (fun row => row.length :: row)).getD (rel - 1) 0 := by
                  unfold secGrp encodeSec
                  conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
                rw [hsec_sub]
                have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
                have hrel_eq : rel - 1 = e'.val * 3 + r := by
                  dsimp only [e', e'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 3).symm
                by_cases hr0 : r = 0
                · rw [if_pos hr0, show rel - 1 = e'.val * 3 by omega]
                  exact (pair_flatMap_len_at (w := 2) _ (fun _ => rfl) e').symm
                · rw [if_neg hr0, show rel - 1 = e'.val * (2 + 1) + 1 + (r - 1) by omega]
                  rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) e' (r - 1) (by omega)]
                  rcases (by omega : r = 1 ∨ r = 2) with hr | hr
                  · rw [hr, if_pos rfl]; rfl
                  · rw [hr, if_neg (by decide : ¬ (2 = 1))]; rfl
            · rw [if_neg h5]
              by_cases h6 : idx < offCirc
              · rw [if_pos h6]
                rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_l _ _ _ (by rw [hlen6]; omega),
                  hget_r _ _ _ (by rw [hlen5]; omega), hlen5]
                set rel := idx - offBlk
                by_cases hrel0 : rel = 0
                · rw [if_pos hrel0, hrel0]
                  simp only [secBlk, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
                · rw [if_neg hrel0]
                  set bVal := (rel - 1) / 2
                  set r := (rel - 1) % 2
                  have hbLt : bVal < K := by omega
                  let b : Fin h.J := ⟨bVal, hbLt⟩
                  have hsec_sub : secBlk.getD rel 0 =
                      ((List.ofFn fun j : Fin h.J => [(h.block j).val]).flatMap
                        (fun row => row.length :: row)).getD (rel - 1) 0 := by
                    unfold secBlk encodeSec
                    conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
                  rw [hsec_sub]
                  have hr_lt : r < 2 := Nat.mod_lt _ (by decide)
                  have hrel_eq : rel - 1 = b.val * 2 + r := by
                    dsimp only [b, bVal, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 2).symm
                  by_cases hr0 : r = 0
                  · rw [if_pos hr0, show rel - 1 = b.val * 2 by omega]
                    exact (pair_flatMap_len_at (w := 1) _ (fun _ => rfl) b).symm
                  · rw [if_neg hr0, show rel - 1 = b.val * (1 + 1) + 1 + 0 by omega]
                    rw [flatMap_ofFn_uniform_getD (w := 1) _ (fun _ => rfl) b 0 (by decide)]
                    rfl
              · rw [if_neg h6]
                by_cases h7 : idx < offHi
                · rw [if_pos h7]
                  rw [hget_l _ _ _ (by rw [hlen7]; omega), hget_r _ _ _ (by rw [hlen6]; omega), hlen6]
                  set rel := idx - offCirc
                  set bVal := rel / 15
                  set r := rel % 15
                  have hbLt : bVal < K := by omega
                  let b : Fin K := ⟨bVal, hbLt⟩
                  have hr_lt : r < 15 := Nat.mod_lt _ (by decide)
                  have hrel_eq : rel = b.val * 15 + r := by
                    dsimp only [b, bVal, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rel 15).symm
                  have hcirc_get : secCirc.getD rel 0 =
                      ([4, 1, 2, 3, 0, b.val, 0, 3, 1,
                        d.cap ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩ * (S * d.m),
                        0, 3, 4, 0, 1]).getD r 0 := by
                    rw [hrel_eq]
                    have hw15 : ∀ b' : Fin K, (encodeSec (circuitRows h.U (h.cost b').circuit)).length = 15 :=
                      fun b' => by rw [hcirc_b b']; rfl
                    have hfm := pair_flatMap_encodeSec_getD _ hw15 b r hr_lt
                    dsimp only [secCirc]
                    rw [hfm, hcirc_b b]
                  rw [hcirc_get]
                  let eb : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
                  have hedg := kPairEdge_getD d eb
                  change _ ∧ _ ∧ raw.getD (9 + 4 * eb.val + 3) 0 = d.cap eb at hedg
                  rw [hedg.2.2]
                  interval_cases r <;> rfl
                · rw [if_neg h7]
                  rw [hget_r _ _ _ (by rw [hlen7]; omega), hlen7]
                  have hrel_lt : idx - offHi < 5 := by
                    unfold kPairHighLen at hidx; omega
                  generalize idx - offHi = rel at hrel_lt ⊢
                  interval_cases rel <;> rfl

/-! ## 4. `O(k · m + 1)` Scatter Post-Processor `kPairScatterPostRegion` -/

/-- Scatter loop state: `((rem, t), (outFlows, koi, yFlows))`. -/
private abbrev ScatterState := (ℕ × ℕ) × (List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ))

private def scatterRem (s : ScatterState) : ℕ := s.1.1
private def scatterDone (_ : ScatterState) : ℕ := 0

private def scatterStep (s : ScatterState) : ScatterState :=
  let rem := s.1.1
  let t := s.1.2
  let outFl := s.2.1
  let koi := s.2.2.1
  let yFl := s.2.2.2
  ((rem - 1, t + 1), (outFl.set (koi.getD t 0) (yFl.getD t (0, 0)), koi, yFl))

private noncomputable def scatterStepRegion : VerifiedRegion scatterStep :=
  verified_action(scatterStep)

private noncomputable def scatterProbe : CheckedProbe (Countdown.more scatterRem scatterDone) :=
  compile_checked_probe(Countdown.more scatterRem scatterDone)

private def scatterBound :
    IterationBound (Kernel.call scatterStep scatterStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm1 : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm1, by simpa using h11, by simpa using h12, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm1, hrem, ht, hout, hkoi, hyfl⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have htv := SizeOK.nat_iff.mp ht
    have hp : SizeOK m (s.2.2.2.getD s.1.2 (0, 0)) := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.rowGet hyfl
        (SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm1, SizeOK.nat_iff.mpr hm1⟩)
    exact ⟨hm1, SizeOK.nat_iff.mpr (by unfold scatterStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold scatterStep; dsimp only; omega),
      SizeOK.rowSet hout hp, hkoi, hyfl⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, ht, hout, hkoi, hyfl⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), ht.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hout.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hkoi.widen (by omega), hyfl.widen (by omega)⟩⟩⟩

private instance : Growth scatterRem := by unfold scatterRem; infer_instance

private noncomputable def scatterLoopRegion :
    VerifiedRegion (Countdown.output scatterRem scatterDone scatterStep) :=
  VerifiedRegion.countdown scatterRem scatterDone scatterStep scatterStepRegion scatterProbe
    (fun _ _ => rfl) scatterBound

/-- Scatter `y.2.2.1` (length `M_keep`) into a `k * m`-length list at indices `koi[t]`. -/
def kPairScatterPost (inp : Output × (MultiPrepResult × List ℕ)) : Output :=
  let y := inp.1
  let prep := inp.2.1
  let raw := inp.2.2
  if y.1 = 1 then
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    let M := prep.1.2.1
    let koi := prep.2.2.2.2.2.1
    let fl0 := List.replicate (k * m) (0, 0)
    let st := Countdown.output scatterRem scatterDone scatterStep ((M, 0), (fl0, koi, y.2.2.1))
    (1, y.2.1, st.2.1, [])
  else
    (0, 1, [], [])

theorem kPairScatterPost_flag (inp : Output × (MultiPrepResult × List ℕ)) :
    (kPairScatterPost inp).1 = if inp.1.1 = 1 then 1 else 0 := by
  unfold kPairScatterPost; dsimp only; split_ifs <;> rfl

private abbrev PairPostIn := Output × (MultiPrepResult × List ℕ)
private def pairPostTest (z : PairPostIn) : Prop := z.1.1 = 1
private instance : DecidablePred pairPostTest := fun z => inferInstanceAs (Decidable (z.1.1 = 1))
private noncomputable def pairPostProbe : CheckedProbe pairPostTest :=
  compile_checked_probe(pairPostTest)

private def pairPostAcc0 (z : PairPostIn) : ℕ × (ℕ × ℕ × List ℕ × List (ℕ × ℕ)) :=
  (z.2.2.getD 5 0 * z.2.2.getD 4 0,
   (z.1.2.1, z.2.1.1.2.1, z.2.1.2.2.2.2.2.1, z.1.2.2.1))
private def pairPostAcc1 (z : List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ScatterState × ℕ :=
  (((z.2.2.1, 0), (z.1, z.2.2.2.1, z.2.2.2.2)), z.2.1)
private def pairPostAcc2 (z : ScatterState × ℕ) : ℕ × (ℕ × ScatterState) :=
  (0, (z.2, z.1))
private def pairPostAcc3 (z : List (ℕ × ℕ) × (ℕ × ScatterState)) : Output :=
  (1, z.2.1, z.2.2.2.1, z.1)

private def pairPostRej0 (z : PairPostIn) : ℕ × PairPostIn := (0, z)
private def pairPostRej1 (z : List (ℕ × ℕ) × PairPostIn) : ℕ × (List (ℕ × ℕ) × PairPostIn) := (0, z)
private def pairPostRej2 (z : List (ℕ × ℕ) × (List (ℕ × ℕ) × PairPostIn)) : Output :=
  (0, 1, z.2.1, z.1)

/-- Compiled `O(k · m + M_keep + 1)` region computing `kPairScatterPost`. -/
noncomputable def kPairScatterPostRegion : VerifiedRegion kPairScatterPost :=
  let rAcc : VerifiedRegion (fun z : PairPostIn =>
      let fl0 := List.replicate (z.2.2.getD 5 0 * z.2.2.getD 4 0) (0, 0)
      let st := Countdown.output scatterRem scatterDone scatterStep
        ((z.2.1.1.2.1, 0), (fl0, z.2.1.2.2.2.2.2.1, z.1.2.2.1))
      ((1, z.1.2.1, st.2.1, []) : Output)) :=
    ((((verified_action(pairPostAcc0))
      |>.thenDo (zeroPairsRegion.first (ℕ × ℕ × List ℕ × List (ℕ × ℕ))))
      |>.thenDo (verified_action(pairPostAcc1)))
      |>.thenDo (scatterLoopRegion.first ℕ)
      |>.thenDo (verified_action(pairPostAcc2))
      |>.thenDo (zeroPairsRegion.first (ℕ × ScatterState))
      |>.thenDo (verified_action(pairPostAcc3))).congr (fun _ => rfl)
  let rRej : VerifiedRegion (fun _ : PairPostIn => ((0, 1, [], []) : Output)) :=
    (((verified_action(pairPostRej0))
      |>.thenDo (zeroPairsRegion.first PairPostIn)
      |>.thenDo (verified_action(pairPostRej1)))
      |>.thenDo (zeroPairsRegion.first (List (ℕ × ℕ) × PairPostIn))
      |>.thenDo (verified_action(pairPostRej2))).congr (fun _ => rfl)
  (VerifiedRegion.branch pairPostTest pairPostProbe rAcc rRej).congr (fun _ => rfl)

theorem kPairScatterPostRegion_cost (inp : Output × (MultiPrepResult × List ℕ)) :
    let m := inp.2.2.getD 4 0
    let k := inp.2.2.getD 5 0
    let M := inp.2.1.1.2.1
    kPairScatterPostRegion.plan.cost inp ≤ 6 * (k * m) + 3 * M + 30 := by
  intro m k M
  dsimp only [kPairScatterPostRegion, VerifiedRegion.congr, VerifiedRegion.branch,
    VerifiedRegion.thenDo, VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr,
    Algorithm.branchMetered, Algorithm.thenDo, Algorithm.first, Algorithm.act,
    pairPostTest, pairPostAcc0, pairPostAcc1, pairPostAcc2, pairPostAcc3,
    pairPostRej0, pairPostRej1, pairPostRej2]
  split_ifs
  · have hz1 := zeroPairsRegion_cost (k * m)
    have hz0 := zeroPairsRegion_cost 0
    have hl := countdown_charge_le_const_one scatterDone scatterStep M
      ((M, 0), (List.replicate (k * m) (0, 0), inp.2.1.2.2.2.2.2.1, inp.1.2.2.1))
    dsimp only [scatterLoopRegion, VerifiedRegion.countdown, Countdown.metered, scatterRem,
      scatterStepRegion, VerifiedRegion.action, Algorithm.act]
    dsimp only [m, k, M] at hz1 hz0 hl ⊢
    omega
  · have hz0 := zeroPairsRegion_cost 0
    omega

private theorem scatter_inv (d : KCommodityPairData) (prep : MultiPrepResult)
    (hspec : MultiPrepSpec d.toMultiflow prep) (yFl : List (ℕ × ℕ)) :
    ∀ (rem t : ℕ) (outFl : List (ℕ × ℕ)),
      t + rem = prep.1.2.1 →
      outFl.length = d.k * d.m →
      (∀ orig < d.k * d.m,
        (∀ j < t, prep.2.2.2.2.2.1.getD j 0 = orig →
          outFl.getD orig (0, 0) = yFl.getD j (0, 0)) ∧
        ((∀ j < t, prep.2.2.2.2.2.1.getD j 0 ≠ orig) → outFl.getD orig (0, 0) = (0, 0))) →
      let fin := Countdown.run scatterDone scatterStep rem
        ((rem, t), (outFl, prep.2.2.2.2.2.1, yFl))
      fin.2.1.length = d.k * d.m ∧
      (∀ orig < d.k * d.m,
        (∀ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 = orig →
          fin.2.1.getD orig (0, 0) = yFl.getD j (0, 0)) ∧
        ((∀ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 ≠ orig) →
          fin.2.1.getD orig (0, 0) = (0, 0))) := by
  intro rem
  induction rem with
  | zero =>
    intro t outFl hsum hlen hinv
    have ht : t = prep.1.2.1 := by omega
    subst ht
    exact ⟨hlen, hinv⟩
  | succ rem ih =>
    intro t outFl hsum hlen hinv
    simp only [Countdown.run, scatterDone, if_true]
    unfold scatterStep; dsimp only
    have ht_lt : t < prep.1.2.1 := by omega
    have horig_lt : prep.2.2.2.2.2.1.getD t 0 < outFl.length := by
      rw [hlen]; exact hspec.koi_lt t ht_lt
    refine ih (t + 1) _ (by omega) (by simp [hlen]) fun orig horig => ⟨?_, ?_⟩
    · intro j hj hkoi_j
      by_cases hjt : j = t
      · subst hjt
        rw [← hkoi_j, List.getD_eq_getElem?_getD, List.getElem?_set_self horig_lt, Option.getD_some]
      · have hne_orig : prep.2.2.2.2.2.1.getD t 0 ≠ orig := by
          rw [← hkoi_j]
          exact ne_of_gt (hspec.koi_strict j t (by omega) ht_lt)
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_orig, ← List.getD_eq_getElem?_getD]
        exact (hinv orig horig).1 j (by omega) hkoi_j
    · intro hne_all
      have hne_t : prep.2.2.2.2.2.1.getD t 0 ≠ orig := hne_all t (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_t, ← List.getD_eq_getElem?_getD]
      exact (hinv orig horig).2 (fun j hj => hne_all j (by omega))

theorem kPairScatterPost_accepts_output (x : KCommodityPairInput)
    {prep : MultiPrepResult} (hspec : MultiPrepSpec x.1.toMultiflow prep)
    (hAll : prep.1.1 = x.1.k)
    {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2)
    (y : Output) (hy1 : y.1 = 1)
    (hy : HighInput.accepts (kPairToHigh x hspec hAll hsf2) y) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    let prep2 : MultiPrepResult :=
      (prep.1, (prep.2.1, prep.2.2.1, prep.2.2.2.1, prep.2.2.2.2.1, prep.2.2.2.2.2.1, sf2))
    KCommodityPairInput.accepts x (kPairScatterPost (y, (prep2, raw))) := by
  rcases x with ⟨d, hv⟩
  intro raw prep2
  have hhdr := kPairHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧ _ at hhdr
  unfold kPairScatterPost; dsimp only [prep2]
  rw [if_pos hy1, hhdr.2.1, hhdr.2.2.1]
  have hsc := scatter_inv d prep hspec y.2.2.1 prep.1.2.1 0
    (List.replicate (d.k * d.m) (0, 0)) (by omega) List.length_replicate
    (fun orig horig => ⟨fun _ hj _ => by omega, fun _ => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact horig),
        List.getElem_replicate]⟩)
  dsimp only [Countdown.output, scatterRem]
  refine kPairPost_accepts ⟨d, hv⟩ hspec hAll hsf2 y hy _ hy.1 hsc.1 fun i e => ?_
  have hflat_lt : i.val * d.m + e.val < d.k * d.m := kMulti_flat_lt i.isLt e.isLt
  unfold Output.commFlow kPairExtractFlow
  dsimp only
  by_cases hex : ∃ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 = i.val * d.m + e.val
  · obtain ⟨j, hj, hkoi_j⟩ := hex
    rw [(hsc.2 (i.val * d.m + e.val) hflat_lt).1 j hj hkoi_j]
    symm
    rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin prep.1.2.1)]
    · rw [if_pos hkoi_j]; rfl
    · intro t _ hne
      rw [if_neg]; intro hEq
      have hkeq : prep.2.2.2.2.2.1.getD t.val 0 = prep.2.2.2.2.2.1.getD j 0 :=
        hEq.trans hkoi_j.symm
      have hteq : t.val = j := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact absurd hkeq (ne_of_lt (hspec.koi_strict t.val j hlt hj))
        · exact absurd hkeq.symm (ne_of_lt (hspec.koi_strict j t.val hgt t.isLt))
      exact hne (Fin.ext hteq)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · push Not at hex
    rw [(hsc.2 (i.val * d.m + e.val) hflat_lt).2 hex]
    have hr0 : readNumber y.2.1 (0, 0) = 0 := by unfold readNumber; simp
    rw [hr0]
    symm
    exact Finset.sum_eq_zero fun t _ => by rw [if_neg (hex t.val t.isLt)]

/-! ## 5. Full Compiled Solver Region & `tKCommodityPair` -/

private abbrev KPairBranchIn := (MultiPrepResult × List ℕ) × List ℕ
private def kPairInfeasTest (z : KPairBranchIn) : Prop :=
  z.1.1.1.1 < z.1.2.getD 5 0
private instance : DecidablePred kPairInfeasTest :=
  fun z => inferInstanceAs (Decidable (z.1.1.1.1 < z.1.2.getD 5 0))
private noncomputable def kPairInfeasProbe : CheckedProbe kPairInfeasTest :=
  compile_checked_probe(kPairInfeasTest)

private def kPairInfeas0 (z : KPairBranchIn) : ℕ × KPairBranchIn := (0, z)
private def kPairInfeas1 (z : List (ℕ × ℕ) × KPairBranchIn) :
    ℕ × (List (ℕ × ℕ) × KPairBranchIn) := (0, z)
private def kPairInfeas2 (z : List (ℕ × ℕ) × (List (ℕ × ℕ) × KPairBranchIn)) : Output :=
  (1, 1, z.2.1, z.1)

private def kPairAssocIn (z : (List ℕ × (MultiPrepResult × List ℕ)) × List ℕ) :
    (List ℕ × List ℕ) × (MultiPrepResult × List ℕ) :=
  ((z.1.1, z.2), z.1.2)

private def kPairRun (highRun : List ℕ × List ℕ → Output) (inp : List ℕ × List ℕ) : Output :=
  let prep := prepAllComms (pairToMultiRaw inp.1)
  if prep.1.1 < inp.1.getD 5 0 then
    (1, 1, [], [])
  else
    let prep2 := (pairAugmentKeep (prep, inp.1)).1
    kPairScatterPost (highRun (kPairEmitHigh prep2 inp.1, inp.2), (prep2, inp.1))

private noncomputable def kPairInfeasRegion :
    VerifiedRegion (fun _ : KPairBranchIn => ((1, 1, [], []) : Output)) :=
  (((verified_action(kPairInfeas0))
    |>.thenDo (zeroPairsRegion.first KPairBranchIn)
    |>.thenDo (verified_action(kPairInfeas1)))
    |>.thenDo (zeroPairsRegion.first (List (ℕ × ℕ) × KPairBranchIn))
    |>.thenDo (verified_action(kPairInfeas2))).congr (fun _ => rfl)

private noncomputable def kPairActRegion (highRun : List ℕ × List ℕ → Output)
    (R_high : VerifiedRegion highRun) :
    VerifiedRegion (fun z : KPairBranchIn =>
      let prep2 := (pairAugmentKeep z.1).1
      kPairScatterPost (highRun (kPairEmitHigh prep2 z.1.2, z.2), (prep2, z.1.2))) :=
  (((pairAugmentKeepRegion.first (List ℕ))
    |>.thenDo (kPairEmitHighKeepRegion.first (List ℕ)))
    |>.thenDo (verified_action(kPairAssocIn))
    |>.thenDo (R_high.first (MultiPrepResult × List ℕ))
    |>.thenDo kPairScatterPostRegion).congr (fun _ => rfl)

private noncomputable def kPairFullRegion (highRun : List ℕ × List ℕ → Output)
    (R_high : VerifiedRegion highRun) : VerifiedRegion (kPairRun highRun) :=
  ((pairPrepKeepRegion.first (List ℕ))
    |>.thenDo (VerifiedRegion.branch kPairInfeasTest kPairInfeasProbe
      kPairInfeasRegion (kPairActRegion highRun R_high))).congr
    (fun inp => by
      change (if (prepAllComms (pairToMultiRaw inp.1)).1.1 < inp.1.getD 5 0 then _ else _) =
        kPairRun highRun inp
      rfl)

private theorem kPairFullRegion_cost {highRun : List ℕ × List ℕ → Output}
    (R_high : VerifiedRegion highRun) (raw xs : List ℕ) :
    (kPairFullRegion highRun R_high).plan.cost (raw, xs) =
      pairPrepKeepRegion.plan.cost raw +
        (1 + if (prepAllComms (pairToMultiRaw raw)).1.1 < raw.getD 5 0 then
          1 + zeroPairsRegion.plan.cost 0 + 1 + zeroPairsRegion.plan.cost 0 + 1
        else
          pairAugmentKeepRegion.plan.cost (prepAllComms (pairToMultiRaw raw), raw) +
            kPairEmitHighKeepRegion.plan.cost
              (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)) + 1 +
            R_high.plan.cost
              (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs) +
            kPairScatterPostRegion.plan.cost
              (highRun
                (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs),
               pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw))) := rfl

/-- Compiled small-word `VerifiedRegion` solver for `KCommodityPairInput` (for reuse as a
subroutine in downstream applications as well as proving `tKCommodityPair`). -/
theorem kCommodityPairSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      ∀ (x : KCommodityPairInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ,
          (run (raw, xs)).1 = 1 → KCommodityPairInput.accepts x (run (raw, xs))) ∧
        (∀ xs : List ℕ,
          (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨highRun, R_high, C_tapeH, d_tapeH, C_costH, d_costH, _C_metH, _d_metH, hHigh⟩ :=
    highSolverRegion a
  -- Scale ratio: `logScale h ≤ C_log * logScale x` with `C_log = 111` (`96 + 2 * 6 + 3`)
  let C_log : ℕ := 111
  have hlog_ratio : ∀ (x : KCommodityPairInput) {prep : MultiPrepResult}
      (hspec : MultiPrepSpec x.1.toMultiflow prep) (hAll : prep.1.1 = x.1.k)
      {sf2 : List ℕ} (hsf2 : PairStartSpec x.1 prep sf2),
      logScale (kPairToHigh x hspec hAll hsf2) ≤ C_log * logScale x := by
    intro x prep hspec hAll sf2 hsf2
    unfold logScale
    exact clog_le_mul_of_poly (kPair_R_two x) (kPairToHigh_R_poly x hspec hAll hsf2)
  let C_tape : ℕ := 4 * C_tapeH * C_log ^ d_tapeH + 1
  let d_tape : ℕ := d_tapeH
  let C_cost : ℕ := 4 * C_costH * C_log ^ d_costH + 5000
  let d_cost : ℕ := max d_costH 1
  refine ⟨kPairRun highRun, kPairFullRegion highRun R_high, C_tape, d_tape, C_cost, d_cost, fun x => ?_⟩
  intro raw tapeNeed
  have hpm := pairToMultiRaw_eq x.1
  have hprep : MultiPrepSpec x.1.toMultiflow (prepAllComms (pairToMultiRaw raw)) := by
    change MultiPrepSpec x.1.toMultiflow
      (prepAllComms (pairToMultiRaw (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    rw [hpm]
    exact prepAllComms_spec x.1.toMultiflow x.2.toMultiflow
  have hhdr := kPairHeader_getD x.1
  change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
    raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Soundness
    intro xs hfl
    unfold kPairRun at hfl ⊢
    dsimp only at hfl ⊢
    split_ifs with hinf
    · rw [hhdr.2.2.1] at hinf
      exact kPair_infeasible_accepts x hprep hinf
    · rw [if_neg hinf] at hfl
      rw [hhdr.2.2.1] at hinf
      have hAll : (prepAllComms (pairToMultiRaw raw)).1.1 = x.1.k := by
        have hle : (prepAllComms (pairToMultiRaw raw)).1.1 ≤ x.1.k := hprep.aCnt_le
        omega
      have hsf2 : PairStartSpec x.1 (prepAllComms (pairToMultiRaw raw))
          (pairAugmentSF (prepAllComms (pairToMultiRaw raw)) raw) :=
        pairAugmentSF_spec x.1 x.2 hprep hAll
      have hy_flag : (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs)).1 = 1 := by
        rw [kPairScatterPost_flag] at hfl
        split_ifs at hfl with h1
        exact h1
      have hy_acc : HighInput.accepts (kPairToHigh x hprep hAll hsf2)
          (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs)) := by
        have heq : kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw =
            Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kPairToHigh x hprep hAll hsf2)) :=
          kPairEmitHigh_eq x hprep hAll hsf2
        rw [heq] at hy_flag ⊢
        exact (hHigh (kPairToHigh x hprep hAll hsf2)).1 xs hy_flag
      exact kPairScatterPost_accepts_output x hprep hAll hsf2 _ hy_flag hy_acc
  · -- 2. Binary flag
    intro xs
    unfold kPairRun; dsimp only
    by_cases hinf : (prepAllComms (pairToMultiRaw raw)).1.1 < raw.getD 5 0
    · rw [if_pos hinf]; right; rfl
    · rw [if_neg hinf, kPairScatterPost_flag]
      by_cases h1 : (highRun (kPairEmitHigh
          (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs)).1 = 1
      · rw [if_pos h1]; right; rfl
      · rw [if_neg h1]; left; rfl
  · -- 3. Cost
    intro xs
    have hdims := kPair_dims_le_size x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hlog_ge1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    have hcost_prep := pairPrepKeepRegion_cost raw
    dsimp only at hcost_prep
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at hcost_prep
    rw [kPairFullRegion_cost]
    by_cases hinf : (prepAllComms (pairToMultiRaw raw)).1.1 < raw.getD 5 0
    · rw [if_pos hinf, zeroPairsRegion_cost]
      have h1 : pairPrepKeepRegion.plan.cost raw + (1 + (1 + (6 * 0 + 5) + 1 + (6 * 0 + 5) + 1)) ≤
          5000 * (PublicInput.size x + xs.length + 1) := by omega
      calc _ ≤ 5000 * (PublicInput.size x + xs.length + 1) := h1
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) :=
            Nat.mul_le_mul_right _ (by dsimp only [C_cost]; omega)
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
            Nat.le_mul_of_pos_right _ hlog_ge1
    · rw [if_neg hinf]
      rw [hhdr.2.2.1] at hinf
      have hAll : (prepAllComms (pairToMultiRaw raw)).1.1 = x.1.k := by
        have hle : (prepAllComms (pairToMultiRaw raw)).1.1 ≤ x.1.k := hprep.aCnt_le
        omega
      have hsf2 : PairStartSpec x.1 (prepAllComms (pairToMultiRaw raw))
          (pairAugmentSF (prepAllComms (pairToMultiRaw raw)) raw) :=
        pairAugmentSF_spec x.1 x.2 hprep hAll
      set h := kPairToHigh x hprep hAll hsf2
      have haug_c := pairAugmentKeepRegion_cost (prepAllComms (pairToMultiRaw raw), raw)
      dsimp only at haug_c
      rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at haug_c
      have hemit_c := kPairEmitHighKeepRegion_cost
        (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw))
      change kPairEmitHighKeepRegion.plan.cost
          (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)) ≤
        6 * kPairHighLen (raw.getD 3 0) (raw.getD 5 0)
          (prepAllComms (pairToMultiRaw raw)).1.2.1 (prepAllComms (pairToMultiRaw raw)).1.2.2 +
        6 * Nat.log2 (raw.getD 4 0 + 2) + 30 at hemit_c
      rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at hemit_c
      have hpost_c := kPairScatterPostRegion_cost
        (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs),
         pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw))
      change kPairScatterPostRegion.plan.cost
          (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs),
           pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)) ≤
        6 * (raw.getD 5 0 * raw.getD 4 0) + 3 * (prepAllComms (pairToMultiRaw raw)).1.2.1 + 30 at hpost_c
      rw [hhdr.2.1, hhdr.2.2.1] at hpost_c
      have hlogm : Nat.log2 (x.1.m + 2) ≤ x.1.m + 2 := Nat.log2_le_self _
      have hM_le : (prepAllComms (pairToMultiRaw raw)).1.2.1 ≤ x.1.k * x.1.m := hprep.mKeep_le
      have hK_le : (prepAllComms (pairToMultiRaw raw)).1.2.2 ≤ x.1.m := hprep.kAct_le
      have hlen_le : kPairHighLen x.1.n x.1.k
          (prepAllComms (pairToMultiRaw raw)).1.2.1
          (prepAllComms (pairToMultiRaw raw)).1.2.2 ≤
          80 * (PublicInput.size x + 1) := by
        unfold kPairHighLen; omega
      have hhigh_c := (hHigh h).2.2.1 xs
      have hsz_h : PublicInput.size h ≤ 4 * PublicInput.size x :=
        kPairToHigh_size_le x hprep hAll hsf2
      have hlog_h : logScale h ≤ C_log * logScale x := hlog_ratio x hprep hAll hsf2
      have hhigh_scaled :
          R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs) ≤
          (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost := by
        have hsum : PublicInput.size h + xs.length + 1 ≤
            4 * (PublicInput.size x + xs.length + 1) := by omega
        have hlp : (logScale h) ^ d_costH ≤ C_log ^ d_costH * (logScale x) ^ d_cost := by
          calc (logScale h) ^ d_costH
              ≤ (C_log * logScale x) ^ d_costH := Nat.pow_le_pow_left hlog_h _
            _ = C_log ^ d_costH * (logScale x) ^ d_costH := mul_pow _ _ _
            _ ≤ C_log ^ d_costH * (logScale x) ^ d_cost :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
        calc R_high.plan.cost _
            ≤ C_costH * (PublicInput.size h + xs.length + 1) * (logScale h) ^ d_costH := hhigh_c
          _ ≤ C_costH * (4 * (PublicInput.size x + xs.length + 1)) *
                (C_log ^ d_costH * (logScale x) ^ d_cost) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum) hlp
          _ = (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
                (logScale x) ^ d_cost := by ring
      have hpre_le : pairPrepKeepRegion.plan.cost raw +
          (1 + (pairAugmentKeepRegion.plan.cost (prepAllComms (pairToMultiRaw raw), raw) +
            kPairEmitHighKeepRegion.plan.cost
              (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)) + 1 +
            kPairScatterPostRegion.plan.cost
              (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs),
               pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)))) ≤
          5000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        have h0 : pairPrepKeepRegion.plan.cost raw +
            (1 + (pairAugmentKeepRegion.plan.cost (prepAllComms (pairToMultiRaw raw), raw) +
              kPairEmitHighKeepRegion.plan.cost
                (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)) + 1 +
              kPairScatterPostRegion.plan.cost
                (highRun (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs),
                 pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)))) ≤
            5000 * (PublicInput.size x + xs.length + 1) := by omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlog_ge1)
      have hdist : C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          (4 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost +
          5000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        dsimp only [C_cost]; ring
      have hhigh_eq : R_high.plan.cost
          (kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw, xs) =
          R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs) := by
        have heq : kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw =
            Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h) :=
          kPairEmitHigh_eq x hprep hAll hsf2
        rw [heq]
      rw [hhigh_eq]
      omega
  · -- 4. Risk
    intro N hN
    by_cases hinf : (prepAllComms (pairToMultiRaw raw)).1.1 < raw.getD 5 0
    · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
      · have htf : tapeFraction N (fun _ => False) = 0 := by
          unfold tapeFraction; simp
        rw [htf]; simp only [Rat.cast_zero]; positivity
      · unfold kPairRun; dsimp only; rw [if_pos hinf]
    · have hinf' := hinf
      rw [hhdr.2.2.1] at hinf'
      have hAll : (prepAllComms (pairToMultiRaw raw)).1.1 = x.1.k := by
        have hle : (prepAllComms (pairToMultiRaw raw)).1.1 ≤ x.1.k := hprep.aCnt_le
        omega
      have hsf2 : PairStartSpec x.1 (prepAllComms (pairToMultiRaw raw))
          (pairAugmentSF (prepAllComms (pairToMultiRaw raw)) raw) :=
        pairAugmentSF_spec x.1 x.2 hprep hAll
      set h := kPairToHigh x hprep hAll hsf2
      have hneed : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤ N := by
        have hsz_h := kPairToHigh_size_le x hprep hAll hsf2
        have hlog_h := hlog_ratio x hprep hAll hsf2
        have h1 : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤
            (4 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
          calc C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH
              ≤ C_tapeH * (4 * PublicInput.size x) * (C_log * logScale x) ^ d_tapeH :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_h) (Nat.pow_le_pow_left hlog_h _)
            _ = C_tapeH * (4 * PublicInput.size x) * (C_log ^ d_tapeH * (logScale x) ^ d_tapeH) := by
                rw [mul_pow]
            _ = (4 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
                dsimp only [d_tape]; ring
        refine h1.trans (le_trans ?_ hN)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tape]; omega))
      obtain ⟨bad, hbad_frac, hbad_ok⟩ := (hHigh h).2.2.2.2 N hneed
      refine ⟨bad, ?_, fun bs hbs hnb => ?_⟩
      · refine hbad_frac.trans ?_
        have hRpos : (0 : ℝ) < (PublicInput.R x : ℝ) ^ a := by
          have : (0 : ℝ) < (PublicInput.R x : ℝ) := by
            exact_mod_cast (by have := kPair_R_two x; omega : 0 < PublicInput.R x)
          positivity
        have hRle : (PublicInput.R x : ℝ) ^ a ≤ (PublicInput.R h : ℝ) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast kPairToHigh_R_ge x hprep hAll hsf2) a
        exact one_div_le_one_div_of_le hRpos hRle
      · unfold kPairRun; dsimp only
        rw [if_neg hinf, kPairScatterPost_flag]
        have heq_emit : kPairEmitHigh (pairAugmentKeep (prepAllComms (pairToMultiRaw raw), raw)).1 raw =
            Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h) :=
          kPairEmitHigh_eq x hprep hAll hsf2
        have hok := hbad_ok bs hbs hnb
        rw [heq_emit, hok, if_pos rfl]

/-- **T-k-commodity-pair:** `(1 + ε)`-approximate minimum-congestion directed `(s_i, t_i)`-pair
`k`-commodity flow (without `start_pos`, handling arbitrary DAGs, disconnected graphs, and
infeasible instances) in `Õ(k · (n + m) / ε)` word-RAM time. -/
theorem tKCommodityPair (a : ℕ) : TKCommodityPair a := by
  obtain ⟨run, R_reg, C_tape, d_tape, C_cost, d_cost, hspec⟩ := kCommodityPairSolverRegion a
  refine solvesNearLinear_of_region R_reg C_tape d_tape C_cost d_cost 40 2 5
    kPair_size_pos kPair_R_two kPair_size_le_R
    (fun x => by
      have h1 := kPair_encode_len_bound x
      rw [pow_zero, Nat.mul_one] at h1
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ hlog1)))
    kPair_encode_metric_bound
    (fun x xs h1 => (hspec x).1 xs h1)
    (fun x xs => (hspec x).2.1 xs)
    (fun x xs => (hspec x).2.2.1 xs)
    (fun x N hN => (hspec x).2.2.2 N hN)

end BlockFlow.Word.Applications.Multi
