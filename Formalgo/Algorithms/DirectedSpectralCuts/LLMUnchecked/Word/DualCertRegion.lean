import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCertMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepRegion
import MachineKit.MovingRegion

set_option linter.all false

/-!
# Compiled Word-RAM Near-Linear Dual-Certificate Extractor (`DualCertRegion.lean`)

Compiles the reduction of `DualCertMath.lean` (`THEORY.md` §3.1, Lemma 7.3) into a standalone
small-word `VerifiedRegion` solver `dualCertSolverRegion (a : ℕ)` with:
- unconditional soundness: flag `= 1` always guarantees `DualCertData.Accepts`,
- binary flag (`0` or `1`),
- near-linear word-RAM cost `O((n + m + xs.length + 1) · (log R)^d)`,
- polynomial output `inputMetric`, and
- failure probability `≤ 1 / I.R ^ a` on uniform random bit tapes of length
  `N ≥ C_tape · (n + m + 1) · (log R)^d_tape`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Applications.Multi

/-! ## 0. Primitive IR Helpers (`natMax`, `natMin`) -/

private def dcMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private def dcMin (a b : ℕ) : ℕ := if a ≤ b then a else b

private theorem dcMax_eq (a b : ℕ) : dcMax a b = max a b := by
  unfold dcMax; split_ifs <;> omega

private theorem dcMin_eq (a b : ℕ) : dcMin a b = min a b := by
  unfold dcMin; split_ifs <;> omega

private def dcMultIR (n m cBarInNum ellMax deltaNum deltaDen : ℕ) : ℕ :=
  dcMax (2 * (n + m) + 2)
    (dcMax (5 * cBarInNum)
      (dcMax ellMax
        (dcMax deltaDen
          (dcMax deltaNum
            (10 * (m * cBarInNum * ellMax + deltaNum) + 1)))))

private theorem dcMultIR_eq (n m cBarInNum ellMax deltaNum deltaDen : ℕ) :
    dcMultIR n m cBarInNum ellMax deltaNum deltaDen =
      dcMult n m cBarInNum ellMax deltaNum deltaDen := by
  unfold dcMultIR dcMult; simp only [dcMax_eq]

private theorem log2_le_of_mul_pow {C d R : ℕ} (x : ℕ)
    (hx : x ≤ C * R ^ d) :
    x.log2 ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

/-! ## 1. Gate-Graph Builder Region (`buildGateFlatKeepRegion`) -/

private def gateTailWord (x : DualCertFlat) (a : ℕ) : ℕ :=
  if a < x.1.1 then 2 * a else 2 * x.2.1.getD (a - x.1.1) 0 + 1

private def gateHeadWord (x : DualCertFlat) (a : ℕ) : ℕ :=
  if a < x.1.1 then 2 * a + 1 else 2 * x.2.2.1.getD (a - x.1.1) 0

private def gateBuildWork (x : DualCertFlat) : ℕ := 3 * (x.1.1 + x.1.2.1) + 4
private instance : Growth gateBuildWork := by unfold gateBuildWork; infer_instance

private noncomputable def gateTailKeepReg :
    VerifiedRegion (fun x : DualCertFlat =>
      (x, (List.range (x.1.1 + x.1.2.1)).map (gateTailWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DualCertFlat => x.1.1 + x.1.2.1) gateTailWord,
    gateBuildWork, fill_cost (fun x : DualCertFlat => x.1.1 + x.1.2.1) gateTailWord)

private noncomputable def gateHeadKeepReg :
    VerifiedRegion (fun x : DualCertFlat =>
      (x, (List.range (x.1.1 + x.1.2.1)).map (gateHeadWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DualCertFlat => x.1.1 + x.1.2.1) gateHeadWord,
    gateBuildWork, fill_cost (fun x : DualCertFlat => x.1.1 + x.1.2.1) gateHeadWord)

/-- Retaining `O(n + m + 1)` region building the flat `G_gate` graph from `DualCertFlat`. -/
noncomputable def buildGateFlatKeepRegion :
    VerifiedRegion (fun x : DualCertFlat => (x, buildGateFlat x)) :=
  (gateTailKeepReg
    |>.thenDo (gateHeadKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DualCertFlat × List ℕ) × List ℕ =>
        (z.1.1, (((2 * z.1.1.1.1, z.1.1.1.1 + z.1.1.1.2.1), (z.2, z.1.2)) : FlatGraph)))))
    |>.congr (fun _ => rfl)

theorem buildGateFlatKeepRegion_cost (x : DualCertFlat) :
    buildGateFlatKeepRegion.plan.cost x ≤ 6 * (x.1.1 + x.1.2.1) + 12 := by
  dsimp only [buildGateFlatKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((3 * (x.1.1 + x.1.2.1) + 4) + (3 * (x.1.1 + x.1.2.1) + 4)) + 1 ≤ _
  omega

/-! ## 2. Positive-Intra-Arc Check (`dcHasPosIntraKeepRegion`) -/

private abbrev HasPosCtx := DualCertFlat × SccTopoOut

private def hasPosStep (ctx : HasPosCtx) (acc e : ℕ) : ℕ :=
  if ctx.2.2.2.getD (ctx.1.1.1 + e) 0 = 1 then
    if 0 < ctx.1.2.2.2.2.2.getD e 0 then 1 else acc
  else acc

private theorem hasPosStep_eq (ctx : HasPosCtx) (acc e : ℕ) :
    hasPosStep ctx acc e =
      (if ctx.2.2.2.getD (ctx.1.1.1 + e) 0 = 1 ∧ 0 < ctx.1.2.2.2.2.2.getD e 0 then 1 else acc) := by
  unfold hasPosStep; split_ifs <;> simp_all

private def hasPosWork (z : HasPosCtx × ℕ) : ℕ := 4 * z.1.1.1.2.1 + 3
private instance : Growth hasPosWork := by unfold hasPosWork; infer_instance

private noncomputable def hasPosFoldReg :
    VerifiedRegion (fun z : HasPosCtx × ℕ =>
      (z.1, (List.range z.1.1.1.2.1).foldl (hasPosStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : HasPosCtx => c.1.1.2.1) hasPosStep,
    hasPosWork, foldPlan_cost (fun c : HasPosCtx => c.1.1.2.1) hasPosStep)

/-- Retaining `O(m + 1)` region checking whether any intra-SCC original arc has `ellNum > 0`. -/
noncomputable def dcHasPosIntraKeepRegion :
    VerifiedRegion (fun c : HasPosCtx => (c, dcHasPosIntra c.1 c.2.2.2)) :=
  ((verified_action(fun c : HasPosCtx => (c, (0 : ℕ))))
    |>.thenDo hasPosFoldReg).congr (fun c => by
      dsimp only [dcHasPosIntra]
      congr 1; congr 1; funext acc e; exact hasPosStep_eq c acc e)

theorem dcHasPosIntraKeepRegion_cost (c : HasPosCtx) :
    dcHasPosIntraKeepRegion.plan.cost c ≤ 4 * c.1.1.2.1 + 6 := by
  dsimp only [dcHasPosIntraKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change 1 + (4 * c.1.1.2.1 + 3) ≤ _
  omega

/-! ## 3. Degenerate-Case Extractor (`dcDegenerateRegion`) -/

private def sumEllStep (x : DualCertFlat) (acc e : ℕ) : ℕ :=
  acc + x.2.2.2.2.2.getD e 0

private def sumEllWork (z : DualCertFlat × ℕ) : ℕ := 4 * z.1.1.2.1 + 3
private instance : Growth sumEllWork := by unfold sumEllWork; infer_instance

private noncomputable def sumEllFoldReg :
    VerifiedRegion (fun z : DualCertFlat × ℕ =>
      (z.1, (List.range z.1.1.2.1).foldl (sumEllStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : DualCertFlat => x.1.2.1) sumEllStep,
    sumEllWork, foldPlan_cost (fun x : DualCertFlat => x.1.2.1) sumEllStep)

private abbrev DegenCtx := (ℕ × ℕ × ℕ × ℕ) × List ℕ

private def degenPosWord (c : DegenCtx) (v : ℕ) : ℕ :=
  c.1.2.2.2 * (c.1.2.2.1 - c.2.getD (2 * v) 0)

private def degenZeroWord (_c : DegenCtx) (_v : ℕ) : ℕ := 0

private def degenWork (c : DegenCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth degenWork := by unfold degenWork; infer_instance

private noncomputable def degenPosReg :
    VerifiedRegion (fun c : DegenCtx => (c, (List.range c.1.1).map (degenPosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DegenCtx => c.1.1) degenPosWord,
    degenWork, fill_cost (fun c : DegenCtx => c.1.1) degenPosWord)

private noncomputable def degenNegReg :
    VerifiedRegion (fun c : DegenCtx => (c, (List.range c.1.1).map (degenZeroWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : DegenCtx => c.1.1) degenZeroWord,
    degenWork, fill_cost (fun c : DegenCtx => c.1.1) degenZeroWord)

/-- Compiled `O(n + m + 1)` region for `dcDegenerate`. -/
noncomputable def dcDegenerateRegion :
    VerifiedRegion (fun c : HasPosCtx => dcDegenerate c.1 c.2.1 c.2.2.1) :=
  ((verified_moving_action (fun c : HasPosCtx => ((c.1, (0 : ℕ)), (c.2.1, c.2.2.1))))
    |>.thenDo (sumEllFoldReg.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DualCertFlat × ℕ) × (ℕ × List ℕ) =>
        (((z.1.1.1.1, z.1.1.1.2.2.2.1, z.2.1, z.1.2), z.2.2) : DegenCtx)))
    |>.thenDo degenPosReg
    |>.thenDo (degenNegReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DegenCtx × List ℕ) × List ℕ =>
        (((1, z.1.1.1.2.1), (z.2, z.1.2)) : DualCertOut))))
    |>.congr (fun _ => rfl)

theorem dcDegenerateRegion_cost (c : HasPosCtx) :
    dcDegenerateRegion.plan.cost c ≤ 6 * c.1.1.1 + 4 * c.1.1.2.1 + 16 := by
  dsimp only [dcDegenerateRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (4 * c.1.1.2.1 + 3)) + 1) + (3 * c.1.1.1 + 4)) + (3 * c.1.1.1 + 4)) + 1 ≤ _
  omega

/-! ## 4. Active-Gate Array Compaction (`dcBuildActiveKeepRegion`) -/

private def countActStep (z : (ℕ × ℕ) × List ℕ) (acc a : ℕ) : ℕ :=
  if z.2.getD a 0 = 1 then acc + 1 else acc

private def countActWork (z : ((ℕ × ℕ) × List ℕ) × ℕ) : ℕ := 4 * (z.1.1.1 + z.1.1.2) + 3
private instance : Growth countActWork := by unfold countActWork; infer_instance

private noncomputable def countActFoldReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × ℕ =>
      (z.1, (List.range (z.1.1.1 + z.1.1.2)).foldl (countActStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : (ℕ × ℕ) × List ℕ => u.1.1 + u.1.2) countActStep,
    countActWork, foldPlan_cost (fun u : (ℕ × ℕ) × List ℕ => u.1.1 + u.1.2) countActStep)

private theorem countAct_eq_length (n m : ℕ) (mask : List ℕ) :
    (List.range (n + m)).foldl (countActStep ((n, m), mask)) 0 =
      (dcActArcs n m mask).length := by
  unfold dcActArcs
  have hfold : ∀ k : ℕ,
      (List.range k).foldl (countActStep ((n, m), mask)) 0 =
        ((List.range k).filter fun a => decide (mask.getD a 0 = 1)).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.filter_append, List.length_append, ih]
      unfold countActStep; dsimp only
      by_cases h1 : mask.getD k 0 = 1
      · simp only [List.getD_eq_getElem?_getD] at h1 ⊢; simp [h1]
      · simp only [List.getD_eq_getElem?_getD] at h1 ⊢; simp [h1]
  exact hfold (n + m)

private abbrev FillActState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def fillActRem (s : FillActState) : ℕ := s.1.1
private def fillActFlag (_s : FillActState) : ℕ := 0

private def fillActStep (s : FillActState) : FillActState :=
  let rem := s.1.1
  let a := s.1.2.1
  let cnt := s.1.2.2
  let mask := s.2.1
  let out := s.2.2
  if mask.getD a 0 = 1 then
    ((rem - 1, a + 1, cnt + 1), (mask, out.set cnt a))
  else
    ((rem - 1, a + 1, cnt), (mask, out))

private noncomputable def fillActStepReg : VerifiedRegion fillActStep :=
  verified_action(fillActStep)

private noncomputable def fillActProbe :
    CheckedProbe (Countdown.more fillActRem fillActFlag) :=
  compile_checked_probe(Countdown.more fillActRem fillActFlag)

private def fillActBound :
    IterationBound (Kernel.call fillActStep fillActStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122.widen (by omega),
      h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, ha, hc, hmk, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hav := SizeOK.nat_iff.mp ha
    have hcv := SizeOK.nat_iff.mp hc
    unfold fillActStep; dsimp only
    split_ifs <;> dsimp only
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hmk,
        SizeOK.rowSet (hout.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hc.widen (by omega), hmk, hout.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, ha, hc, hmk, hout⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨ha.widen (by omega), hc.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hmk.widen (by omega), hout.widen (by omega)⟩⟩

private instance : Growth fillActRem := by unfold fillActRem; infer_instance

private noncomputable def fillActLoopReg :
    VerifiedRegion (Countdown.output fillActRem fillActFlag fillActStep) :=
  VerifiedRegion.countdown fillActRem fillActFlag fillActStep fillActStepReg fillActProbe
    (fun s _ => by unfold fillActRem fillActStep; dsimp only; split_ifs <;> rfl) fillActBound

private theorem fillActLoop_eq_dcActArcs (n m : ℕ) (mask : List ℕ) :
    let mAct := (dcActArcs n m mask).length
    let fin := Countdown.output fillActRem fillActFlag fillActStep
      ((n + m, 0, 0), (mask, List.replicate mAct 0))
    fin.2.1 = mask ∧ fin.2.2 = dcActArcs n m mask := by
  intro mAct fin
  have hinv : ∀ (rem a : ℕ) (out : List ℕ),
      a + rem = n + m →
      out.length = mAct →
      let pref := (List.range a).filter fun x => decide (mask.getD x 0 = 1)
      (∀ i < pref.length, out.getD i 0 = pref.getD i 0) →
      let res := Countdown.run fillActFlag fillActStep rem ((rem, a, pref.length), (mask, out))
      res.2.1 = mask ∧ res.2.2 = dcActArcs n m mask := by
    intro rem
    induction rem with
    | zero =>
      intro a out hsum hlen pref hpref
      have ha : a = n + m := by omega
      subst ha
      have hpeq : pref = dcActArcs n m mask := rfl
      simp only [Countdown.run]
      refine ⟨trivial, ?_⟩
      apply List.ext_getElem
      · rw [hlen]
      · intro i hi1 hi2
        have h := hpref i (by rwa [hpeq])
        rw [List.getD_eq_getElem _ _ hi1,
          List.getD_eq_getElem _ _ (by rwa [hpeq])] at h
        simpa [hpeq] using h
    | succ rem ih =>
      intro a out hsum hlen pref hpref
      simp only [Countdown.run, fillActFlag, ↓reduceIte, fillActStep]
      have hpref_next :
          (List.range (a + 1)).filter (fun x => decide (mask.getD x 0 = 1)) =
            if mask.getD a 0 = 1 then pref ++ [a] else pref := by
        rw [List.range_succ, List.filter_append]
        by_cases h1 : mask.getD a 0 = 1
        · simp only [List.getD_eq_getElem?_getD] at h1 ⊢; simp [pref, h1]
        · simp only [List.getD_eq_getElem?_getD] at h1 ⊢; simp [pref, h1]
      by_cases h1 : mask.getD a 0 = 1
      · rw [if_pos h1]
        have hlen_next : ((List.range (a + 1)).filter fun x => decide (mask.getD x 0 = 1)).length =
            pref.length + 1 := by
          rw [hpref_next, if_pos h1, List.length_append, List.length_singleton]
        have hlt_mAct : pref.length < mAct := by
          have hsub : List.Sublist
              ((List.range (a + 1)).filter (fun x => decide (mask.getD x 0 = 1)))
              (dcActArcs n m mask) := by
            unfold dcActArcs
            have htake : List.range (a + 1) = (List.range (n + m)).take (a + 1) := by
              rw [List.take_range]; simp [show min (a + 1) (n + m) = a + 1 by omega]
            rw [htake]; exact List.Sublist.filter _ (List.take_sublist _ _)
          have := hsub.length_le; omega
        have hcall := ih (a + 1) (out.set pref.length a) (by omega) (by simp [hlen])
          (fun i hi => by
            rw [hlen_next] at hi
            simp only [hpref_next, if_pos h1]
            have hlen_set : (out.set pref.length a).length = mAct := by simp [hlen]
            rw [List.getD_eq_getElem _ _ (by omega),
              List.getD_eq_getElem _ _
                (by rw [List.length_append, List.length_singleton]; exact hi)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
            · rw [List.getElem_set_ne (by omega), List.getElem_append_left hilt]
              have hp := hpref i hilt
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hilt] at hp
              exact hp
            · rw [List.getElem_set_self, List.getElem_append_right le_rfl]
              simp)
        change (Countdown.run fillActFlag fillActStep rem
            ((rem, a + 1, pref.length + 1), mask, out.set pref.length a)).2.1 = mask ∧
          (Countdown.run fillActFlag fillActStep rem
            ((rem, a + 1, pref.length + 1), mask, out.set pref.length a)).2.2 = dcActArcs n m mask
        rw [← hlen_next]
        exact hcall
      · rw [if_neg h1]
        have hlen_next : ((List.range (a + 1)).filter fun x => decide (mask.getD x 0 = 1)).length =
            pref.length := by rw [hpref_next, if_neg h1]
        have hcall := ih (a + 1) out (by omega) hlen (fun i hi => by
          rw [hlen_next] at hi
          simp only [hpref_next, if_neg h1]
          exact hpref i hi)
        change (Countdown.run fillActFlag fillActStep rem
            ((rem, a + 1, pref.length), mask, out)).2.1 = mask ∧
          (Countdown.run fillActFlag fillActStep rem
            ((rem, a + 1, pref.length), mask, out)).2.2 = dcActArcs n m mask
        rw [← hlen_next]
        exact hcall
  unfold fin Countdown.output; dsimp only [fillActRem]
  exact hinv (n + m) 0 (List.replicate mAct 0) (by omega) (by simp) (fun i hi => by simp at hi)

private def cBarVStep (x : DualCertFlat) (acc v : ℕ) : ℕ :=
  acc + x.2.2.2.1.getD v 0

private def cBarVWork (z : DualCertFlat × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth cBarVWork := by unfold cBarVWork; infer_instance

private noncomputable def cBarVFoldReg :
    VerifiedRegion (fun z : DualCertFlat × ℕ =>
      (z.1, (List.range z.1.1.1).foldl (cBarVStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : DualCertFlat => x.1.1) cBarVStep,
    cBarVWork, foldPlan_cost (fun x : DualCertFlat => x.1.1) cBarVStep)

private def cBarEStep (c : DualCertFlat × List ℕ) (acc e : ℕ) : ℕ :=
  if c.2.getD (c.1.1.1 + e) 0 = 1 then acc + c.1.2.2.2.2.1.getD e 0 else acc

private def cBarEWork (z : (DualCertFlat × List ℕ) × ℕ) : ℕ := 4 * z.1.1.1.2.1 + 3
private instance : Growth cBarEWork := by unfold cBarEWork; infer_instance

private noncomputable def cBarEFoldReg :
    VerifiedRegion (fun z : (DualCertFlat × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1.1.2.1).foldl (cBarEStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : DualCertFlat × List ℕ => u.1.1.2.1) cBarEStep,
    cBarEWork, foldPlan_cost (fun u : DualCertFlat × List ℕ => u.1.1.2.1) cBarEStep)

private def ellMaxStep (x : DualCertFlat) (acc e : ℕ) : ℕ :=
  dcMax acc (x.2.2.2.2.2.getD e 0)

private def ellMaxWork (z : DualCertFlat × ℕ) : ℕ := 4 * z.1.1.2.1 + 3
private instance : Growth ellMaxWork := by unfold ellMaxWork; infer_instance

private noncomputable def ellMaxFoldReg :
    VerifiedRegion (fun z : DualCertFlat × ℕ =>
      (z.1, (List.range z.1.1.2.1).foldl (ellMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : DualCertFlat => x.1.2.1) ellMaxStep,
    ellMaxWork, foldPlan_cost (fun x : DualCertFlat => x.1.2.1) ellMaxStep)

private theorem ellMaxFold_eq (x : DualCertFlat) :
    (List.range x.1.2.1).foldl (ellMaxStep x) 0 = dcEllMax x.2.2.2.2.2 x.1.2.1 := by
  unfold dcEllMax
  exact congrArg (fun f => List.foldl f 0 (List.range x.1.2.1))
    (funext fun acc => funext fun e => dcMax_eq _ _)

private abbrev ActTabCtx := ((DualCertFlat × SccTopoOut) × List ℕ) × (ℕ × ℕ × List ℕ)

private def actTailWord (c : ActTabCtx) (k : ℕ) : ℕ :=
  let a := c.2.2.2.getD k 0
  let n := c.1.1.1.1.1
  if a < n then 2 * a else 2 * c.1.1.1.2.1.getD (a - n) 0 + 1

private def actHeadWord (c : ActTabCtx) (k : ℕ) : ℕ :=
  let a := c.2.2.2.getD k 0
  let n := c.1.1.1.1.1
  if a < n then 2 * a + 1 else 2 * c.1.1.1.2.2.1.getD (a - n) 0

private def actCapWord (c : ActTabCtx) (k : ℕ) : ℕ :=
  let a := c.2.2.2.getD k 0
  let n := c.1.1.1.1.1
  let cBarIn := c.2.2.1
  if a < n then
    let r := c.1.1.1.2.2.2.1.getD a 0; if r = 0 then 5 * cBarIn else r
  else
    let r := c.1.1.1.2.2.2.2.1.getD (a - n) 0; if r = 0 then 5 * cBarIn else r

private def actLenWord (c : ActTabCtx) (k : ℕ) : ℕ :=
  let a := c.2.2.2.getD k 0
  let n := c.1.1.1.1.1
  if a < n then 0 else c.1.1.1.2.2.2.2.2.getD (a - n) 0

private def actStartWord (c : ActTabCtx) (k : ℕ) : ℕ :=
  c.1.2.getD (c.2.2.2.getD k 0) 0

private def actTabWork (c : ActTabCtx) : ℕ := 3 * c.2.1 + 4
private instance : Growth actTabWork := by unfold actTabWork; infer_instance

private noncomputable def actTailReg :
    VerifiedRegion (fun c : ActTabCtx => (c, (List.range c.2.1).map (actTailWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ActTabCtx => c.2.1) actTailWord,
    actTabWork, fill_cost (fun c : ActTabCtx => c.2.1) actTailWord)

private noncomputable def actHeadReg :
    VerifiedRegion (fun c : ActTabCtx => (c, (List.range c.2.1).map (actHeadWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ActTabCtx => c.2.1) actHeadWord,
    actTabWork, fill_cost (fun c : ActTabCtx => c.2.1) actHeadWord)

private noncomputable def actCapReg :
    VerifiedRegion (fun c : ActTabCtx => (c, (List.range c.2.1).map (actCapWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ActTabCtx => c.2.1) actCapWord,
    actTabWork, fill_cost (fun c : ActTabCtx => c.2.1) actCapWord)

private noncomputable def actLenReg :
    VerifiedRegion (fun c : ActTabCtx => (c, (List.range c.2.1).map (actLenWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ActTabCtx => c.2.1) actLenWord,
    actTabWork, fill_cost (fun c : ActTabCtx => c.2.1) actLenWord)

private noncomputable def actStartReg :
    VerifiedRegion (fun c : ActTabCtx => (c, (List.range c.2.1).map (actStartWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ActTabCtx => c.2.1) actStartWord,
    actTabWork, fill_cost (fun c : ActTabCtx => c.2.1) actStartWord)

private abbrev BuildActIn := (DualCertFlat × SccTopoOut) × List ℕ

/-- Compiled retaining `O(n + m + 1)` region building `dcBuildActive` from `((x, topo), hcirc)`. -/
noncomputable def dcBuildActiveKeepRegion :
    VerifiedRegion (fun u : BuildActIn => (u, dcBuildActive u.1.1 u.1.2.2.2 u.2)) :=
  let s1 := verified_moving_action (fun u : BuildActIn =>
    ((((u.1.1.1.1, u.1.1.1.2.1), u.1.2.2.2), (0 : ℕ)), (u.1.1, (u.1.2.1, u.1.2.2.1), u.2)))
  let s2 := s1.thenDo (countActFoldReg.first (DualCertFlat × (ℕ × List ℕ) × List ℕ))
  let s3 := s2.thenDo (verified_moving_action
    (fun z : (((ℕ × ℕ) × List ℕ) × ℕ) × (DualCertFlat × (ℕ × List ℕ) × List ℕ) =>
      (z.1.2, (z.1.1, z.2))))
  let s4 := s3.thenDo
    (zerosRegion.first (((ℕ × ℕ) × List ℕ) × (DualCertFlat × (ℕ × List ℕ) × List ℕ)))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : List ℕ × (((ℕ × ℕ) × List ℕ) × (DualCertFlat × (ℕ × List ℕ) × List ℕ)) =>
      ((((z.2.1.1.1 + z.2.1.1.2, 0, 0), (z.2.1.2, z.1)) : FillActState),
       (z.1.length, z.2.2))))
  let s6 := s5.thenDo (fillActLoopReg.first (ℕ × (DualCertFlat × (ℕ × List ℕ) × List ℕ)))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : FillActState × (ℕ × (DualCertFlat × (ℕ × List ℕ) × List ℕ)) =>
      ((z.2.2.1, (0 : ℕ)), (z.2.1, z.1.2.1, z.1.2.2, z.2.2.2.1, z.2.2.2.2))))
  let s8 := s7.thenDo (cBarVFoldReg.first (ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : (DualCertFlat × ℕ) × (ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ) =>
      (((z.1.1, z.2.2.1), (0 : ℕ)), (z.1.2, z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))
  let s10 := s9.thenDo (cBarEFoldReg.first (ℕ × ℕ × List ℕ × (ℕ × List ℕ) × List ℕ))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : ((DualCertFlat × List ℕ) × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × List ℕ) × List ℕ) =>
      ((z.1.1.1, (0 : ℕ)), (z.2.1 + z.1.2, z.2.2.1, z.1.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))
  let s12 := s11.thenDo (ellMaxFoldReg.first (ℕ × ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ))
  let s13 := s12.thenDo (verified_moving_action
    (fun z : (DualCertFlat × ℕ) × (ℕ × ℕ × List ℕ × List ℕ × (ℕ × List ℕ) × List ℕ) =>
      let x := z.1.1; let lMax := z.1.2; let cBarIn := z.2.1; let mAct := z.2.2.1
      let mask := z.2.2.2.1; let arcs := z.2.2.2.2.1
      let numComp := z.2.2.2.2.2.1.1; let comp := z.2.2.2.2.2.1.2; let hcirc := z.2.2.2.2.2.2
      (((((x, (numComp, (comp, mask))), hcirc), (mAct, cBarIn, arcs)) : ActTabCtx), lMax)))
  let s14 := s13.thenDo (actTailReg.first ℕ)
  let s15 := s14.thenDo (verified_moving_action
    (fun z : (ActTabCtx × List ℕ) × ℕ => (z.1.1, (z.1.2, z.2))))
  let s16 := s15.thenDo (actHeadReg.first (List ℕ × ℕ))
  let s17 := s16.thenDo (verified_moving_action
    (fun z : (ActTabCtx × List ℕ) × (List ℕ × ℕ) => (z.1.1, (z.2.1, z.1.2, z.2.2))))
  let s18 := s17.thenDo (actCapReg.first (List ℕ × List ℕ × ℕ))
  let s19 := s18.thenDo (verified_moving_action
    (fun z : (ActTabCtx × List ℕ) × (List ℕ × List ℕ × ℕ) =>
      (z.1.1, (z.2.1, z.2.2.1, z.1.2, z.2.2.2))))
  let s20 := s19.thenDo (actLenReg.first (List ℕ × List ℕ × List ℕ × ℕ))
  let s21 := s20.thenDo (verified_moving_action
    (fun z : (ActTabCtx × List ℕ) × (List ℕ × List ℕ × List ℕ × ℕ) =>
      (z.1.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, z.2.2.2.2))))
  let s22 := s21.thenDo (actStartReg.first (List ℕ × List ℕ × List ℕ × List ℕ × ℕ))
  let s23 := s22.thenDo (verified_moving_action
    (fun z : (ActTabCtx × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
      let u := z.1.1.1
      let x := u.1.1
      let mAct := z.1.1.2.1
      let cBarIn := z.1.1.2.2.1
      let lMax := z.2.2.2.2.2
      let mult := dcMultIR x.1.1 x.1.2.1 cBarIn lMax x.1.2.2.2.2.1 x.1.2.2.2.2.2
      let Uc := dcU x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2 mult
      (u, (((mAct, cBarIn, lMax, mult, Uc),
        (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1.2)) : DcActive))))
  s23.congr (fun u => by
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17,
      s18, s19, s20, s21, s22, s23]
    have hcnt := countAct_eq_length u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2
    have hloop := fillActLoop_eq_dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2
    have hlm := ellMaxFold_eq u.1.1
    rw [hcnt, List.length_replicate, hloop.1, hloop.2, hlm, dcMultIR_eq]
    rfl)

theorem dcBuildActiveKeepRegion_cost (u : BuildActIn) :
    dcBuildActiveKeepRegion.plan.cost u ≤ 35 * u.1.1.1.1 + 40 * u.1.1.1.2.1 + 80 := by
  have hcnt := countAct_eq_length u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2
  have hmAct : (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length ≤ u.1.1.1.1 + u.1.1.1.2.1 :=
    dcActArcs_length_le _ _ _
  have hloop_cost : fillActLoopReg.plan.cost
      ((u.1.1.1.1 + u.1.1.1.2.1, 0, 0),
       (u.1.2.2.2, List.replicate (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length 0)) ≤
      3 * (u.1.1.1.1 + u.1.1.1.2.1) + 1 :=
    countdown_charge_le_const_one fillActFlag fillActStep (u.1.1.1.1 + u.1.1.1.2.1) _
  dsimp only [dcBuildActiveKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  rw [hcnt, List.length_replicate]
  change (((((((((((((((((((((1 + (4 * (u.1.1.1.1 + u.1.1.1.2.1) + 3)) + 1) +
    (6 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 5)) + 1) +
    fillActLoopReg.plan.cost ((u.1.1.1.1 + u.1.1.1.2.1, 0, 0),
      (u.1.2.2.2, List.replicate (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length 0))) + 1) +
    (4 * u.1.1.1.1 + 3)) + 1) + (4 * u.1.1.1.2.1 + 3)) + 1) + (4 * u.1.1.1.2.1 + 3)) + 1) +
    (3 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 4)) + 1) +
    (3 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 4)) + 1) +
    (3 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 4)) + 1) +
    (3 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 4)) + 1) +
    (3 * (dcActArcs u.1.1.1.1 u.1.1.1.2.1 u.1.2.2.2).length + 4)) + 1 ≤ _
  omega

/-! ## 5. Flat `CircInput` Stream Emitter (`dcEmitCircStreamKeepRegion`) -/

private def dcEmitWork (z : DualCertMeta × DcActive) : ℕ :=
  3 * dcCircStreamLen z.1.1 z.2.1.1 + 4

private instance : Growth dcEmitWork := by
  unfold dcEmitWork dcCircStreamLen; infer_instance

/-- Retaining `O(n + m + 1)` region emitting `dcEmitCircStream`. -/
noncomputable def dcEmitCircStreamKeepRegion :
    VerifiedRegion (fun z : DualCertMeta × DcActive => (z, dcEmitCircStream z)) :=
  verified_bounded(Algorithm.fillRows (fun z : DualCertMeta × DcActive =>
      dcCircStreamLen z.1.1 z.2.1.1) dcEmitCircWord,
    dcEmitWork,
    fill_cost (fun z : DualCertMeta × DcActive => dcCircStreamLen z.1.1 z.2.1.1) dcEmitCircWord)

theorem dcEmitCircStreamKeepRegion_cost (z : DualCertMeta × DcActive) :
    dcEmitCircStreamKeepRegion.plan.cost z = 3 * dcCircStreamLen z.1.1 z.2.1.1 + 4 := rfl

/-! ## 6. Normalized Bit-Tape Slicer (`dcSliceTape`, `dcSliceTapeRegion`) -/

/-- Per-call tape cap `C_tape · 600 · (n + m + 1) · (⌈log₂(20 U_c + 20)⌉ + 2)^d_tape`. -/
def dcTapeCap (C_tape d_tape n m Uc : ℕ) : ℕ :=
  C_tape * (600 * (n + m + 1)) * (Nat.clog 2 (20 * Uc + 20) + 2) ^ d_tape

/-- Slice and normalize `xs` to `min xs.length (dcTapeCap ...)` bits in `{0, 1}`. -/
def dcSliceTape (C_tape d_tape : ℕ) (z : (ℕ × ℕ × ℕ) × List ℕ) : List ℕ :=
  let n := z.1.1; let m := z.1.2.1; let Uc := z.1.2.2; let xs := z.2
  let cap := dcTapeCap C_tape d_tape n m Uc
  (List.range (min xs.length cap)).map fun i => if xs.getD i 0 = 0 then 0 else 1

private def sliceBitWord (z : ℕ × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD i 0 = 0 then 0 else 1

private def sliceBitWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth sliceBitWork := by unfold sliceBitWork; infer_instance

private noncomputable def sliceBitTabReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (sliceBitWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) sliceBitWord,
    sliceBitWork, fill_cost (fun z : ℕ × List ℕ => z.1) sliceBitWord)

/-- Compiled `O(min xs.length tapeCap + log Uc + d_tape + 1)` region for `dcSliceTape`. -/
noncomputable def dcSliceTapeRegion (C_tape d_tape : ℕ) :
    VerifiedRegion (dcSliceTape C_tape d_tape) :=
  ((verified_action(fun z : (ℕ × ℕ × ℕ) × List ℕ => (20 * z.1.2.2 + 20, z)))
    |>.thenDo (ceilLogRegion.first ((ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_action(fun z : ℕ × ((ℕ × ℕ × ℕ) × List ℕ) => (z.1 + 2, z.2)))
    |>.thenDo ((powNatRegion d_tape).first ((ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_action(fun z : ℕ × ((ℕ × ℕ × ℕ) × List ℕ) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_tape).first
      (ℕ × ((ℕ × ℕ × ℕ) × List ℕ)))
    |>.thenDo (verified_action(fun z : ℕ × (ℕ × ((ℕ × ℕ × ℕ) × List ℕ)) =>
      let cap := z.1 * (600 * (z.2.2.1.1 + z.2.2.1.2.1 + 1)) * z.2.1
      (dcMin z.2.2.2.length cap, z.2.2.2)))
    |>.thenDo sliceBitTabReg
    |>.thenDo (verified_moving_action (fun z : (ℕ × List ℕ) × List ℕ => z.2)))
    |>.congr (fun z => by
      dsimp only [dcSliceTape, dcTapeCap]
      rw [dcMin_eq]
      rfl)

theorem dcSliceTapeRegion_cost (C_tape d_tape : ℕ) (z : (ℕ × ℕ × ℕ) × List ℕ) :
    (dcSliceTapeRegion C_tape d_tape).plan.cost z ≤
      3 * min z.2.length (dcTapeCap C_tape d_tape z.1.1 z.1.2.1 z.1.2.2) +
        2 * (20 * z.1.2.2 + 20).log2 + 2 * d_tape + 20 := by
  have hp := powNatRegion_cost_le d_tape (Nat.clog 2 (20 * z.1.2.2 + 20) + 2)
  have hcl : ceilLogRegion.plan.cost (20 * z.1.2.2 + 20) = 2 * (20 * z.1.2.2 + 20).log2 + 6 := rfl
  dsimp only [dcSliceTapeRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.MaxFlow.Public.Write.scalar_cost]
  change (((((((1 + ceilLogRegion.plan.cost (20 * z.1.2.2 + 20)) + 1) +
    (powNatRegion d_tape).plan.cost (Nat.clog 2 (20 * z.1.2.2 + 20) + 2)) + 1) + 1) + 1) +
    (3 * dcMin z.2.length (dcTapeCap C_tape d_tape z.1.1 z.1.2.1 z.1.2.2) + 4)) + 1 ≤ _
  rw [hcl, dcMin_eq]; omega

theorem dcSliceTape_length_le_cap (C_tape d_tape : ℕ) (z : (ℕ × ℕ × ℕ) × List ℕ) :
    (dcSliceTape C_tape d_tape z).length ≤ dcTapeCap C_tape d_tape z.1.1 z.1.2.1 z.1.2.2 := by
  simp [dcSliceTape]

theorem dcSliceTape_metric_le (C_tape d_tape : ℕ) (z : (ℕ × ℕ × ℕ) × List ℕ) :
    inputMetric (dcSliceTape C_tape d_tape z) ≤
      dcTapeCap C_tape d_tape z.1.1 z.1.2.1 z.1.2.2 + 2 := by
  have h1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
    (dcSliceTape C_tape d_tape z) 1 (fun a ha => by
      simp only [dcSliceTape, List.mem_map, List.mem_range] at ha
      obtain ⟨_, _, rfl⟩ := ha; split_ifs <;> omega)
  have hlen := dcSliceTape_length_le_cap C_tape d_tape z
  omega

theorem dcSliceTape_of_bools (C_tape d_tape n m Uc : ℕ) (bs : List Bool)
    (hN : dcTapeCap C_tape d_tape n m Uc ≤ bs.length) :
    dcSliceTape C_tape d_tape ((n, m, Uc), bs.map fun b => if b then 1 else 0) =
      (bs.take (dcTapeCap C_tape d_tape n m Uc)).map fun b => if b then 1 else 0 := by
  unfold dcSliceTape; dsimp only
  have hmin : min (bs.map fun b => if b then 1 else 0).length (dcTapeCap C_tape d_tape n m Uc) =
      dcTapeCap C_tape d_tape n m Uc := by simp [Nat.min_eq_right hN]
  rw [hmin]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hN]
  · intro i hi1 hi2
    have hilt : i < dcTapeCap C_tape d_tape n m Uc := by simpa using hi1
    have hlt_bs : i < bs.length := lt_of_lt_of_le hilt hN
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp [hlt_bs]), List.getElem_map]
    cases bs[i] <;> simp

theorem dcTapeCap_ge_need (C_tape d_tape : ℕ) (I : DualCertData) (hI : I.Valid)
    {topo : SccTopoOut} (ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo)
    {hcirc : List ℕ} (hh : SccInteriorCircSpec (gateDigraph I.d.toDigraph) topo hcirc)
    (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) :
    let act := dcBuildActive I.toFlat topo.2.2 hcirc
    let cIn := dcCircInput I hI ht hh hpos
    C_tape * PublicInput.size cIn * (logScale cIn) ^ d_tape ≤
      dcTapeCap C_tape d_tape I.d.n I.d.m act.1.2.2.2.2 := by
  intro act cIn
  have hsz := dcCircInput_size_le I hI ht hh hpos
  have hR_le : PublicInput.R cIn ≤ 20 * act.1.2.2.2.2 + 20 := by
    change 2 * max (2 + cIn.1.n + cIn.1.m + cIn.1.K + cIn.1.U + cIn.1.size) cIn.1.degree ≤ _
    have hmAct : cIn.1.m ≤ I.d.n + I.d.m := dcActArcs_length_le I.d.n I.d.m topo.2.2
    have hsz5 : cIn.1.size ≤ 5 := by
      unfold CircData.size; refine Finset.sup_le fun B _ => ?_
      have hB0 : B.val = 0 := by have h := B.isLt; change B.val < 1 at h; omega
      have hB : B = ⟨0, by change 0 < 1; omega⟩ := Fin.ext hB0
      rw [hB]; exact le_rfl
    have hdeg2 : cIn.1.degree ≤ 2 := by
      unfold CircData.degree
      have : (Finset.univ.sup fun B : Fin cIn.1.K => (cIn.1.cost B).circuit.formalDegree) ≤ 2 := by
        refine Finset.sup_le fun B _ => ?_
        have hB0 : B.val = 0 := by have h := B.isLt; change B.val < 1 at h; omega
        have hB : B = ⟨0, by change 0 < 1; omega⟩ := Fin.ext hB0
        rw [hB]
        change (recipCircuit _ _).formalDegree ≤ 2; rw [recipCircuit_formalDegree]
      omega
    have hnm_le : 2 * (I.d.n + I.d.m) ≤ act.1.2.2.2.2 := by
      have h1 : 2 * (I.d.n + I.d.m) + 2 ≤ act.1.2.2.2.1 := le_max_left _ _
      have h2 : 1 ≤ 8 * I.d.U * I.D_ell * I.deltaDen := by
        have := Nat.mul_pos hI.d_valid.U_pos hI.D_ell_pos; nlinarith [hI.deltaDen_pos]
      change 2 * (I.d.n + I.d.m) ≤ 8 * I.d.U * I.D_ell * I.deltaDen * act.1.2.2.2.1
      calc 2 * (I.d.n + I.d.m) ≤ 1 * act.1.2.2.2.1 := by omega
        _ ≤ (8 * I.d.U * I.D_ell * I.deltaDen) * act.1.2.2.2.1 := Nat.mul_le_mul_right _ h2
    have hcU : cIn.1.U = act.1.2.2.2.2 := rfl
    have hcn : cIn.1.n = 2 * I.d.n := rfl
    have hcK : cIn.1.K = 1 := rfl
    omega
  have hlog : logScale cIn ≤ Nat.clog 2 (20 * act.1.2.2.2.2 + 20) + 2 := by
    unfold logScale
    have := Nat.clog_mono_right 2 hR_le
    omega
  unfold dcTapeCap
  exact Nat.mul_le_mul (Nat.mul_le_mul_left C_tape hsz) (Nat.pow_le_pow_left hlog d_tape)

theorem dcTapeCap_le_poly (C_tape d_tape : ℕ) (I : DualCertData) (hI : I.Valid)
    (topo : SccTopoOut) (hcirc : List ℕ) :
    let act := dcBuildActive I.toFlat topo.2.2 hcirc
    dcTapeCap C_tape d_tape I.d.n I.d.m act.1.2.2.2.2 ≤
      C_tape * 600 * (I.d.n + I.d.m + 1) * (15 * (Nat.clog 2 I.R + 1)) ^ d_tape := by
  intro act
  have hUc_le : act.1.2.2.2.2 ≤ 240 * I.R ^ 8 := dcU_le_poly I hI topo
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have h1 : 20 * act.1.2.2.2.2 + 20 ≤ 5000 * I.R ^ 8 := by
    have : 1 ≤ I.R ^ 8 := Nat.one_le_pow 8 I.R (by omega)
    omega
  have h5000 : 5000 ≤ I.R ^ 7 := by
    have : (4 : ℕ) ^ 7 ≤ I.R ^ 7 := Nat.pow_le_pow_left hR4 7
    omega
  have hpow : 20 * act.1.2.2.2.2 + 20 ≤ I.R ^ 15 := by
    calc 20 * act.1.2.2.2.2 + 20 ≤ 5000 * I.R ^ 8 := h1
      _ ≤ I.R ^ 7 * I.R ^ 8 := Nat.mul_le_mul_right _ h5000
      _ = I.R ^ 15 := by ring
  have hclog : Nat.clog 2 (20 * act.1.2.2.2.2 + 20) ≤ 15 * Nat.clog 2 I.R := by
    have hR2 : I.R ≤ 2 ^ Nat.clog 2 I.R := Nat.le_pow_clog (by decide) I.R
    have hle2 : 20 * act.1.2.2.2.2 + 20 ≤ 2 ^ (15 * Nat.clog 2 I.R) := by
      calc 20 * act.1.2.2.2.2 + 20 ≤ I.R ^ 15 := hpow
        _ ≤ (2 ^ Nat.clog 2 I.R) ^ 15 := Nat.pow_le_pow_left hR2 15
        _ = 2 ^ (15 * Nat.clog 2 I.R) := by rw [← pow_mul, Nat.mul_comm]
    exact Nat.clog_le_of_le_pow hle2
  unfold dcTapeCap
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d_tape)

/-! ## 7. Compiled Postprocessing (`dcPostprocessRegion`) -/

private abbrev PostIn := (DualCertFlat × SccTopoOut) × (DcActive × Output)

private def dpPosWord (u : PostIn) (k : ℕ) : ℕ :=
  let aTail := u.2.1.2.1; let aHead := u.2.1.2.2.1; let prices := u.2.2.2.2.2
  (prices.getD (aTail.getD k 0) (0, 0)).1 + (prices.getD (aHead.getD k 0) (0, 0)).2

private def dpNegWord (u : PostIn) (k : ℕ) : ℕ :=
  let aTail := u.2.1.2.1; let aHead := u.2.1.2.2.1; let prices := u.2.2.2.2.2
  (prices.getD (aTail.getD k 0) (0, 0)).2 + (prices.getD (aHead.getD k 0) (0, 0)).1

private def dpFillWork (u : PostIn) : ℕ := 3 * u.2.1.1.1 + 4
private instance : Growth dpFillWork := by unfold dpFillWork; infer_instance

private noncomputable def dpPosReg :
    VerifiedRegion (fun u : PostIn => (u, (List.range u.2.1.1.1).map (dpPosWord u))) :=
  verified_bounded(Algorithm.fillRows (fun u : PostIn => u.2.1.1.1) dpPosWord,
    dpFillWork, fill_cost (fun u : PostIn => u.2.1.1.1) dpPosWord)

private noncomputable def dpNegReg :
    VerifiedRegion (fun u : PostIn => (u, (List.range u.2.1.1.1).map (dpNegWord u))) :=
  verified_bounded(Algorithm.fillRows (fun u : PostIn => u.2.1.1.1) dpNegWord,
    dpFillWork, fill_cost (fun u : PostIn => u.2.1.1.1) dpNegWord)

private abbrev DMaxCtx := ℕ × List ℕ × List ℕ

private def dMaxStep (c : DMaxCtx) (acc k : ℕ) : ℕ :=
  dcMax acc (c.2.1.getD k 0 - c.2.2.getD k 0)

private def dMaxWork (z : DMaxCtx × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth dMaxWork := by unfold dMaxWork; infer_instance

private noncomputable def dMaxFoldReg :
    VerifiedRegion (fun z : DMaxCtx × ℕ => (z.1, (List.range z.1.1).foldl (dMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : DMaxCtx => c.1) dMaxStep,
    dMaxWork, foldPlan_cost (fun c : DMaxCtx => c.1) dMaxStep)

private theorem dMaxFold_eq (mAct : ℕ) (dpPos dpNeg : List ℕ) :
    (List.range mAct).foldl (dMaxStep (mAct, dpPos, dpNeg)) 0 =
      (List.range mAct).foldl (fun acc k => max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0 :=
  congrArg (fun f => List.foldl f 0 (List.range mAct))
    (funext fun _ => funext fun _ => dcMax_eq _ _)

private abbrev Phi0Ctx := (ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))

private def phi0PosWord (c : Phi0Ctx) (v : ℕ) : ℕ :=
  if c.2.1.getD v 0 = 1 then c.1.2 * (c.2.2.getD (2 * v + 1) (0, 0)).1 else 0

private def phi0NegWord (c : Phi0Ctx) (v : ℕ) : ℕ :=
  if c.2.1.getD v 0 = 1 then c.1.2 * (c.2.2.getD (2 * v + 1) (0, 0)).2 else 0

private def phi0Work (c : Phi0Ctx) : ℕ := 3 * c.1.1 + 4
private instance : Growth phi0Work := by unfold phi0Work; infer_instance

private noncomputable def phi0PosReg :
    VerifiedRegion (fun c : Phi0Ctx => (c, (List.range c.1.1).map (phi0PosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Phi0Ctx => c.1.1) phi0PosWord,
    phi0Work, fill_cost (fun c : Phi0Ctx => c.1.1) phi0PosWord)

private noncomputable def phi0NegReg :
    VerifiedRegion (fun c : Phi0Ctx => (c, (List.range c.1.1).map (phi0NegWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : Phi0Ctx => c.1.1) phi0NegWord,
    phi0Work, fill_cost (fun c : Phi0Ctx => c.1.1) phi0NegWord)

private abbrev KTopCtx := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def kTopStep (c : KTopCtx) (acc e : ℕ) : ℕ :=
  let tauDen := c.1.2
  let tail := c.2.1; let head := c.2.2.1; let ellNum := c.2.2.2.1
  let phi0Pos := c.2.2.2.2.1; let phi0Neg := c.2.2.2.2.2
  let u := tail.getD e 0; let v := head.getD e 0
  let lhs := ellNum.getD e 0 * tauDen + phi0Pos.getD v 0 + phi0Neg.getD u 0
  let rhs := phi0Neg.getD v 0 + phi0Pos.getD u 0
  acc + (lhs - rhs)

private def kTopWork (z : KTopCtx × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth kTopWork := by unfold kTopWork; infer_instance

private noncomputable def kTopFoldReg :
    VerifiedRegion (fun z : KTopCtx × ℕ => (z.1, (List.range z.1.1.1).foldl (kTopStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : KTopCtx => c.1.1) kTopStep,
    kTopWork, foldPlan_cost (fun c : KTopCtx => c.1.1) kTopStep)

private abbrev ShiftCtx := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def shiftPosWord (c : ShiftCtx) (v : ℕ) : ℕ :=
  c.2.1.getD v 0 + c.1.2.2 * (c.1.2.1 - c.2.2.getD (2 * v) 0)

private def shiftWork (c : ShiftCtx) : ℕ := 3 * c.1.1 + 4
private instance : Growth shiftWork := by unfold shiftWork; infer_instance

private noncomputable def shiftPosReg :
    VerifiedRegion (fun c : ShiftCtx => (c, (List.range c.1.1).map (shiftPosWord c))) :=
  verified_bounded(Algorithm.fillRows (fun c : ShiftCtx => c.1.1) shiftPosWord,
    shiftWork, fill_cost (fun c : ShiftCtx => c.1.1) shiftPosWord)

/-- Compiled `O((n + m + 1) · log(L_bp · D_bp^2 + 2))` region for `dcPostprocess`. -/
noncomputable def dcPostprocessRegion :
    VerifiedRegion (fun u : PostIn => dcPostprocess u.1.1 u.1.2 u.2.1 u.2.2) :=
  let s1 := dpPosReg
  let s2 := s1.thenDo (dpNegReg.first (List ℕ))
  let s3 := s2.thenDo (verified_moving_action
    (fun z : (PostIn × List ℕ) × List ℕ =>
      let u := z.1.1; let dpNeg := z.1.2; let dpPos := z.2
      ((((u.2.1.1.1, dpPos, dpNeg) : DMaxCtx), (0 : ℕ)),
       (u.1, (u.2.1.1.2.2.1, u.2.1.2.2.2.1, u.2.1.2.2.2.2.1), (u.2.2.1, u.2.2.2.2.2)))))
  let s4 := s3.thenDo (dMaxFoldReg.first
    ((DualCertFlat × SccTopoOut) × (ℕ × List ℕ × List ℕ) × (ℕ × List (ℕ × ℕ))))
  let s5 := s4.thenDo (verified_moving_action
    (fun z : (DMaxCtx × ℕ) ×
        ((DualCertFlat × SccTopoOut) × (ℕ × List ℕ × List ℕ) × (ℕ × List (ℕ × ℕ))) =>
      let mAct := z.1.1.1; let dpPos := z.1.1.2.1; let dpNeg := z.1.1.2.2; let dMax := z.1.2
      let lMax := z.2.2.1.1; let aCap := z.2.2.1.2.1; let aLen := z.2.2.1.2.2
      ((((mAct, dcMax 1 lMax, dcMax 1 dMax), (aCap, aLen, dpPos, dpNeg)) : BreakpointInput),
       (z.2.1, z.2.2.2))))
  let s6 := s5.thenDo (breakpointMinRegion.first
    ((DualCertFlat × SccTopoOut) × (ℕ × List (ℕ × ℕ))))
  let s7 := s6.thenDo (verified_moving_action
    (fun z : (ℕ × ℕ) × ((DualCertFlat × SccTopoOut) × (ℕ × List (ℕ × ℕ))) =>
      let tauNum := z.1.1; let tauDen := z.1.2
      let x := z.2.1.1; let topo := z.2.1.2; let flag := z.2.2.1; let prices := z.2.2.2
      ((((x.1.1, tauNum), (topo.2.2, prices)) : Phi0Ctx),
       (flag, tauDen, x.1.2.1, x.1.2.2.2.1, topo.1, x.2.1, x.2.2.1, x.2.2.2.2.2, topo.2.1))))
  let s8 := s7.thenDo (phi0PosReg.first
    (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
  let s9 := s8.thenDo (verified_moving_action
    (fun z : (Phi0Ctx × List ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
      (z.1.1, (z.1.2, z.2))))
  let s10 := s9.thenDo (phi0NegReg.first
    (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)))
  let s11 := s10.thenDo (verified_moving_action
    (fun z : (Phi0Ctx × List ℕ) ×
        (List ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
      let n := z.1.1.1.1; let phi0Neg := z.1.2; let phi0Pos := z.2.1
      let flag := z.2.2.1; let tauDen := z.2.2.2.1; let m := z.2.2.2.2.1
      let D_ell := z.2.2.2.2.2.1; let numComps := z.2.2.2.2.2.2.1
      let tail := z.2.2.2.2.2.2.2.1; let head := z.2.2.2.2.2.2.2.2.1
      let ellNum := z.2.2.2.2.2.2.2.2.2.1; let comp := z.2.2.2.2.2.2.2.2.2.2
      ((((m, tauDen), (tail, head, ellNum, phi0Pos, phi0Neg)) : KTopCtx), (0 : ℕ),
       (n, flag, D_ell, numComps, comp))))
  let s12 := s11.thenDo (verified_moving_action
    (fun z : KTopCtx × ℕ × (ℕ × ℕ × ℕ × ℕ × List ℕ) => ((z.1, z.2.1), z.2.2)))
  let s13 := s12.thenDo (kTopFoldReg.first (ℕ × ℕ × ℕ × ℕ × List ℕ))
  let s14 := s13.thenDo (verified_moving_action
    (fun z : (KTopCtx × ℕ) × (ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let tauDen := z.1.1.1.2; let phi0Pos := z.1.1.2.2.2.2.1; let phi0Neg := z.1.1.2.2.2.2.2
      let kTop := z.1.2; let n := z.2.1; let flag := z.2.2.1
      let D_ell := z.2.2.2.1; let numComps := z.2.2.2.2.1; let comp := z.2.2.2.2.2
      ((((n, numComps, kTop), (phi0Pos, comp)) : ShiftCtx), (flag, tauDen * D_ell, phi0Neg))))
  let s15 := s14.thenDo (shiftPosReg.first (ℕ × ℕ × List ℕ))
  let s16 := s15.thenDo (verified_moving_action
    (fun z : (ShiftCtx × List ℕ) × (ℕ × ℕ × List ℕ) =>
      (((z.2.1, z.2.2.1), (z.1.2, z.2.2.2)) : DualCertOut)))
  s16.congr (fun u => by
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16]
    unfold dcPostprocess
    dsimp only [dpPosWord, dpNegWord, phi0PosWord, phi0NegWord, kTopStep, shiftPosWord]
    simp only [dMaxFold_eq, dcMax_eq]
    rfl)

theorem dcPostprocessRegion_cost (u : PostIn) :
    let n := u.1.1.1.1
    let m := u.1.1.1.2.1
    let mAct := u.2.1.1.1
    let lMax := u.2.1.1.2.2.1
    let dpPos := (List.range mAct).map (dpPosWord u)
    let dpNeg := (List.range mAct).map (dpNegWord u)
    let dMax := (List.range mAct).foldl (fun acc k => max acc (dpPos.getD k 0 - dpNeg.getD k 0)) 0
    dcPostprocessRegion.plan.cost u ≤
      (Nat.log2 (max 1 lMax * (max 1 dMax * max 1 dMax)) + 1) * (11 * mAct + 20) +
        25 * mAct + 12 * n + 5 * m + 70 := by
  intro n m mAct lMax dpPos dpNeg dMax
  have hbp := breakpointMinRegion_cost
    ((mAct, max 1 lMax, max 1 dMax), (u.2.1.2.2.2.1, u.2.1.2.2.2.2.1, dpPos, dpNeg))
  dsimp only at hbp
  dsimp only [dcPostprocessRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  simp only [dMaxFold_eq, dcMax_eq]
  change (((((((((((((((3 * mAct + 4) + (3 * mAct + 4)) + 1) + (4 * mAct + 3)) + 1) +
    breakpointMinRegion.plan.cost
      ((mAct, max 1 lMax, max 1 dMax), (u.2.1.2.2.2.1, u.2.1.2.2.2.2.1, dpPos, dpNeg))) + 1) +
    (3 * n + 4)) + 1) + (3 * n + 4)) + 1) + 1) + (4 * m + 3)) + 1) + (3 * n + 4)) + 1 ≤ _
  omega

/-! ## 8. Main Compiled Solver (`dualCertSolverRegion`) -/

/-- Pure functional dual-certificate extractor parameterized by the circuit solver `circRun`
and tape constants `(C_tape, d_tape)`. -/
def dcRunFn (circRun : List ℕ × List ℕ → Output) (C_tape d_tape : ℕ)
    (p : DualCertFlat × List ℕ) : DualCertOut :=
  let x := p.1; let xs := p.2
  let g := buildGateFlat x
  let topo := sccTopo g
  if dcHasPosIntra x topo.2.2 = 1 then
    let hcirc := sccInteriorCircFromTopo (g, topo)
    let act := dcBuildActive x topo.2.2 hcirc
    let raw := dcEmitCircStream (x.1, act)
    let xs01 := dcSliceTape C_tape d_tape ((x.1.1, x.1.2.1, act.1.2.2.2.2), xs)
    let y := circRun (raw, xs01)
    if y.1 = 1 then dcPostprocess x topo act y
    else ((0, 1), ([], []))
  else
    dcDegenerate x topo.1 topo.2.1

private abbrev Branch1In := ((DualCertFlat × SccTopoOut) × ℕ) × List ℕ
private def branch1Test (z : Branch1In) : Prop := z.1.2 = 1
private instance : DecidablePred branch1Test :=
  fun z => inferInstanceAs (Decidable (z.1.2 = 1))
private noncomputable def branch1Probe : CheckedProbe branch1Test :=
  compile_checked_probe(branch1Test)

private abbrev Branch2In := Output × ((DualCertFlat × SccTopoOut) × DcActive)
private def branch2Test (z : Branch2In) : Prop := z.1.1 = 1
private instance : DecidablePred branch2Test :=
  fun z => inferInstanceAs (Decidable (z.1.1 = 1))
private noncomputable def branch2Probe : CheckedProbe branch2Test :=
  compile_checked_probe(branch2Test)

private noncomputable def dcFailOutReg :
    VerifiedRegion (fun _ : Branch2In => (((0, 1), ([], [])) : DualCertOut)) :=
  ((verified_moving_action (fun _ : Branch2In => (0 : ℕ)))
    |>.thenDo zerosRegion
    |>.thenDo (verified_moving_action (fun z : List ℕ => ((0 : ℕ), z)))
    |>.thenDo (zerosRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × List ℕ => (((0, 1), (z.2, z.1)) : DualCertOut))))
    |>.congr (fun _ => rfl)

private theorem dcFailOutReg_cost (z : Branch2In) : dcFailOutReg.plan.cost z ≤ 15 := by
  dsimp only [dcFailOutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  omega

/-- Compiled `VerifiedRegion` implementing `dcRunFn` given any compiled `circReg`. -/
noncomputable def dcSolverRegionImpl {circRun : List ℕ × List ℕ → Output}
    (circReg : VerifiedRegion circRun) (C_tape d_tape : ℕ) :
    VerifiedRegion (dcRunFn circRun C_tape d_tape) :=
  let rBranch2 : VerifiedRegion (fun z : Branch2In =>
      if z.1.1 = 1 then dcPostprocess z.2.1.1 z.2.1.2 z.2.2 z.1 else ((0, 1), ([], []))) :=
    let rOk := ((verified_moving_action (fun z : Branch2In => ((z.2.1, (z.2.2, z.1)) : PostIn)))
      |>.thenDo dcPostprocessRegion).congr (fun _ => rfl)
    VerifiedRegion.branch branch2Test branch2Probe rOk dcFailOutReg
  let rPos : VerifiedRegion (fun z : Branch1In =>
      let x := z.1.1.1; let topo := z.1.1.2; let xs := z.2
      let hcirc := sccInteriorCircFromTopo (buildGateFlat x, topo)
      let act := dcBuildActive x topo.2.2 hcirc
      let raw := dcEmitCircStream (x.1, act)
      let xs01 := dcSliceTape C_tape d_tape ((x.1.1, x.1.2.1, act.1.2.2.2.2), xs)
      let y := circRun (raw, xs01)
      if y.1 = 1 then dcPostprocess x topo act y else ((0, 1), ([], []))) :=
    ((verified_moving_action (fun z : Branch1In => (z.1.1.1, (z.1.1.2, z.2))))
      |>.thenDo (buildGateFlatKeepRegion.first (SccTopoOut × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : (DualCertFlat × FlatGraph) × (SccTopoOut × List ℕ) =>
          (z.2.1.2.1, (z.2.1.1, z.2.1.2.2, z.1.1, z.1.2, z.2.2))))
      |>.thenDo (copyNatListRegion.first (ℕ × List ℕ × DualCertFlat × FlatGraph × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : (List ℕ × List ℕ) × (ℕ × List ℕ × DualCertFlat × FlatGraph × List ℕ) =>
          (z.2.2.1, (z.2.1, z.1.1, z.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))
      |>.thenDo (copyNatListRegion.first (ℕ × List ℕ × List ℕ × DualCertFlat × FlatGraph × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : (List ℕ × List ℕ) × (ℕ × List ℕ × List ℕ × DualCertFlat × FlatGraph × List ℕ) =>
          let nc := z.2.1; let c1 := z.2.2.1; let c2 := z.2.2.2.1
          let m1 := z.1.1; let m2 := z.1.2
          let x := z.2.2.2.2.1; let g := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
          ((g, ((nc, (c1, m1)) : SccTopoOut)), ((x, ((nc, (c2, m2)) : SccTopoOut)), xs))))
      |>.thenDo (sccInteriorCircFromTopoRegion.first ((DualCertFlat × SccTopoOut) × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : List ℕ × ((DualCertFlat × SccTopoOut) × List ℕ) =>
          (((z.2.1, z.1) : BuildActIn), z.2.2)))
      |>.thenDo (dcBuildActiveKeepRegion.first (List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : (BuildActIn × DcActive) × List ℕ =>
          ((z.1.1.1.1.1, z.1.2), (z.1.1.1, z.2))))
      |>.thenDo (dcEmitCircStreamKeepRegion.first ((DualCertFlat × SccTopoOut) × List ℕ))
      |>.thenDo (verified_moving_action
        (fun z : ((DualCertMeta × DcActive) × List ℕ) × ((DualCertFlat × SccTopoOut) × List ℕ) =>
          let hdr := z.1.1.1; let act := z.1.1.2; let raw := z.1.2
          let xt := z.2.1; let xs := z.2.2
          (((hdr.1, hdr.2.1, act.1.2.2.2.2), xs), (raw, (xt, act)))))
      |>.thenDo ((dcSliceTapeRegion C_tape d_tape).first
        (List ℕ × ((DualCertFlat × SccTopoOut) × DcActive)))
      |>.thenDo (verified_moving_action
        (fun z : List ℕ × (List ℕ × ((DualCertFlat × SccTopoOut) × DcActive)) =>
          ((z.2.1, z.1), z.2.2)))
      |>.thenDo (circReg.first ((DualCertFlat × SccTopoOut) × DcActive))
      |>.thenDo rBranch2).congr (fun _ => rfl)
  let rZero : VerifiedRegion (fun z : Branch1In => dcDegenerate z.1.1.1 z.1.1.2.1 z.1.1.2.2.1) :=
    ((verified_moving_action (fun z : Branch1In => z.1.1))
      |>.thenDo dcDegenerateRegion).congr (fun _ => rfl)
  ((buildGateFlatKeepRegion.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DualCertFlat × FlatGraph) × List ℕ => (z.1.2, (z.1.1, z.2))))
    |>.thenDo (sccTopoRegion.first (DualCertFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : SccTopoOut × (DualCertFlat × List ℕ) => ((z.2.1, z.1), z.2.2)))
    |>.thenDo (dcHasPosIntraKeepRegion.first (List ℕ))
    |>.thenDo (VerifiedRegion.branch branch1Test branch1Probe rPos rZero)).congr (fun _ => rfl)

private theorem dcSolverRegionImpl_cost_eq {circRun : List ℕ × List ℕ → Output}
    (circReg : VerifiedRegion circRun) (C_tape d_tape : ℕ) (p : DualCertFlat × List ℕ) :
    let x := p.1; let xs := p.2
    let g := buildGateFlat x
    let topo := sccTopo g
    (dcSolverRegionImpl circReg C_tape d_tape).plan.cost p =
      buildGateFlatKeepRegion.plan.cost x + 1 + sccTopoRegion.plan.cost g + 1 +
      dcHasPosIntraKeepRegion.plan.cost (x, topo) + 1 +
      if dcHasPosIntra x topo.2.2 = 1 then
        let hcirc := sccInteriorCircFromTopo (g, topo)
        let act := dcBuildActive x topo.2.2 hcirc
        let raw := dcEmitCircStream (x.1, act)
        let xs01 := dcSliceTape C_tape d_tape ((x.1.1, x.1.2.1, act.1.2.2.2.2), xs)
        let y := circRun (raw, xs01)
        1 + buildGateFlatKeepRegion.plan.cost x + 1 +
        copyNatListRegion.plan.cost topo.2.1 + 1 + copyNatListRegion.plan.cost topo.2.2 + 1 +
        sccInteriorCircFromTopoRegion.plan.cost (g, topo) + 1 +
        dcBuildActiveKeepRegion.plan.cost ((x, topo), hcirc) + 1 +
        dcEmitCircStreamKeepRegion.plan.cost (x.1, act) + 1 +
        (dcSliceTapeRegion C_tape d_tape).plan.cost ((x.1.1, x.1.2.1, act.1.2.2.2.2), xs) + 1 +
        circReg.plan.cost (raw, xs01) + 1 +
        if y.1 = 1 then 1 + dcPostprocessRegion.plan.cost ((x, topo), (act, y))
        else dcFailOutReg.plan.cost (y, ((x, topo), act))
      else
        1 + dcDegenerateRegion.plan.cost (x, topo) := by
  dsimp only [dcSolverRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost, VerifiedRegion.action_cost, branch1Test, branch2Test, Prod.mk.eta]
  split_ifs <;> omega

/-- **Standalone compiled small-word `VerifiedRegion` Dual-Certificate Extractor (`THEORY.md` §3.1,
Lemma 7.3)**:
runs in `O((n + m + xs.length + 1) · (log R)^d)` word-RAM steps, achieves unconditional soundness
(`flag = 1 → DualCertData.Accepts`), polynomial output `inputMetric`, and failure probability
`≤ 1 / I.R ^ a`. -/
theorem dualCertSolverRegion (a : ℕ) :
    ∃ (run : DualCertFlat × List ℕ → DualCertOut)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (I : DualCertData) (hI : I.Valid),
        let tapeNeed := C_tape * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_tape
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1.1 = 1 → I.Accepts hI (run (I.toFlat, xs))) ∧
        (∀ xs : List ℕ, (run (I.toFlat, xs)).1.1 = 0 ∨ (run (I.toFlat, xs)).1.1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (I.toFlat, xs) ≤
            C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (I.toFlat, xs)) ≤ C_met * (I.R + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (I.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1) := by
  obtain ⟨circRun, circReg, C_t0, d_t0, C_c0, d_c0, C_m0, d_m0, hCirc⟩ := circSolverRegion a
  let C_t := C_t0 + 1
  let d_t := d_t0
  let C_m := C_m0 + 1
  let d_m := d_m0 + 1
  let C_c := C_c0 + 1
  let d_c := d_c0
  let C_tape := C_t * 600 * 15 ^ d_t
  let d_tape := d_t
  let d_arg := max 16 (d_t + 1)
  let C_arg := 100000 + 2 * C_tape + 610
  let C_y := C_m * C_arg ^ d_m
  let d_y := d_arg * d_m
  let C_met := 100 * (C_y + 3) ^ 4 + 30
  let d_met := max (4 * d_y) 4
  let d_cost := max (d_c + d_t + 1) 2
  let C_bp := 20 * (C_y + 2) ^ 2
  let C_cost := 5000 + 20 * d_t + 100000 * C_c * (C_tape + 2) * 14 ^ d_c +
    200 * (C_bp.log2 + 2 * d_y + 5)
  refine ⟨dcRunFn circRun C_t d_t, dcSolverRegionImpl circReg C_t d_t,
    C_tape, d_tape, C_cost, d_cost, C_met, d_met, ?_⟩
  intro I hI tapeNeed
  set g := buildGateFlat I.toFlat
  have hg : FlatGraphSpec (gateDigraph I.d.toDigraph) g := buildGateFlat_spec I
  set topo := sccTopo g
  have ht : SccTopoSpec (gateDigraph I.d.toDigraph) topo :=
    sccTopo_spec (gateDigraph I.d.toDigraph) g hg
  have hR4 : 4 ≤ I.R := hI.R_ge_four
  have hlog1 : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hnR : I.d.n ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hmR : I.d.m ≤ I.R := by unfold DualCertData.R DirectedCutData.R; omega
  have hclog_le_R : Nat.clog 2 I.R + 1 ≤ I.R := by
    have h1 : Nat.clog 2 I.R ≤ I.R - 1 := by
      have : I.R ≤ 2 ^ (I.R - 1) := by
        have aux : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 1) := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk4 : 4 ≤ k
            · have hih := ih hk4
              have h2k : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by
                rw [Nat.add_sub_cancel, ← pow_succ]; congr 1; omega
              omega
            · have : k = 3 := by omega
              subst this; decide
        exact aux I.R hR4
      exact Nat.clog_le_of_le_pow this
    omega
  have hnondeg_bounds : ∀ (hpos : dcHasPosIntra I.toFlat topo.2.2 = 1) (xs : List ℕ),
      let hcirc := sccInteriorCircFromTopo (g, topo)
      let hh := sccInteriorCircFromTopo_spec (gateDigraph I.d.toDigraph) g topo hg ht
      let act := dcBuildActive I.toFlat topo.2.2 hcirc
      let raw := dcEmitCircStream (I.toFlat.1, act)
      let xs01 := dcSliceTape C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      let y := circRun (raw, xs01)
      let cIn := dcCircInput I hI ht hh hpos
      raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) ∧
      dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2 ≤ tapeNeed ∧
      inputMetric y ≤ C_y * I.R ^ d_y := by
    intro hpos xs hcirc hh act raw xs01 y cIn
    have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) :=
      dcEmitCircStream_eq I hI topo hcirc
    have hcap_le_need : dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2 ≤ tapeNeed := by
      have h1 : dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2 ≤
          C_t * 600 * (I.d.n + I.d.m + 1) * (15 * (Nat.clog 2 I.R + 1)) ^ d_t :=
        dcTapeCap_le_poly C_t d_t I hI topo hcirc
      have hmul : (15 * (Nat.clog 2 I.R + 1)) ^ d_t = 15 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t :=
        Nat.mul_pow 15 (Nat.clog 2 I.R + 1) d_t
      rw [hmul] at h1
      have hrew : C_t * 600 * (I.d.n + I.d.m + 1) * (15 ^ d_t * (Nat.clog 2 I.R + 1) ^ d_t) =
          tapeNeed := by
        dsimp only [tapeNeed, C_tape, d_tape]; ring
      rwa [hrew] at h1
    have hneed_poly : tapeNeed ≤ 2 * C_tape * I.R ^ (d_t + 1) := by
      have h3 : (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t ≤ 2 * I.R ^ (d_t + 1) := by
        have hnmR : I.d.n + I.d.m + 1 ≤ I.R := by
          unfold DualCertData.R DirectedCutData.R; omega
        calc (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t
            ≤ I.R * I.R ^ d_t := Nat.mul_le_mul hnmR (Nat.pow_le_pow_left hclog_le_R d_t)
          _ = I.R ^ (d_t + 1) := by rw [pow_succ, Nat.mul_comm]
          _ ≤ 2 * I.R ^ (d_t + 1) := by omega
      calc tapeNeed = C_tape * ((I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t) := by
            dsimp only [tapeNeed, d_tape]; ring
        _ ≤ C_tape * (2 * I.R ^ (d_t + 1)) := Nat.mul_le_mul_left _ h3
        _ = 2 * C_tape * I.R ^ (d_t + 1) := by ring
    have hy_met : inputMetric y ≤ C_y * I.R ^ d_y := by
      have hraw_met : inputMetric raw ≤ 100000 * I.R ^ 16 :=
        dcEmitCircStream_metric_le I hI ht hh hpos
      have hxs_met0 : inputMetric xs01 ≤ dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2 + 2 :=
        dcSliceTape_metric_le C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      have hxs_met : inputMetric xs01 ≤ 2 * C_tape * I.R ^ (d_t + 1) + 2 := by omega
      have hRc_le : PublicInput.R cIn ≤ 600 * I.R ^ 8 := dcCircInput_R_le I hI ht hh hpos
      have hR16 : I.R ^ 16 ≤ I.R ^ d_arg := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hRdt : I.R ^ (d_t + 1) ≤ I.R ^ d_arg := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hR8 : I.R ^ 8 ≤ I.R ^ d_arg :=
        Nat.pow_le_pow_right (by omega) (le_trans (by omega) (le_max_left 16 (d_t + 1)))
      have h1_arg : 1 ≤ I.R ^ d_arg := Nat.one_le_pow d_arg I.R (by omega)
      have hsum_arg : inputMetric raw + inputMetric xs01 + PublicInput.R cIn + 2 ≤
          C_arg * I.R ^ d_arg := by
        have h1 : 100000 * I.R ^ 16 ≤ 100000 * I.R ^ d_arg := Nat.mul_le_mul_left _ hR16
        have h2 : 2 * C_tape * I.R ^ (d_t + 1) ≤ 2 * C_tape * I.R ^ d_arg := Nat.mul_le_mul_left _ hRdt
        have h3 : 600 * I.R ^ 8 ≤ 600 * I.R ^ d_arg := Nat.mul_le_mul_left _ hR8
        have hdist : C_arg * I.R ^ d_arg =
            100000 * I.R ^ d_arg + 2 * C_tape * I.R ^ d_arg + 610 * I.R ^ d_arg := by
          dsimp only [C_arg]; ring
        omega
      have hc := (hCirc cIn).2.2.2.1 xs01
      rw [← hraw_eq] at hc
      have hdm : d_m0 ≤ d_m := by dsimp only [d_m]; omega
      have hcm : C_m0 ≤ C_m := by dsimp only [C_m]; omega
      have harg_pos : 1 ≤ inputMetric raw + inputMetric xs01 + PublicInput.R cIn + 2 := by omega
      calc inputMetric y
          ≤ C_m0 * (inputMetric raw + inputMetric xs01 + PublicInput.R cIn + 2) ^ d_m0 := hc
        _ ≤ C_m * (inputMetric raw + inputMetric xs01 + PublicInput.R cIn + 2) ^ d_m :=
            Nat.mul_le_mul hcm (Nat.pow_le_pow_right harg_pos hdm)
        _ ≤ C_m * (C_arg * I.R ^ d_arg) ^ d_m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_arg d_m)
        _ = C_y * I.R ^ d_y := by
            rw [Nat.mul_pow, ← pow_mul]; dsimp only [C_y, d_y]; ring
    exact ⟨hraw_eq, hcap_le_need, hy_met⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Unconditional soundness.
    intro xs hflag
    unfold dcRunFn at hflag ⊢
    dsimp only at hflag ⊢
    by_cases hpos : dcHasPosIntra I.toFlat topo.2.2 = 1
    · rw [if_pos hpos] at hflag ⊢
      set hcirc := sccInteriorCircFromTopo (g, topo)
      have hh := sccInteriorCircFromTopo_spec (gateDigraph I.d.toDigraph) g topo hg ht
      set act := dcBuildActive I.toFlat topo.2.2 hcirc
      set raw := dcEmitCircStream (I.toFlat.1, act)
      set xs01 := dcSliceTape C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      set y := circRun (raw, xs01)
      change (if y.1 = 1 then dcPostprocess I.toFlat topo act y else ((0, 1), [], [])).1.1 = 1 at hflag
      change I.Accepts hI (if y.1 = 1 then dcPostprocess I.toFlat topo act y else ((0, 1), [], []))
      have hy1 : y.1 = 1 := by
        by_contra hne
        rw [if_neg hne] at hflag; simp at hflag
      rw [if_pos hy1]
      set cIn := dcCircInput I hI ht hh hpos
      have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) :=
        dcEmitCircStream_eq I hI topo hcirc
      have hacc := (hCirc cIn).1 xs01 (by rwa [← hraw_eq])
      rw [← hraw_eq] at hacc
      exact dcPostprocess_accepts I hI ht hh hpos hacc
    · rw [if_neg hpos]
      have hzero : ∀ e : Fin I.d.m, topo.2.2.getD (I.d.n + e.val) 0 = 1 → I.ellNum e = 0 := by
        intro e hi
        by_contra hne
        exact hpos ((dcHasPosIntra_eq_one_iff I topo).mpr ⟨e, hi, Nat.pos_of_ne_zero hne⟩)
      exact (dcDegenerate_accepts I hI ht hzero).2
  · -- (2) Binary flag `0` or `1`.
    intro xs
    unfold dcRunFn; dsimp only
    by_cases hpos : dcHasPosIntra I.toFlat topo.2.2 = 1
    · rw [if_pos hpos]
      split_ifs with hy1
      · right; simp [dcPostprocess, hy1]
      · left; rfl
    · rw [if_neg hpos]; right; rfl
  · -- (3) Near-linear word-RAM cost bound.
    intro xs
    rw [dcSolverRegionImpl_cost_eq circReg C_t d_t (I.toFlat, xs)]
    dsimp only
    change buildGateFlatKeepRegion.plan.cost I.toFlat + 1 + sccTopoRegion.plan.cost g + 1 +
      dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) + 1 + _ ≤ _
    have hbg : buildGateFlatKeepRegion.plan.cost I.toFlat ≤ 6 * (I.d.n + I.d.m) + 12 :=
      buildGateFlatKeepRegion_cost I.toFlat
    have hst := sccTopoRegion_cost g
    have hst_len : g.1.1 = 2 * I.d.n ∧ g.1.2 = I.d.n + I.d.m ∧
        g.2.1.length = I.d.n + I.d.m ∧ g.2.2.length = I.d.n + I.d.m :=
      ⟨rfl, rfl, by simp [g, buildGateFlat, DualCertData.toFlat],
        by simp [g, buildGateFlat, DualCertData.toFlat]⟩
    have hhp : dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) ≤ 4 * I.d.m + 6 :=
      dcHasPosIntraKeepRegion_cost (I.toFlat, topo)
    have hpow_ge1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cost := Nat.one_le_pow _ _ hlog1
    by_cases hpos : dcHasPosIntra I.toFlat topo.2.2 = 1
    · rw [if_pos hpos]
      set hcirc := sccInteriorCircFromTopo (g, topo)
      have hh := sccInteriorCircFromTopo_spec (gateDigraph I.d.toDigraph) g topo hg ht
      set act := dcBuildActive I.toFlat topo.2.2 hcirc
      set raw := dcEmitCircStream (I.toFlat.1, act)
      set xs01 := dcSliceTape C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      set y := circRun (raw, xs01)
      set cIn := dcCircInput I hI ht hh hpos
      obtain ⟨hraw_eq, hcap_le, hy_met⟩ := hnondeg_bounds hpos xs
      have hcp1 := copyNatListRegion_cost topo.2.1
      have hcp2 := copyNatListRegion_cost topo.2.2
      have hclen : topo.2.1.length = 2 * I.d.n := ht.comp_len
      have hmlen : topo.2.2.length = I.d.n + I.d.m := ht.intra_len
      have hnc : topo.1 ≤ 2 * I.d.n := ht.numComps_le
      have hint : sccInteriorCircFromTopoRegion.plan.cost (g, topo) ≤
          200 * (2 * I.d.n) + 80 * (I.d.n + I.d.m) + 40 * topo.1 +
          25 * (I.d.n + I.d.m) + 25 * (I.d.n + I.d.m) + 20 * (I.d.n + I.d.m) + 400 := by
        have h := sccInteriorCircFromTopoRegion_cost (g, topo)
        dsimp only at h
        rw [hst_len.1, hst_len.2.1, hst_len.2.2.1, hst_len.2.2.2, hmlen] at h
        exact h
      have hba : dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) ≤
          35 * I.d.n + 40 * I.d.m + 80 := dcBuildActiveKeepRegion_cost ((I.toFlat, topo), hcirc)
      have hem : dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) =
          3 * dcCircStreamLen I.d.n act.1.1 + 4 :=
        dcEmitCircStreamKeepRegion_cost (I.toFlat.1, act)
      have hmAct : act.1.1 ≤ I.d.n + I.d.m := dcActArcs_length_le I.d.n I.d.m topo.2.2
      have hsl : (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) ≤
          3 * min xs.length (dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2) +
            2 * (20 * act.1.2.2.2.2 + 20).log2 + 2 * d_t + 20 :=
        dcSliceTapeRegion_cost C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      have hUc_le : act.1.2.2.2.2 ≤ 240 * I.R ^ 8 := dcU_le_poly I hI topo
      have hlogUc : (20 * act.1.2.2.2.2 + 20).log2 ≤ 15 * (Nat.clog 2 I.R + 1) := by
        have h1 : 20 * act.1.2.2.2.2 + 20 ≤ 5000 * I.R ^ 8 := by
          have := Nat.one_le_pow 8 I.R (by omega); omega
        have h2 := log2_le_of_mul_pow _ h1
        have h5000 : (5000 : ℕ).log2 = 12 := by decide
        rw [h5000] at h2; omega
      have hcirc_cost := (hCirc cIn).2.2.1 xs01
      rw [← hraw_eq] at hcirc_cost
      have hsz_c : PublicInput.size cIn ≤ 600 * (I.d.n + I.d.m + 1) :=
        dcCircInput_size_le I hI ht hh hpos
      have hlog_c : logScale cIn ≤ 14 * (Nat.clog 2 I.R + 1) :=
        dcCircInput_logScale_le I hI ht hh hpos
      have hxs01_len : xs01.length ≤ C_tape * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t :=
        (dcSliceTape_length_le_cap C_t d_t _).trans hcap_le
      have hpow_cd : (Nat.clog 2 I.R + 1) ^ (d_c + d_t) ≤ (Nat.clog 2 I.R + 1) ^ d_cost :=
        Nat.pow_le_pow_right hlog1 (le_trans (by omega) (le_max_left _ _))
      have hpow_1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cost := by
        calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
          _ ≤ (Nat.clog 2 I.R + 1) ^ d_cost := Nat.pow_le_pow_right hlog1 (by omega)
      have hmin_xs : min xs.length (dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2) ≤ xs.length :=
        min_le_left _ _
      have hcirc_fin : circReg.plan.cost (raw, xs01) ≤
          (C_c * (600 + C_tape + 1) * 14 ^ d_c) * (I.d.n + I.d.m + xs.length + 1) *
            (Nat.clog 2 I.R + 1) ^ d_cost := by
        have hsum_sz : PublicInput.size cIn + xs01.length + 1 ≤
            (600 + C_tape + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t := by
          have h1 : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_t := Nat.one_le_pow _ _ hlog1
          have hnm1 : 1 ≤ I.d.n + I.d.m + 1 := by omega
          have ht1 : 600 * (I.d.n + I.d.m + 1) ≤
              600 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t :=
            Nat.le_mul_of_pos_right _ h1
          have ht3 : 1 ≤ 1 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t := by
            calc 1 = 1 * 1 * 1 := rfl
              _ ≤ 1 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 1 hnm1) h1
          have hdist : (600 + C_tape + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t =
              600 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t +
              C_tape * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t +
              1 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t := by ring
          omega
        have hpow_c : (logScale cIn) ^ d_c0 ≤ 14 ^ d_c * (Nat.clog 2 I.R + 1) ^ d_c := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_c d_c
        calc circReg.plan.cost (raw, xs01)
            ≤ C_c0 * (PublicInput.size cIn + xs01.length + 1) * (logScale cIn) ^ d_c0 := hcirc_cost
          _ ≤ C_c * ((600 + C_tape + 1) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_t) *
                (14 ^ d_c * (Nat.clog 2 I.R + 1) ^ d_c) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsum_sz) hpow_c
          _ = (C_c * (600 + C_tape + 1) * 14 ^ d_c) * (I.d.n + I.d.m + 1) *
                (Nat.clog 2 I.R + 1) ^ (d_c + d_t) := by rw [pow_add]; ring
          _ ≤ (C_c * (600 + C_tape + 1) * 14 ^ d_c) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpow_cd
      have hpre_lin :
          buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
          dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
          buildGateFlatKeepRegion.plan.cost I.toFlat +
          copyNatListRegion.plan.cost topo.2.1 + copyNatListRegion.plan.cost topo.2.2 +
          sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
          dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) +
          dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) +
          (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 40 ≤
          (5000 + 20 * d_t) * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
        unfold dcCircStreamLen at hem
        have hlin0 : buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
            dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
            buildGateFlatKeepRegion.plan.cost I.toFlat +
            copyNatListRegion.plan.cost topo.2.1 + copyNatListRegion.plan.cost topo.2.2 +
            sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
            dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) +
            dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) +
            (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 40 ≤
            4900 * (I.d.n + I.d.m + xs.length + 1) + 2 * d_t + 30 * (Nat.clog 2 I.R + 1) := by
          rw [hst_len.1, hst_len.2.1, hst_len.2.2.1, hst_len.2.2.2] at hst
          omega
        have hsz_pos : 1 ≤ I.d.n + I.d.m + xs.length + 1 := by omega
        have ht1 : 4900 * (I.d.n + I.d.m + xs.length + 1) ≤
            4900 * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) :=
          Nat.le_mul_of_pos_right _ hlog1
        have ht2 : 2 * d_t ≤
            20 * d_t * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) := by
          calc 2 * d_t ≤ 20 * d_t := by omega
            _ = 20 * d_t * 1 * 1 := by ring
            _ ≤ 20 * d_t * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_pos) hlog1
        have ht3 : 30 * (Nat.clog 2 I.R + 1) ≤
            100 * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) := by
          calc 30 * (Nat.clog 2 I.R + 1) ≤ 100 * 1 * (Nat.clog 2 I.R + 1) := by omega
            _ ≤ 100 * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hsz_pos)
        have h1 : buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
            dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
            buildGateFlatKeepRegion.plan.cost I.toFlat +
            copyNatListRegion.plan.cost topo.2.1 + copyNatListRegion.plan.cost topo.2.2 +
            sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
            dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) +
            dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) +
            (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 40 ≤
            (5000 + 20 * d_t) * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) := by
          have hdist : (5000 + 20 * d_t) * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) =
              4900 * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) +
              20 * d_t * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) +
              100 * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) := by ring
          omega
        exact h1.trans (Nat.mul_le_mul_left _ hpow_1)
      have hC_bound : 5000 + 20 * d_t + C_c * (600 + C_tape + 1) * 14 ^ d_c +
          40 * (C_bp.log2 + 2 * d_y + 5) ≤ C_cost := by
        dsimp only [C_cost]
        have : 600 + C_tape + 1 ≤ 100000 * (C_tape + 2) := by omega
        have : C_c * (600 + C_tape + 1) * 14 ^ d_c ≤ 100000 * C_c * (C_tape + 2) * 14 ^ d_c := by
          have h1 := Nat.mul_le_mul_left C_c this
          have h2 := Nat.mul_le_mul_right (14 ^ d_c) h1
          linarith only [h2]
        omega
      change buildGateFlatKeepRegion.plan.cost I.toFlat + 1 + sccTopoRegion.plan.cost g + 1 +
        dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) + 1 +
        (1 + buildGateFlatKeepRegion.plan.cost I.toFlat + 1 +
          copyNatListRegion.plan.cost topo.2.1 + 1 + copyNatListRegion.plan.cost topo.2.2 + 1 +
          sccInteriorCircFromTopoRegion.plan.cost (g, topo) + 1 +
          dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) + 1 +
          dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) + 1 +
          (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 1 +
          circReg.plan.cost (raw, xs01) + 1 +
          if y.1 = 1 then 1 + dcPostprocessRegion.plan.cost ((I.toFlat, topo), (act, y))
          else dcFailOutReg.plan.cost (y, ((I.toFlat, topo), act))) ≤ _
      by_cases hy1 : y.1 = 1
      · rw [if_pos hy1]
        set dMax := (List.range act.1.1).foldl (fun acc k =>
          max acc (((List.range act.1.1).map (dpPosWord ((I.toFlat, topo), (act, y)))).getD k 0 -
            ((List.range act.1.1).map (dpNegWord ((I.toFlat, topo), (act, y)))).getD k 0)) 0
        have hpost : dcPostprocessRegion.plan.cost ((I.toFlat, topo), (act, y)) ≤
            ((max 1 act.1.2.2.1 * (max 1 dMax * max 1 dMax)).log2 + 1) * (11 * act.1.1 + 20) +
              25 * act.1.1 + 12 * I.d.n + 5 * I.d.m + 70 :=
          dcPostprocessRegion_cost ((I.toFlat, topo), (act, y))
        have hdMax_le : dMax ≤ 2 * C_y * I.R ^ d_y := by
          have h1 := dcPostprocess_dMax_le I topo hcirc y
          have h2 : 2 * inputMetric y ≤ 2 * (C_y * I.R ^ d_y) := Nat.mul_le_mul_left 2 hy_met
          have h3 : 2 * (C_y * I.R ^ d_y) = 2 * C_y * I.R ^ d_y := by ring
          exact h1.trans (h2.trans_eq h3)
        have hlMax_le : max 1 act.1.2.2.1 ≤ I.R := by
          have : act.1.2.2.1 = I.ellMax := dcEllMax_eq I
          have : I.ellMax ≤ I.R := by unfold DualCertData.R; omega
          omega
        have hbp_arg : max 1 act.1.2.2.1 * (max 1 dMax * max 1 dMax) ≤
            C_bp * I.R ^ (2 * d_y + 1) := by
          have h1 : max 1 dMax ≤ (2 * C_y + 1) * I.R ^ d_y := by
            have hpow1 : 1 ≤ I.R ^ d_y := Nat.one_le_pow d_y I.R (by omega)
            refine max_le ?_ ?_
            · calc 1 = 1 * 1 := rfl
                _ ≤ (2 * C_y + 1) * I.R ^ d_y := Nat.mul_le_mul (by omega) hpow1
            · exact hdMax_le.trans (Nat.mul_le_mul_right _ (by omega))
          calc max 1 act.1.2.2.1 * (max 1 dMax * max 1 dMax)
              ≤ I.R * (((2 * C_y + 1) * I.R ^ d_y) * ((2 * C_y + 1) * I.R ^ d_y)) :=
                Nat.mul_le_mul hlMax_le (Nat.mul_le_mul h1 h1)
            _ = (2 * C_y + 1) ^ 2 * I.R ^ (2 * d_y + 1) := by
                rw [pow_succ, two_mul, pow_add]; ring
            _ ≤ C_bp * I.R ^ (2 * d_y + 1) :=
                Nat.mul_le_mul_right _ (by
                  dsimp only [C_bp]
                  calc (2 * C_y + 1) ^ 2 ≤ (2 * (C_y + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                    _ = 4 * (C_y + 2) ^ 2 := by ring
                    _ ≤ 20 * (C_y + 2) ^ 2 := by omega)
        have hbp_log : (max 1 act.1.2.2.1 * (max 1 dMax * max 1 dMax)).log2 + 1 ≤
            (C_bp.log2 + 2 * d_y + 3) * (Nat.clog 2 I.R + 1) := by
          have h1 := log2_le_of_mul_pow _ hbp_arg
          nlinarith only [h1, hlog1]
        have hpost_fin : dcPostprocessRegion.plan.cost ((I.toFlat, topo), (act, y)) ≤
            40 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + xs.length + 1) *
              (Nat.clog 2 I.R + 1) ^ d_cost := by
          have hmul := Nat.mul_le_mul hbp_log
            (by omega : 11 * act.1.1 + 20 ≤ 20 * (I.d.n + I.d.m + 1))
          have hlin : 25 * act.1.1 + 12 * I.d.n + 5 * I.d.m + 70 ≤
              70 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) :=
            (by omega : 25 * act.1.1 + 12 * I.d.n + 5 * I.d.m + 70 ≤
              70 * (I.d.n + I.d.m + 1)).trans (Nat.le_mul_of_pos_right _ hlog1)
          have hpost_bound : dcPostprocessRegion.plan.cost ((I.toFlat, topo), (act, y)) ≤
              40 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
            have hmul_eq : (C_bp.log2 + 2 * d_y + 3) * (Nat.clog 2 I.R + 1) *
                (20 * (I.d.n + I.d.m + 1)) =
                20 * (C_bp.log2 + 2 * d_y + 3) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
              ring
            have h70 : 70 ≤ 20 * (C_bp.log2 + 2 * d_y + 5) := by omega
            have h70' : 70 * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ≤
                20 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h70)
            have h20 : 20 * (C_bp.log2 + 2 * d_y + 3) ≤ 20 * (C_bp.log2 + 2 * d_y + 5) := by omega
            have h20' : 20 * (C_bp.log2 + 2 * d_y + 3) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ≤
                20 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h20)
            have h40 : 40 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) =
                20 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) +
                20 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) := by
              ring
            rw [hmul_eq] at hmul
            omega
          exact hpost_bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hpow_1)
        have htot :
            (buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
            dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
            buildGateFlatKeepRegion.plan.cost I.toFlat +
            copyNatListRegion.plan.cost topo.2.1 + copyNatListRegion.plan.cost topo.2.2 +
            sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
            dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) +
            dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) +
            (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 40) +
            circReg.plan.cost (raw, xs01) +
            dcPostprocessRegion.plan.cost ((I.toFlat, topo), (act, y)) ≤
            C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
          have hdist : (5000 + 20 * d_t + C_c * (600 + C_tape + 1) * 14 ^ d_c +
                40 * (C_bp.log2 + 2 * d_y + 5)) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost =
              (5000 + 20 * d_t) * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost +
              (C_c * (600 + C_tape + 1) * 14 ^ d_c) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost +
              40 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost := by ring
          calc _ ≤ (5000 + 20 * d_t + C_c * (600 + C_tape + 1) * 14 ^ d_c +
                40 * (C_bp.log2 + 2 * d_y + 5)) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost := by omega
            _ ≤ C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_bound)
        omega
      · rw [if_neg hy1]
        have hfail := dcFailOutReg_cost (y, ((I.toFlat, topo), act))
        have htot :
            (buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
            dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
            buildGateFlatKeepRegion.plan.cost I.toFlat +
            copyNatListRegion.plan.cost topo.2.1 + copyNatListRegion.plan.cost topo.2.2 +
            sccInteriorCircFromTopoRegion.plan.cost (g, topo) +
            dcBuildActiveKeepRegion.plan.cost ((I.toFlat, topo), hcirc) +
            dcEmitCircStreamKeepRegion.plan.cost (I.toFlat.1, act) +
            (dcSliceTapeRegion C_t d_t).plan.cost ((I.d.n, I.d.m, act.1.2.2.2.2), xs) + 40) +
            circReg.plan.cost (raw, xs01) ≤
            C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
          have hdist : (5000 + 20 * d_t + C_c * (600 + C_tape + 1) * 14 ^ d_c +
                40 * (C_bp.log2 + 2 * d_y + 5)) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost =
              (5000 + 20 * d_t) * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost +
              (C_c * (600 + C_tape + 1) * 14 ^ d_c) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost +
              40 * (C_bp.log2 + 2 * d_y + 5) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost := by ring
          calc _ ≤ (5000 + 20 * d_t + C_c * (600 + C_tape + 1) * 14 ^ d_c +
                40 * (C_bp.log2 + 2 * d_y + 5)) * (I.d.n + I.d.m + xs.length + 1) *
                (Nat.clog 2 I.R + 1) ^ d_cost := by omega
            _ ≤ C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_bound)
        omega
    · rw [if_neg hpos]
      have hdeg : dcDegenerateRegion.plan.cost (I.toFlat, topo) ≤ 6 * I.d.n + 4 * I.d.m + 16 :=
        dcDegenerateRegion_cost (I.toFlat, topo)
      have h5000 : 5000 ≤ C_cost := by dsimp only [C_cost]; omega
      have hlin : buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
          dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
          dcDegenerateRegion.plan.cost (I.toFlat, topo) + 10 ≤
          5000 * (I.d.n + I.d.m + xs.length + 1) := by
        rw [hst_len.1, hst_len.2.1, hst_len.2.2.1, hst_len.2.2.2] at hst
        omega
      have htot : buildGateFlatKeepRegion.plan.cost I.toFlat + sccTopoRegion.plan.cost g +
          dcHasPosIntraKeepRegion.plan.cost (I.toFlat, topo) +
          dcDegenerateRegion.plan.cost (I.toFlat, topo) + 10 ≤
          C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost := by
        calc _ ≤ 5000 * (I.d.n + I.d.m + xs.length + 1) := hlin
          _ ≤ C_cost * (I.d.n + I.d.m + xs.length + 1) * 1 := by
              rw [mul_one]; exact Nat.mul_le_mul_right _ h5000
          _ ≤ C_cost * (I.d.n + I.d.m + xs.length + 1) * (Nat.clog 2 I.R + 1) ^ d_cost :=
              Nat.mul_le_mul_left _ hpow_ge1
      linarith only [htot]
  · -- (4) Polynomial output `inputMetric`.
    intro xs
    unfold dcRunFn; dsimp only
    have hR2_pos : 1 ≤ I.R + 2 := by omega
    by_cases hpos : dcHasPosIntra I.toFlat topo.2.2 = 1
    · rw [if_pos hpos]
      set hcirc := sccInteriorCircFromTopo (g, topo)
      set act := dcBuildActive I.toFlat topo.2.2 hcirc
      set raw := dcEmitCircStream (I.toFlat.1, act)
      set xs01 := dcSliceTape C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2), xs)
      set y := circRun (raw, xs01)
      obtain ⟨_, _, hy_met⟩ := hnondeg_bounds hpos xs
      change inputMetric (if y.1 = 1 then dcPostprocess I.toFlat topo act y else ((0, 1), [], [])) ≤ _
      split_ifs with hy1
      · have hpm := dcPostprocess_metric_le I hI ht hcirc y
        have h1 : I.R + inputMetric y + 2 ≤ (C_y + 3) * (I.R + 2) ^ d_y := by
          have hR_le : I.R ≤ (I.R + 2) ^ d_y := by
            have hdy1 : 1 ≤ d_y := by
              dsimp only [d_y, d_arg, d_m]
              exact Nat.mul_pos (by omega) (by omega)
            calc I.R ≤ I.R + 2 := by omega
              _ = (I.R + 2) ^ 1 := (pow_one _).symm
              _ ≤ (I.R + 2) ^ d_y := Nat.pow_le_pow_right hR2_pos hdy1
          have h1_le : 1 ≤ (I.R + 2) ^ d_y := Nat.one_le_pow _ _ hR2_pos
          have hy_le : inputMetric y ≤ C_y * (I.R + 2) ^ d_y :=
            hy_met.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d_y))
          have hdist : (C_y + 3) * (I.R + 2) ^ d_y =
              C_y * (I.R + 2) ^ d_y + (I.R + 2) ^ d_y + 2 * (I.R + 2) ^ d_y := by ring
          omega
        have h4 : 4 * d_y ≤ d_met := le_max_left _ _
        calc inputMetric (dcPostprocess I.toFlat topo act y)
            ≤ 100 * (I.R + inputMetric y + 2) ^ 4 := hpm
          _ ≤ 100 * ((C_y + 3) * (I.R + 2) ^ d_y) ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 4)
          _ = 100 * (C_y + 3) ^ 4 * (I.R + 2) ^ (4 * d_y) := by
              rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm d_y 4]; ring
          _ ≤ C_met * (I.R + 2) ^ d_met :=
              Nat.mul_le_mul (by dsimp only [C_met]; omega) (Nat.pow_le_pow_right hR2_pos h4)
      · have hfail_m : inputMetric (((0, 1), ([], [])) : DualCertOut) ≤ 20 := by
          have h1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
            ((0 : ℕ), (1 : ℕ)) (([] : List ℕ), ([] : List ℕ))
          have h11 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le (0 : ℕ) (1 : ℕ)
          have h12 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le ([] : List ℕ) ([] : List ℕ)
          have h0 : inputMetric (0 : ℕ) = 1 := by
            rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; rfl
          have h1n : inputMetric (1 : ℕ) = 1 := by
            rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; rfl
          have hnil : inputMetric ([] : List ℕ) ≤ 1 := by
            have := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le [] 0 (by simp)
            simpa using this
          omega
        have hge1 : 1 ≤ (I.R + 2) ^ d_met := Nat.one_le_pow _ _ hR2_pos
        have hC20 : 20 ≤ C_met := by dsimp only [C_met]; omega
        calc inputMetric (((0, 1), ([], [])) : DualCertOut) ≤ 20 := hfail_m
          _ ≤ C_met * 1 := by omega
          _ ≤ C_met * (I.R + 2) ^ d_met := Nat.mul_le_mul_left _ hge1
    · rw [if_neg hpos]
      have hdm := dcDegenerate_metric_le I hI ht
      have h34 : 3 ≤ d_met := le_trans (by omega) (le_max_right (4 * d_y) 4)
      have hR3 : I.R ^ 3 ≤ (I.R + 2) ^ d_met :=
        (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right hR2_pos h34)
      have hC10 : 10 ≤ C_met := by dsimp only [C_met]; omega
      exact hdm.trans (Nat.mul_le_mul hC10 hR3)
  · -- (5) Failure probability `≤ 1 / I.R ^ a`.
    intro N hN
    by_cases hpos : dcHasPosIntra I.toFlat topo.2.2 = 1
    · set hcirc := sccInteriorCircFromTopo (g, topo)
      have hh := sccInteriorCircFromTopo_spec (gateDigraph I.d.toDigraph) g topo hg ht
      set act := dcBuildActive I.toFlat topo.2.2 hcirc
      set raw := dcEmitCircStream (I.toFlat.1, act)
      set cIn := dcCircInput I hI ht hh hpos
      set L := dcTapeCap C_t d_t I.d.n I.d.m act.1.2.2.2.2
      have hL_ge_need : C_t0 * PublicInput.size cIn * (logScale cIn) ^ d_t0 ≤ L := by
        have h1 := dcTapeCap_ge_need C_t d_t I hI ht hh hpos
        have h2 : C_t0 * PublicInput.size cIn * (logScale cIn) ^ d_t0 ≤
            C_t * PublicInput.size cIn * (logScale cIn) ^ d_t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_t]; omega))
        exact h2.trans h1
      have hL_le_N : L ≤ N := (hnondeg_bounds hpos []).2.1.trans hN
      obtain ⟨badL, hfracL, hokL⟩ := (hCirc cIn).2.2.2.2 L hL_ge_need
      refine ⟨fun bs => badL (bs.take L), ?_, ?_⟩
      · have hproj := tapeFraction_take_le L N hL_le_N badL
        have hRge : (I.R : ℝ) ≤ (PublicInput.R cIn : ℝ) := by
          exact_mod_cast dcCircInput_R_ge I hI ht hh hpos
        have hRpos : (0 : ℝ) < (I.R : ℝ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < I.R)) a
        have hdiv : 1 / (PublicInput.R cIn : ℝ) ^ a ≤ 1 / (I.R : ℝ) ^ a :=
          one_div_le_one_div_of_le hRpos (pow_le_pow_left₀ (by positivity) hRge a)
        exact hproj.trans (hfracL.trans hdiv)
      · intro bs hbs hnot
        have htk_len : (bs.take L).length = L := by simp [hbs, Nat.min_eq_left hL_le_N]
        have hflag_c := hokL (bs.take L) htk_len hnot
        have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) :=
          dcEmitCircStream_eq I hI topo hcirc
        have hsl_eq := dcSliceTape_of_bools C_t d_t I.d.n I.d.m act.1.2.2.2.2 bs (by omega)
        unfold dcRunFn; dsimp only
        rw [if_pos hpos]
        set yBs := circRun (raw, dcSliceTape C_t d_t ((I.d.n, I.d.m, act.1.2.2.2.2),
            bs.map fun b => if b then 1 else 0))
        have hy1 : yBs.1 = 1 := by
          dsimp only [yBs]; rw [hraw_eq, hsl_eq]; exact hflag_c
        change (if yBs.1 = 1 then dcPostprocess I.toFlat topo act yBs else ((0, 1), [], [])).1.1 = 1
        rw [if_pos hy1]
        simp [dcPostprocess, hy1]
    · -- Degenerate case never fails (`bad := fun _ => False`)!
      refine ⟨fun _ => False, ?_, ?_⟩
      · have h0 : (tapeFraction N (fun _ => False) : ℝ) = 0 := by
          unfold tapeFraction; simp
        rw [h0]; positivity
      · intro bs _ _
        unfold dcRunFn; dsimp only
        rw [if_neg hpos]; rfl

end BlockFlow.Word.DirectedSpectral
