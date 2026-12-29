import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOracleStream
import MachineKit.MovingRegion
import Engine.Library.PublicPowerRegion
import BlockFlow.Word.Program.Core.SeedPoly
import BlockFlow.MaxFlow.Public.Write
import BlockFlow.Word.Setup.Matrix

set_option linter.all false

/-!
# Compiled Preprocessing, Stream Emitter, & Tape Slicer for QOL Oracle (`QOLOraclePrepRegion.lean`)

Provides the small-word compiled `VerifiedRegion` building blocks shared by `QOLOracleRegion.lean`:
1. **`sqrtPow2Region`**: `O(log x + 1)` power-of-two upper approximation of `Nat.sqrt x`
   (`Nat.sqrt x ≤ sqrtPow2 x ≤ 2 * (Nat.sqrt x + 1)` for `x ≥ 1`).
2. **Reusable linear-time array primitives**:
   - `compactKeepRegion`: filters `i < len` by `arr[i] = 1` (`mode = 0`) or `0 < arr[i]`
     (`mode = 1`), covering both `qolActEdges` and `qolActVerts`.
   - `bucketSumKeepRegion`: computes `qolHCircOutList` in `O(n + m + 1)` time (`bilinearEnv`).
   - `bucketDivSumRegion`: computes `zbP` and `zbN` by summing `k * n` terms into `k` buckets
     (`j = idx / n`) in `O(k * n + 1)` time (`bilinearEnv`).
   - `scatterIdxKeepRegion`: computes `qolVertIdxList` in `O(n + nAct + 1)` time.
   - `scatterArrRegion`: computes `qolFlatXNum` by scattering `mIn` values into `m` slots.
3. **`qolBuildPrepRegion`**: computes `(x, qolBuildPrep x (0, ([], intra)) hcirc)` in
   `O(n + m + n * k + 1)` time.
4. **`qolEmitSqStreamKeepRegion`**: emits `qolEmitSqStream (x, p)` in `O(k * (n + m) + 1)` time.
5. **`qolSliceTapeRegion`**: slices and binarizes the random tape up to `qolTapeCapPow2` in
   `O(min xs.length cap + log qU + log εD + d_tape + 1)` time.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Applications.Multi
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.RefineRegion.StageBounds

/-! ## 0. Primitive IR Helpers & `sqrtPow2Region` -/

private def qMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private def qMin (a b : ℕ) : ℕ := if a ≤ b then a else b
private def qAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private theorem qMax_eq (a b : ℕ) : qMax a b = max a b := by
  unfold qMax; split_ifs <;> omega

private theorem qMin_eq (a b : ℕ) : qMin a b = min a b := by
  unfold qMin; split_ifs <;> omega

private theorem qAbsDiff_eq (a b : ℕ) : qAbsDiff a b = natAbsDiff a b := by
  unfold qAbsDiff natAbsDiff; rfl

/-- One doubling step for `sqrtPow2`: doubles `acc` while `acc * acc < n`, capped at `n`. -/
def sqrtPow2Step (n : ℕ) (acc : ℕ) (_ : ℕ) : ℕ :=
  if acc * acc < n then qMin (acc + acc) n else acc

/-- Power-of-two upper approximation of `Nat.sqrt n` computed in `O(log n)` steps. -/
def sqrtPow2 (n : ℕ) : ℕ :=
  (List.range (Nat.log2 n + 1)).foldl (sqrtPow2Step n) 1

private theorem sqrtPow2Step_foldl_map (n : ℕ) (l : List ℕ) (init : ℕ) :
    (l.map Nat.succ).foldl (sqrtPow2Step n) init = l.foldl (sqrtPow2Step n) init := by
  induction l generalizing init with
  | nil => rfl
  | cons _ _ ih => simp [sqrtPow2Step, ih]

private theorem sqrtPow2Step_foldl {n : ℕ} (_hn : 1 ≤ n) (t c : ℕ) :
    (List.range t).foldl (sqrtPow2Step n) (2 ^ c) =
      2 ^ min (c + t) (max c ((Nat.clog 2 n + 1) / 2)) := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, sqrtPow2Step_foldl_map]
    have hiff : 2 ^ c * 2 ^ c < n ↔ c < (Nat.clog 2 n + 1) / 2 := by
      rw [← pow_add, show c + c = 2 * c by omega,
        ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega
    have hstep : sqrtPow2Step n (2 ^ c) 0 =
        if 2 ^ c * 2 ^ c < n then 2 ^ (c + 1) else 2 ^ c := by
      unfold sqrtPow2Step
      by_cases h : 2 ^ c * 2 ^ c < n
      · rw [if_pos h, if_pos h, qMin_eq]
        have hle : 2 ^ c + 2 ^ c ≤ n := by
          cases c with
          | zero => simp at h ⊢; omega
          | succ c' =>
            have h2 : 2 ≤ 2 ^ (c' + 1) := by
              rw [pow_succ]; have := Nat.one_le_pow c' 2 (by decide); omega
            have hmul : 2 * 2 ^ (c' + 1) ≤ 2 ^ (c' + 1) * 2 ^ (c' + 1) :=
              Nat.mul_le_mul_right _ h2
            omega
        rw [Nat.min_eq_left hle, pow_succ, Nat.mul_two]
      · rw [if_neg h, if_neg h]
    rw [hstep]
    by_cases h : 2 ^ c * 2 ^ c < n
    · rw [if_pos h, ih (c + 1)]
      have hc : c < (Nat.clog 2 n + 1) / 2 := hiff.mp h
      congr 1; omega
    · rw [if_neg h, ih c]
      have hc : (Nat.clog 2 n + 1) / 2 ≤ c := by
        have := mt hiff.mpr h; omega
      congr 1; omega

theorem sqrtPow2_eq {n : ℕ} (hn : 1 ≤ n) :
    sqrtPow2 n = 2 ^ ((Nat.clog 2 n + 1) / 2) := by
  unfold sqrtPow2
  have h := sqrtPow2Step_foldl hn (Nat.log2 n + 1) 0
  simp only [pow_zero, Nat.zero_add, Nat.zero_max] at h
  rw [h]
  have hclog : Nat.clog 2 n ≤ Nat.log2 n + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact le_of_lt (Nat.lt_log2_self (n := n))
  have hle : (Nat.clog 2 n + 1) / 2 ≤ Nat.log2 n + 1 := by omega
  rw [Nat.min_eq_right hle]

theorem sqrt_le_sqrtPow2 {n : ℕ} (hn : 1 ≤ n) : Nat.sqrt n ≤ sqrtPow2 n := by
  rw [sqrtPow2_eq hn]
  set b := (Nat.clog 2 n + 1) / 2
  have h2b : Nat.clog 2 n ≤ 2 * b := by omega
  have hle : n ≤ 2 ^ b * 2 ^ b := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      _ ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) h2b
      _ = 2 ^ b * 2 ^ b := by rw [show 2 * b = b + b by omega, pow_add]
  by_contra hlt
  have h1 : 2 ^ b + 1 ≤ Nat.sqrt n := by omega
  have h2 : (2 ^ b + 1) * (2 ^ b + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
  have h3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h4 : (2 ^ b + 1) * (2 ^ b + 1) = 2 ^ b * 2 ^ b + 2 * 2 ^ b + 1 := by ring
  omega

theorem sqrtPow2_le {n : ℕ} (hn : 1 ≤ n) : sqrtPow2 n ≤ 2 * (Nat.sqrt n + 1) := by
  rw [sqrtPow2_eq hn]
  set b := (Nat.clog 2 n + 1) / 2
  by_cases hb : b = 0
  · rw [hb, pow_zero]; omega
  · have hlt : 2 * (b - 1) < Nat.clog 2 n := by omega
    have hpow : 2 ^ (2 * (b - 1)) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hsq : 2 ^ (b - 1) * 2 ^ (b - 1) ≤ n := by
      rw [← pow_add, show (b - 1) + (b - 1) = 2 * (b - 1) by omega]; omega
    have hle : 2 ^ (b - 1) ≤ Nat.sqrt n := Nat.le_sqrt.mpr hsq
    have h2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega

private abbrev SqrtSt := (ℕ × ℕ) × ℕ
private def sqrtRem (s : SqrtSt) : ℕ := s.1.1
private def sqrtFlag (_s : SqrtSt) : ℕ := 0
private def sqrtLoopStep (s : SqrtSt) : SqrtSt :=
  ((s.1.1 - 1, s.1.2), sqrtPow2Step s.1.2 s.2 0)

private noncomputable def sqrtLoopStepReg : VerifiedRegion sqrtLoopStep :=
  verified_action(sqrtLoopStep)

private noncomputable def sqrtLoopProbe : CheckedProbe (Countdown.more sqrtRem sqrtFlag) :=
  compile_checked_probe(Countdown.more sqrtRem sqrtFlag)

private def sqrtLoopBound :
    IterationBound (Kernel.call sqrtLoopStep sqrtLoopStepReg.plan.cost) where
  cap := Envelope.linear 1
  inv m k s := 0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK m s.1.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12, h2⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hn, ha⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hnv := SizeOK.nat_iff.mp hn
    unfold sqrtLoopStep sqrtPow2Step; dsimp only
    by_cases h : s.2 * s.2 < s.1.2
    · rw [if_pos h]
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), hn, SizeOK.nat_iff.mpr ?_⟩
      rw [qMin_eq]
      exact lt_of_le_of_lt (Nat.min_le_right _ _) hnv
    · rw [if_neg h]
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn, ha⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hn, ha⟩ := hst
    change SizeOK (m + 1 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), hn.widen (by omega)⟩, ha.widen (by omega)⟩

private instance : Growth sqrtRem := by unfold sqrtRem; infer_instance

private noncomputable def sqrtLoopReg :
    VerifiedRegion (Countdown.output sqrtRem sqrtFlag sqrtLoopStep) :=
  VerifiedRegion.countdown sqrtRem sqrtFlag sqrtLoopStep sqrtLoopStepReg sqrtLoopProbe
    (fun s _ => by unfold sqrtRem sqrtLoopStep; rfl) sqrtLoopBound

private theorem sqrtLoop_eq (rem n acc : ℕ) :
    (Countdown.run sqrtFlag sqrtLoopStep rem ((rem, n), acc)).2 =
      (List.range rem).foldl (sqrtPow2Step n) acc := by
  induction rem generalizing acc with
  | zero => simp [Countdown.run]
  | succ rem ih =>
    simp only [Countdown.run, sqrtFlag, ↓reduceIte, sqrtLoopStep]
    rw [Nat.add_sub_cancel, ih, List.range_succ_eq_map, List.foldl_cons, sqrtPow2Step_foldl_map]

/-- Compiled `O(log n + 1)` region computing `sqrtPow2 n`. -/
noncomputable def sqrtPow2Region : VerifiedRegion sqrtPow2 :=
  ((verified_action(fun n : ℕ => (n, n)))
    |>.thenDo (logRegion.first ℕ)
    |>.thenDo (verified_action(fun z : ℕ × ℕ => (((z.1 + 1, z.2), (1 : ℕ)) : SqrtSt)))
    |>.thenDo sqrtLoopReg
    |>.thenDo (verified_action(fun z : SqrtSt => z.2))).congr (fun n => by
      dsimp only [Countdown.output, sqrtRem, sqrtPow2]
      exact sqrtLoop_eq (Nat.log2 n + 1) n 1)

theorem sqrtPow2Region_cost (n : ℕ) :
    sqrtPow2Region.plan.cost n ≤ 6 * Nat.log2 n + 14 := by
  dsimp only [sqrtPow2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hlog : logRegion.plan.cost n = 2 * Nat.log2 n + 3 := rfl
  have hloop : sqrtLoopReg.plan.cost ((Nat.log2 n + 1, n), 1) ≤ 3 * (Nat.log2 n + 1) + 1 :=
    countdown_charge_le_const_one sqrtFlag sqrtLoopStep (Nat.log2 n + 1) _
  change (((1 + logRegion.plan.cost n) + 1) + sqrtLoopReg.plan.cost _) + 1 ≤ _
  rw [hlog]; omega

/-- Compiled `O(k + 1)` region building `List.replicate k (0, 0)`. -/
private def zeroPairWord (_k _i : ℕ) : ℕ × ℕ := (0, 0)
private def zeroPairWork (k : ℕ) : ℕ := 3 * k + 4
private instance : Growth zeroPairWork := by unfold zeroPairWork; infer_instance

noncomputable def zeroPairsKeepRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroPairWord k))) :=
  verified_bounded(Algorithm.fillRows (fun k : ℕ => k) zeroPairWord,
    zeroPairWork, fill_cost (fun k : ℕ => k) zeroPairWord)

noncomputable def emptyPairListRegion :
    VerifiedRegion (fun _ : ℕ => ([] : List (ℕ × ℕ))) :=
  ((verified_action(fun _ : ℕ => (0 : ℕ)))
    |>.thenDo zeroPairsKeepRegion
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => z.2))).congr (fun _ => rfl)

theorem emptyPairListRegion_cost (u : ℕ) :
    emptyPairListRegion.plan.cost u ≤ 8 := by
  dsimp only [emptyPairListRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change (1 + (3 * 0 + 4)) + 1 ≤ _
  omega

/-! ## 1. Generic Compact-Filter Region (`compactKeepRegion`) -/

/-- Filter predicate selected by `mode`: `0` checks `val = 1`; `≠ 0` checks `0 < val`. -/
def compactPred (mode val : ℕ) : Bool :=
  if mode = 0 then decide (val = 1) else decide (0 < val)

/-- Pure filtered index list for `compactPred`. -/
def compactList (mode len : ℕ) (arr : List ℕ) : List ℕ :=
  (List.range len).filter fun i => compactPred mode (arr.getD i 0)

theorem compactList_zero (m : ℕ) (intra : List ℕ) :
    compactList 0 m intra = qolActEdges m intra := rfl

theorem compactList_one (n : ℕ) (hOut : List ℕ) :
    compactList 1 n hOut = qolActVerts n hOut := rfl

private abbrev CmpIn := (ℕ × ℕ) × List ℕ

private def cmpCountStep (c : CmpIn) (acc i : ℕ) : ℕ :=
  let v := c.2.getD i 0
  if c.1.1 = 0 then (if v = 1 then acc + 1 else acc)
  else (if 0 < v then acc + 1 else acc)

private def cmpCountWork (z : CmpIn × ℕ) : ℕ := 4 * z.1.1.2 + 3
private instance : Growth cmpCountWork := by unfold cmpCountWork; infer_instance

private noncomputable def cmpCountFoldReg :
    VerifiedRegion (fun z : CmpIn × ℕ =>
      (z.1, (List.range z.1.1.2).foldl (cmpCountStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : CmpIn => c.1.2) cmpCountStep,
    cmpCountWork, foldPlan_cost (fun c : CmpIn => c.1.2) cmpCountStep)

private theorem cmpCount_eq_len (mode len : ℕ) (arr : List ℕ) :
    (List.range len).foldl (cmpCountStep ((mode, len), arr)) 0 =
      (compactList mode len arr).length := by
  unfold compactList
  have hgen : ∀ k : ℕ,
      (List.range k).foldl (cmpCountStep ((mode, len), arr)) 0 =
        ((List.range k).filter fun i => compactPred mode (arr.getD i 0)).length := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.filter_append, List.length_append, ih]
      unfold cmpCountStep compactPred; dsimp only
      by_cases hm : mode = 0
      · simp only [hm, ↓reduceIte]
        by_cases h1 : arr.getD k 0 = 1
        · simp only [h1, ↓reduceIte, decide_true, List.filter_cons, List.filter_nil,
            List.length_cons, List.length_nil]
        · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true, List.filter_cons,
            List.filter_nil, List.length_nil, Nat.add_zero]
      · simp only [hm, ↓reduceIte]
        by_cases h1 : 0 < arr.getD k 0
        · simp only [h1, ↓reduceIte, decide_true, List.filter_cons, List.filter_nil,
            List.length_cons, List.length_nil]
        · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true, List.filter_cons,
            List.filter_nil, List.length_nil, Nat.add_zero]
  exact hgen len

private abbrev CmpFillSt := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def cmpFillRem (s : CmpFillSt) : ℕ := s.1.1
private def cmpFillFlag (_s : CmpFillSt) : ℕ := 0

private def cmpFillStep (s : CmpFillSt) : CmpFillSt :=
  let rem := s.1.1; let i := s.1.2.1; let cnt := s.1.2.2.1; let mode := s.1.2.2.2
  let arr := s.2.1; let out := s.2.2
  let v := arr.getD i 0
  let keep := if mode = 0 then (if v = 1 then 1 else 0) else (if 0 < v then 1 else 0)
  if keep = 1 then ((rem - 1, i + 1, cnt + 1, mode), (arr, out.set cnt i))
  else ((rem - 1, i + 1, cnt, mode), (arr, out))

private noncomputable def cmpFillStepReg : VerifiedRegion cmpFillStep :=
  verified_action(cmpFillStep)

private noncomputable def cmpFillProbe : CheckedProbe (Countdown.more cmpFillRem cmpFillFlag) :=
  compile_checked_probe(Countdown.more cmpFillRem cmpFillFlag)

private def cmpFillBound :
    IterationBound (Kernel.call cmpFillStep cmpFillStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h1222, h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hc, hmd, harr, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hcv := SizeOK.nat_iff.mp hc
    unfold cmpFillStep; dsimp only
    by_cases hkeep :
        (if s.1.2.2.2 = 0 then (if s.2.1.getD s.1.2.1 0 = 1 then 1 else 0)
         else (if 0 < s.2.1.getD s.1.2.1 0 then 1 else 0)) = 1
    · rw [if_pos hkeep]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hmd, harr,
        SizeOK.rowSet (hout.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · rw [if_neg hkeep]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hc.widen (by omega), hmd, harr, hout.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hi, hc, hmd, harr, hout⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hc.widen (by omega), hmd.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨harr.widen (by omega), hout.widen (by omega)⟩⟩

private instance : Growth cmpFillRem := by unfold cmpFillRem; infer_instance

private noncomputable def cmpFillLoopReg :
    VerifiedRegion (Countdown.output cmpFillRem cmpFillFlag cmpFillStep) :=
  VerifiedRegion.countdown cmpFillRem cmpFillFlag cmpFillStep cmpFillStepReg cmpFillProbe
    (fun s _ => by unfold cmpFillRem cmpFillStep; dsimp only; split_ifs <;> rfl) cmpFillBound

private theorem cmpFillLoop_eq (mode len : ℕ) (arr : List ℕ) :
    let mOut := (compactList mode len arr).length
    let fin := Countdown.output cmpFillRem cmpFillFlag cmpFillStep
      ((len, 0, 0, mode), (arr, List.replicate mOut 0))
    fin.2.1 = arr ∧ fin.2.2 = compactList mode len arr := by
  intro mOut fin
  have hinv : ∀ (rem a cnt : ℕ) (out : List ℕ) (hsum : a + rem = len) (hlen : out.length = mOut),
      let pref := (List.range a).filter fun x => compactPred mode (arr.getD x 0)
      cnt = pref.length →
      (∀ i (hi : i < pref.length), out[i]'(by
        have hle : pref.length ≤ mOut := by
          unfold mOut compactList
          have htake : List.range a = (List.range len).take a := by
            rw [List.take_range, Nat.min_eq_left (by omega)]
          dsimp only [pref]; rw [htake]
          exact (List.Sublist.filter _ (List.take_sublist a (List.range len))).length_le
        omega) = pref[i]'hi) →
      let res := Countdown.run cmpFillFlag cmpFillStep rem
        ((rem, a, cnt, mode), (arr, out))
      res.2.1 = arr ∧ res.2.2 = compactList mode len arr := by
    intro rem
    induction rem with
    | zero =>
      intro a cnt out hsum hlen pref _ hpref
      have ha : a = len := by omega
      subst a
      have hpeq : pref = compactList mode len arr := rfl
      refine ⟨rfl, ?_⟩
      dsimp only [Countdown.run]
      apply List.ext_getElem
      · exact hlen
      · intro i hi1 hi2
        have h := hpref i (by rwa [hpeq])
        simpa [hpeq] using h
    | succ rem ih =>
      intro a cnt out hsum hlen pref hcnt hpref
      simp only [Countdown.run, cmpFillFlag, ↓reduceIte, cmpFillStep]
      have hkp :
          ((if mode = 0 then (if arr.getD a 0 = 1 then 1 else 0)
            else (if 0 < arr.getD a 0 then 1 else 0)) = 1) ↔
            compactPred mode (arr.getD a 0) = true := by
        unfold compactPred
        by_cases hm : mode = 0
        · rw [if_pos hm, if_pos hm]
          by_cases h1 : arr.getD a 0 = 1
          · simp only [h1, ↓reduceIte, decide_true]
          · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true]; decide
        · rw [if_neg hm, if_neg hm]
          by_cases h1 : 0 < arr.getD a 0
          · simp only [h1, ↓reduceIte, decide_true]
          · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true]; decide
      have hpref_next :
          (List.range (a + 1)).filter (fun x => compactPred mode (arr.getD x 0)) =
            if compactPred mode (arr.getD a 0) = true then pref ++ [a] else pref := by
        rw [List.range_succ, List.filter_append]
        by_cases h1 : compactPred mode (arr.getD a 0) = true
        · simp only [pref, List.filter_cons, List.filter_nil, h1, ↓reduceIte]
        · have h0 : compactPred mode (arr.getD a 0) = false := Bool.eq_false_iff.mpr h1
          simp only [pref, List.filter_cons, List.filter_nil, h0, Bool.false_eq_true, ↓reduceIte,
            List.append_nil]
      by_cases h1 : compactPred mode (arr.getD a 0) = true
      · rw [if_pos (hkp.mpr h1), Nat.add_sub_cancel]
        have hlen_next :
            ((List.range (a + 1)).filter fun x => compactPred mode (arr.getD x 0)).length =
              pref.length + 1 := by
          rw [hpref_next, if_pos h1, List.length_append, List.length_singleton]
        have hlt_mOut : pref.length < mOut := by
          have hsub : List.Sublist
              ((List.range (a + 1)).filter fun x => compactPred mode (arr.getD x 0))
              (compactList mode len arr) := by
            unfold compactList
            have htake : List.range (a + 1) = (List.range len).take (a + 1) := by
              rw [List.take_range, Nat.min_eq_left (by omega)]
            rw [htake]; exact List.Sublist.filter _ (List.take_sublist _ _)
          have := hsub.length_le; omega
        apply ih (a + 1) (cnt + 1) (out.set cnt a) (by omega) (by simp [hlen])
          (by rw [hcnt, hlen_next])
        intro i hi
        rw [hlen_next] at hi
        by_cases hlt : i < pref.length
        · rw [List.getElem_set_ne (by omega)]
          have hget : ((List.range (a + 1)).filter
              fun x => compactPred mode (arr.getD x 0))[i]'(by omega) = pref[i]'hlt := by
            simp only [hpref_next, if_pos h1]
            exact List.getElem_append_left hlt
          rw [hget]; exact hpref i hlt
        · have heq : i = pref.length := by omega
          subst heq
          rw [hcnt, List.getElem_set_self]
          simp only [hpref_next, if_pos h1]
          rw [List.getElem_append_right (le_refl _)]; simp
      · rw [if_neg (mt hkp.mp h1), Nat.add_sub_cancel]
        have hlen_next :
            ((List.range (a + 1)).filter fun x => compactPred mode (arr.getD x 0)).length =
              pref.length := by
          rw [hpref_next, if_neg h1]
        apply ih (a + 1) cnt out (by omega) hlen (by rw [hcnt, hlen_next])
        intro i hi
        rw [hlen_next] at hi
        have hget : ((List.range (a + 1)).filter
            fun x => compactPred mode (arr.getD x 0))[i]'(by omega) = pref[i]'hi := by
          simp only [hpref_next, if_neg h1]
        rw [hget]; exact hpref i hi
  exact hinv len 0 0 (List.replicate mOut 0) (by omega) List.length_replicate rfl (by simp)

/-- Retaining `O(len + 1)` region computing `compactList c.1.1 c.1.2 c.2`. -/
noncomputable def compactKeepRegion :
    VerifiedRegion (fun c : CmpIn => (c, compactList c.1.1 c.1.2 c.2)) :=
  ((verified_action(fun c : CmpIn => (c, (0 : ℕ))))
    |>.thenDo cmpCountFoldReg
    |>.thenDo (verified_moving_action (fun z : CmpIn × ℕ => (z.2, z.1)))
    |>.thenDo (zerosRegion.first CmpIn)
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × CmpIn => (((z.2.1.2, 0, 0, z.2.1.1), (z.2.2, z.1)) : CmpFillSt)))
    |>.thenDo cmpFillLoopReg
    |>.thenDo (verified_moving_action
      (fun s : CmpFillSt => ((((s.1.2.2.2, s.1.2.1), s.2.1) : CmpIn), s.2.2)))).congr (fun c => by
      dsimp only
      have hcnt := cmpCount_eq_len c.1.1 c.1.2 c.2
      rw [hcnt]
      have hloop := cmpFillLoop_eq c.1.1 c.1.2 c.2
      have hlen_eq : (Countdown.output cmpFillRem cmpFillFlag cmpFillStep
          ((c.1.2, 0, 0, c.1.1), (c.2, List.replicate (compactList c.1.1 c.1.2 c.2).length 0))).1.2.1 =
          c.1.2 := by
        have hstep : ∀ (rem i cnt : ℕ) (arr out : List ℕ),
            (Countdown.run cmpFillFlag cmpFillStep rem ((rem, i, cnt, c.1.1), (arr, out))).1.2.1 =
              i + rem := by
          intro rem; induction rem with
          | zero => intro i _ _ _; simp [Countdown.run]
          | succ rem ih =>
            intro i cnt arr out
            simp only [Countdown.run, cmpFillFlag, ↓reduceIte, cmpFillStep, Nat.add_sub_cancel]
            split_ifs <;> (rw [ih]; omega)
        simpa [Countdown.output, cmpFillRem] using
          hstep c.1.2 0 0 c.2 (List.replicate (compactList c.1.1 c.1.2 c.2).length 0)
      have hmode_eq : (Countdown.output cmpFillRem cmpFillFlag cmpFillStep
          ((c.1.2, 0, 0, c.1.1), (c.2, List.replicate (compactList c.1.1 c.1.2 c.2).length 0))).1.2.2.2 =
          c.1.1 := by
        have hstep : ∀ (rem i cnt : ℕ) (arr out : List ℕ),
            (Countdown.run cmpFillFlag cmpFillStep rem ((rem, i, cnt, c.1.1), (arr, out))).1.2.2.2 =
              c.1.1 := by
          intro rem; induction rem with
          | zero => intro _ _ _ _; simp [Countdown.run]
          | succ rem ih =>
            intro i cnt arr out
            simp only [Countdown.run, cmpFillFlag, ↓reduceIte, cmpFillStep, Nat.add_sub_cancel]
            split_ifs <;> exact ih _ _ _ _
        simpa [Countdown.output, cmpFillRem] using
          hstep c.1.2 0 0 c.2 (List.replicate (compactList c.1.1 c.1.2 c.2).length 0)
      refine Prod.ext ?_ hloop.2
      refine Prod.ext (Prod.ext hmode_eq hlen_eq) hloop.1)

theorem compactKeepRegion_cost (c : CmpIn) :
    compactKeepRegion.plan.cost c ≤ 13 * c.1.2 + 16 := by
  dsimp only [compactKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hcf : cmpCountFoldReg.plan.cost (c, 0) = 4 * c.1.2 + 3 := rfl
  have hcnt := cmpCount_eq_len c.1.1 c.1.2 c.2
  have hlen : (compactList c.1.1 c.1.2 c.2).length ≤ c.1.2 := by
    unfold compactList; exact (List.length_filter_le _ _).trans (by simp)
  have hloop : cmpFillLoopReg.plan.cost
      ((c.1.2, 0, 0, c.1.1), (c.2, List.replicate ((List.range c.1.2).foldl (cmpCountStep c) 0) 0)) ≤
      3 * c.1.2 + 1 :=
    countdown_charge_le_const_one cmpFillFlag cmpFillStep c.1.2 _
  change ((((((1 + cmpCountFoldReg.plan.cost (c, 0)) + 1) +
    (6 * (List.range c.1.2).foldl (cmpCountStep c) 0 + 5)) + 1) +
    cmpFillLoopReg.plan.cost _) + 1) ≤ _
  rw [hcnt] at hloop
  rw [hcf, hcnt]; omega

/-! ## 2. Bucket-Sum Region (`bucketSumKeepRegion`) for `qolHCircOutList` -/

private theorem bs_le_mk1 (m k : ℕ) : m ≤ m * (k + 1) + m := Nat.le_add_left m (m * (k + 1))
private theorem bs_step_eq (m k : ℕ) : m * (k + 1) + m + m = m * (k + 1 + 1) + m := by ring
private theorem bs_le_step (m k : ℕ) : m * (k + 1) + m ≤ m * (k + 1 + 1) + m := by
  rw [← bs_step_eq]; exact Nat.le_add_right _ _
private theorem bs_mk_le_fit (m k : ℕ) : m + k ≤ m * (k + 1) + m + k := by
  have := bs_le_mk1 m k; omega
private theorem bs_m_le_fit (m k : ℕ) : m ≤ m * (k + 1) + m + k := by
  have := bs_le_mk1 m k; omega

private abbrev BSumSt := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def bSumRem (s : BSumSt) : ℕ := s.1.1
private def bSumFlag (_s : BSumSt) : ℕ := 0

private def bSumStep (s : BSumSt) : BSumSt :=
  let rem := s.1.1; let e := s.1.2
  let keys := s.2.1; let vals := s.2.2.1; let out := s.2.2.2
  let v := keys.getD e 0
  ((rem - 1, e + 1), (keys, vals, out.set v (out.getD v 0 + vals.getD e 0)))

private noncomputable def bSumStepReg : VerifiedRegion bSumStep := verified_action(bSumStep)
private noncomputable def bSumProbe : CheckedProbe (Countdown.more bSumRem bSumFlag) :=
  compile_checked_probe(Countdown.more bSumRem bSumFlag)

private def bSumBound :
    IterationBound (Kernel.call bSumStep bSumStepReg.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK (m * (k + 1) + m) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h221,
      h222.widen (bs_le_mk1 m 0)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, he, hk, hv, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hpos : 0 < m * (k + 1) + m := Nat.lt_of_lt_of_le hm (bs_le_mk1 m k)
    have h1 : s.2.2.2.getD (s.2.1.getD s.1.2 0) 0 + s.2.2.1.getD s.1.2 0 <
        m * (k + 1 + 1) + m := by
      rw [← bs_step_eq]
      exact Nat.add_lt_add (sizeOK_getD_lt hout hpos _) (sizeOK_getD_lt hv hm _)
    unfold bSumStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hv,
      SizeOK.rowSet (hout.widen (bs_le_step m k)) (SizeOK.nat_iff.mpr h1)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, he, hk, hv, hout⟩ := hst
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (bs_mk_le_fit m k), he.widen (bs_mk_le_fit m k)⟩,
       SizeOK.pair_iff.mpr ⟨hk.widen (bs_m_le_fit m k),
        SizeOK.pair_iff.mpr ⟨hv.widen (bs_m_le_fit m k), hout.widen (by omega)⟩⟩⟩

private instance : Growth bSumRem := by unfold bSumRem; infer_instance

private noncomputable def bSumLoopReg :
    VerifiedRegion (Countdown.output bSumRem bSumFlag bSumStep) :=
  VerifiedRegion.countdown bSumRem bSumFlag bSumStep bSumStepReg bSumProbe
    (fun s _ => by unfold bSumRem bSumStep; rfl) bSumBound

private theorem bSumLoop_eq (n m : ℕ) (keys vals : List ℕ) :
    let fin := Countdown.output bSumRem bSumFlag bSumStep
      ((m, 0), (keys, vals, List.replicate n 0))
    fin.2.1 = keys ∧ fin.2.2.1 = vals ∧ fin.2.2.2 = qolHCircOutList n m keys vals := by
  have hinv : ∀ (rem e : ℕ) (out : List ℕ),
      e + rem = m → out.length = n →
      (∀ v < n, out.getD v 0 =
        (List.range e).foldl (fun acc i => if keys.getD i 0 = v then acc + vals.getD i 0 else acc) 0) →
      let res := Countdown.run bSumFlag bSumStep rem ((rem, e), (keys, vals, out))
      res.2.1 = keys ∧ res.2.2.1 = vals ∧ res.2.2.2 = qolHCircOutList n m keys vals := by
    intro rem; induction rem with
    | zero =>
      intro e out hsum hlen hout
      dsimp only [Countdown.run]
      have he : e = m := by omega
      subst e
      refine ⟨rfl, rfl, ?_⟩
      apply List.ext_getElem
      · simp [qolHCircOutList, hlen]
      · intro v hv1 hv2
        have hv : v < n := by omega
        have h1 := hout v hv
        rw [List.getD_eq_getElem _ _ hv1] at h1
        simp [qolHCircOutList, h1]
    | succ rem ih =>
      intro e out hsum hlen hout
      simp only [Countdown.run, bSumFlag, ↓reduceIte, bSumStep, Nat.add_sub_cancel]
      apply ih (e + 1) _ (by omega) (by simp [hlen])
      intro v hv
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hkv : keys.getD e 0 = v
      · rw [if_pos hkv, hkv, getD_set_self _ _ _ _ (by omega), hout v hv]
      · rw [if_neg hkv, getD_set_ne _ _ _ _ _ hkv, hout v hv]
  exact hinv m 0 (List.replicate n 0) (by omega) List.length_replicate
    (fun v hv => by
      rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]; rfl)

/-- Retaining `O(n + m + 1)` region computing `qolHCircOutList n m keys vals`. -/
noncomputable def bucketSumKeepRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (z, qolHCircOutList z.1.1 z.1.2 z.2.1 z.2.2)) :=
  ((verified_moving_action
      (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => (z.1.1, z)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ)) =>
        ((((z.2.1.2, 0), (z.2.2.1, z.2.2.2, z.1)) : BSumSt), z.2.1)))
    |>.thenDo (bSumLoopReg.first (ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun z : BSumSt × (ℕ × ℕ) => ((z.2, (z.1.2.1, z.1.2.2.1)), z.1.2.2.2)))).congr (fun z => by
      dsimp only
      have h := bSumLoop_eq z.1.1 z.1.2 z.2.1 z.2.2
      exact Prod.ext (Prod.ext rfl (Prod.ext h.1 h.2.1)) h.2.2)

theorem bucketSumKeepRegion_cost (z : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    bucketSumKeepRegion.plan.cost z ≤ 6 * z.1.1 + 3 * z.1.2 + 10 := by
  dsimp only [bucketSumKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hloop : bSumLoopReg.plan.cost ((z.1.2, 0), (z.2.1, z.2.2, List.replicate z.1.1 0)) ≤
      3 * z.1.2 + 1 :=
    countdown_charge_le_const_one bSumFlag bSumStep z.1.2 _
  change (((1 + (6 * z.1.1 + 5)) + 1) + bSumLoopReg.plan.cost _) + 1 ≤ _
  omega

/-! ## 3. Bucket-Div-Sum Region (`bucketDivSumRegion`) for Outcome-2 `zbP` / `zbN` -/

/-- Pure bucket sum by quotient `j = idx / n` over `idx < k * n`. -/
def bucketDivSum (k n : ℕ) (vals : List ℕ) : List ℕ :=
  (List.range k).map fun j =>
    (List.range n).foldl (fun acc u => acc + vals.getD (j * n + u) 0) 0

private abbrev BDivSt := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def bDivRem (s : BDivSt) : ℕ := s.1.1
private def bDivFlag (_s : BDivSt) : ℕ := 0

private def bDivStep (s : BDivSt) : BDivSt :=
  let rem := s.1.1; let idx := s.1.2.1; let n := s.1.2.2
  let vals := s.2.1; let out := s.2.2
  let j := idx / n
  ((rem - 1, idx + 1, n), (vals, out.set j (out.getD j 0 + vals.getD idx 0)))

private noncomputable def bDivStepReg : VerifiedRegion bDivStep := verified_action(bDivStep)
private noncomputable def bDivProbe : CheckedProbe (Countdown.more bDivRem bDivFlag) :=
  compile_checked_probe(Countdown.more bDivRem bDivFlag)

private def bDivBound :
    IterationBound (Kernel.call bDivStep bDivStepReg.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m * (k + 1) + m) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h122, h21,
      h22.widen (bs_le_mk1 m 0)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hn, hv, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hpos : 0 < m * (k + 1) + m := Nat.lt_of_lt_of_le hm (bs_le_mk1 m k)
    have h1 : s.2.2.getD (s.1.2.1 / s.1.2.2) 0 + s.2.1.getD s.1.2.1 0 <
        m * (k + 1 + 1) + m := by
      rw [← bs_step_eq]
      exact Nat.add_lt_add (sizeOK_getD_lt hout hpos _) (sizeOK_getD_lt hv hm _)
    unfold bDivStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hn, hv,
      SizeOK.rowSet (hout.widen (bs_le_step m k)) (SizeOK.nat_iff.mpr h1)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hi, hn, hv, hout⟩ := hst
    change SizeOK (m * (k + 1) + m + k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (bs_mk_le_fit m k),
        SizeOK.pair_iff.mpr ⟨hi.widen (bs_mk_le_fit m k), hn.widen (bs_m_le_fit m k)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hv.widen (bs_m_le_fit m k), hout.widen (by omega)⟩⟩

private instance : Growth bDivRem := by unfold bDivRem; infer_instance

private noncomputable def bDivLoopReg :
    VerifiedRegion (Countdown.output bDivRem bDivFlag bDivStep) :=
  VerifiedRegion.countdown bDivRem bDivFlag bDivStep bDivStepReg bDivProbe
    (fun s _ => by unfold bDivRem bDivStep; rfl) bDivBound

private theorem bDivLoop_eq (k n : ℕ) (vals : List ℕ) :
    (Countdown.output bDivRem bDivFlag bDivStep
      ((k * n, 0, n), (vals, List.replicate k 0))).2.2 =
      bucketDivSum k n vals := by
  by_cases hn0 : n = 0
  · subst hn0; simp [Countdown.output, bDivRem, Countdown.run, bucketDivSum]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hinv : ∀ (rem idx : ℕ) (out : List ℕ),
      idx + rem = k * n → out.length = k →
      (∀ j < k, out.getD j 0 =
        (List.range n).foldl (fun acc u =>
          if j * n + u < idx then acc + vals.getD (j * n + u) 0 else acc) 0) →
      (Countdown.run bDivFlag bDivStep rem ((rem, idx, n), (vals, out))).2.2 =
        bucketDivSum k n vals := by
    intro rem; induction rem with
    | zero =>
      intro idx out hsum hlen hout
      dsimp only [Countdown.run]
      have hidx : idx = k * n := by omega
      subst idx
      apply List.ext_getElem
      · simp [bucketDivSum, hlen]
      · intro j hj1 hj2
        have hj : j < k := by omega
        have h1 := hout j hj
        rw [List.getD_eq_getElem _ _ hj1] at h1
        simp only [bucketDivSum, List.getElem_map, List.getElem_range]
        rw [h1]
        have hcongr : ∀ t ≤ n,
            (List.range t).foldl (fun acc u =>
              if j * n + u < k * n then acc + vals.getD (j * n + u) 0 else acc) 0 =
            (List.range t).foldl (fun acc u => acc + vals.getD (j * n + u) 0) 0 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, iht (by omega)]
            have hlt : j * n + t < k * n := by
              have h1' : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n hj
              rw [Nat.add_mul, Nat.one_mul] at h1'; omega
            rw [if_pos hlt]
        exact hcongr n le_rfl
    | succ rem ih =>
      intro idx out hsum hlen hout
      simp only [Countdown.run, bDivFlag, ↓reduceIte, bDivStep, Nat.add_sub_cancel]
      apply ih (idx + 1) _ (by omega) (by simp [hlen])
      intro j hj
      have hdm : (idx / n) * n + idx % n = idx := by
        have := Nat.div_add_mod idx n; rw [Nat.mul_comm] at this; exact this
      have hmod : idx % n < n := Nat.mod_lt idx hn
      by_cases hjeq : idx / n = j
      · rw [hjeq, getD_set_self _ _ _ _ (by omega), hout j hj]
        have hadd : ∀ t ≤ n,
            (List.range t).foldl (fun acc u =>
              if j * n + u < idx + 1 then acc + vals.getD (j * n + u) 0 else acc) 0 =
            (List.range t).foldl (fun acc u =>
              if j * n + u < idx then acc + vals.getD (j * n + u) 0 else acc) 0 +
              if idx % n < t then vals.getD idx 0 else 0 := by
          intro t; induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, iht (by omega)]
            have hje : j * n + idx % n = idx := by rw [← hjeq]; exact hdm
            by_cases ht_eq : t = idx % n
            · subst ht_eq
              rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hje]
              omega
            · by_cases ht_lt : t < idx % n
              · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
                omega
              · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        simpa [hmod] using (hadd n le_rfl).symm
      · rw [getD_set_ne _ _ _ _ _ hjeq, hout j hj]
        have hne : ∀ u < n, j * n + u ≠ idx := by
          intro u hu he
          have hdiv := congrArg (· / n) he
          rw [Nat.mul_comm j, Nat.mul_add_div hn, Nat.div_eq_of_lt hu, Nat.add_zero] at hdiv
          exact hjeq hdiv.symm
        have hcongr : ∀ t ≤ n,
            (List.range t).foldl (fun acc u =>
              if j * n + u < idx then acc + vals.getD (j * n + u) 0 else acc) 0 =
            (List.range t).foldl (fun acc u =>
              if j * n + u < idx + 1 then acc + vals.getD (j * n + u) 0 else acc) 0 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
            intro ht
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              List.foldl_append, List.foldl_cons, List.foldl_nil, iht (by omega)]
            have hne' := hne t (by omega)
            by_cases hlt : j * n + t < idx
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
        exact hcongr n le_rfl
  exact hinv (k * n) 0 (List.replicate k 0) (by omega) List.length_replicate
    (fun j hj => by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
      symm
      have hz : ∀ t, (List.range t).foldl (fun acc u =>
          if j * n + u < 0 then acc + vals.getD (j * n + u) 0 else acc) 0 = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; simp
      exact hz n)

/-- Compiled `O(k * n + k + 1)` region computing `bucketDivSum k n vals`. -/
noncomputable def bucketDivSumRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => bucketDivSum z.1.1 z.1.2 z.2) :=
  ((verified_moving_action (fun z : (ℕ × ℕ) × List ℕ => (z.1.1, z)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ) × List ℕ) =>
        (((z.2.1.1 * z.2.1.2, 0, z.2.1.2), (z.2.2, z.1)) : BDivSt)))
    |>.thenDo bDivLoopReg
    |>.thenDo (verified_moving_action (fun s : BDivSt => s.2.2))).congr
      (fun z => bDivLoop_eq z.1.1 z.1.2 z.2)

theorem bucketDivSumRegion_cost (z : (ℕ × ℕ) × List ℕ) :
    bucketDivSumRegion.plan.cost z ≤ 3 * (z.1.1 * z.1.2) + 6 * z.1.1 + 10 := by
  dsimp only [bucketDivSumRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hloop : bDivLoopReg.plan.cost
      ((z.1.1 * z.1.2, 0, z.1.2), (z.2, List.replicate z.1.1 0)) ≤
      3 * (z.1.1 * z.1.2) + 1 :=
    countdown_charge_le_const_one bDivFlag bDivStep (z.1.1 * z.1.2) _
  change (((1 + (6 * z.1.1 + 5)) + 1) + bDivLoopReg.plan.cost _) + 1 ≤ _
  omega

/-! ## 4. Scatter Regions (`scatterIdxKeepRegion` & `scatterArrRegion`) -/

private abbrev ScIdxSt := (ℕ × ℕ) × (List ℕ × List ℕ)
private def scIdxRem (s : ScIdxSt) : ℕ := s.1.1
private def scIdxFlag (_s : ScIdxSt) : ℕ := 0

private def scIdxStep (s : ScIdxSt) : ScIdxSt :=
  let rem := s.1.1; let i := s.1.2; let keys := s.2.1; let out := s.2.2
  ((rem - 1, i + 1), (keys, out.set (keys.getD i 0) i))

private noncomputable def scIdxStepReg : VerifiedRegion scIdxStep := verified_action(scIdxStep)
private noncomputable def scIdxProbe : CheckedProbe (Countdown.more scIdxRem scIdxFlag) :=
  compile_checked_probe(Countdown.more scIdxRem scIdxFlag)

private def scIdxBound :
    IterationBound (Kernel.call scIdxStep scIdxStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h22.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hk, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr; have hiv := SizeOK.nat_iff.mp hi
    unfold scIdxStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk,
      SizeOK.rowSet (hout.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hi, hk, hout⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), hi.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hout.widen (by omega)⟩⟩

private instance : Growth scIdxRem := by unfold scIdxRem; infer_instance

private noncomputable def scIdxLoopReg :
    VerifiedRegion (Countdown.output scIdxRem scIdxFlag scIdxStep) :=
  VerifiedRegion.countdown scIdxRem scIdxFlag scIdxStep scIdxStepReg scIdxProbe
    (fun s _ => by unfold scIdxRem scIdxStep; rfl) scIdxBound

private theorem scIdxLoop_eq (n : ℕ) (keys : List ℕ) :
    let fin := Countdown.output scIdxRem scIdxFlag scIdxStep
      ((keys.length, 0), (keys, List.replicate n 0))
    fin.2.1 = keys ∧ fin.2.2 = qolVertIdxList n keys := by
  have hgen : ∀ (rem i : ℕ) (out : List ℕ),
      let res := Countdown.run scIdxFlag scIdxStep rem ((rem, i), (keys, out))
      res.2.1 = keys ∧
      res.2.2 = ((List.range rem).map (fun t => i + t)).foldl
        (fun arr j => arr.set (keys.getD j 0) j) out := by
    intro rem; induction rem with
    | zero => intro _ _; simp [Countdown.run]
    | succ rem ih =>
      intro i out
      simp only [Countdown.run, scIdxFlag, ↓reduceIte, scIdxStep, Nat.add_sub_cancel]
      have h := ih (i + 1) (out.set (keys.getD i 0) i)
      refine ⟨h.1, ?_⟩
      rw [h.2, List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.add_zero]
      congr 1; rw [List.map_map]; congr 1; funext t; dsimp only [Function.comp_apply]; omega
  have h := hgen keys.length 0 (List.replicate n 0)
  have hmap : (List.range keys.length).map (fun t => 0 + t) = List.range keys.length := by
    simp
  simpa [Countdown.output, scIdxRem, qolVertIdxList, hmap] using h

/-- Retaining `O(n + keys.length + 1)` region computing `qolVertIdxList n keys`. -/
noncomputable def scatterIdxKeepRegion :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, qolVertIdxList z.1 z.2)) :=
  ((verified_moving_action (fun z : ℕ × List ℕ => (z.1, z)))
    |>.thenDo (zerosRegion.first (ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ) =>
        ((((z.2.2.length, 0), (z.2.2, z.1)) : ScIdxSt), z.2.1)))
    |>.thenDo (scIdxLoopReg.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : ScIdxSt × ℕ => ((z.2, z.1.2.1), z.1.2.2)))).congr (fun z => by
      dsimp only
      have h := scIdxLoop_eq z.1 z.2
      exact Prod.ext (Prod.ext rfl h.1) h.2)

theorem scatterIdxKeepRegion_cost (z : ℕ × List ℕ) :
    scatterIdxKeepRegion.plan.cost z ≤ 6 * z.1 + 3 * z.2.length + 10 := by
  dsimp only [scatterIdxKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hloop : scIdxLoopReg.plan.cost ((z.2.length, 0), (z.2, List.replicate z.1 0)) ≤
      3 * z.2.length + 1 :=
    countdown_charge_le_const_one scIdxFlag scIdxStep z.2.length _
  change (((1 + (6 * z.1 + 5)) + 1) + scIdxLoopReg.plan.cost _) + 1 ≤ _
  omega

/-- Pure scatter of `vals[i]` into `out[keys[i]]` for `i < len`. -/
def scatterArr (n len : ℕ) (keys vals : List ℕ) : List ℕ :=
  (List.range len).foldl (fun arr i => arr.set (keys.getD i 0) (vals.getD i 0)) (List.replicate n 0)

private abbrev ScArrSt := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def scArrRem (s : ScArrSt) : ℕ := s.1.1
private def scArrFlag (_s : ScArrSt) : ℕ := 0

private def scArrStep (s : ScArrSt) : ScArrSt :=
  let rem := s.1.1; let i := s.1.2
  let keys := s.2.1; let vals := s.2.2.1; let out := s.2.2.2
  ((rem - 1, i + 1), (keys, vals, out.set (keys.getD i 0) (vals.getD i 0)))

private noncomputable def scArrStepReg : VerifiedRegion scArrStep := verified_action(scArrStep)
private noncomputable def scArrProbe : CheckedProbe (Countdown.more scArrRem scArrFlag) :=
  compile_checked_probe(Countdown.more scArrRem scArrFlag)

private def scArrBound :
    IterationBound (Kernel.call scArrStep scArrStepReg.plan.cost) where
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
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h12.widen (by omega), h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hk, hv, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr; have hiv := SizeOK.nat_iff.mp hi
    unfold scArrStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hv,
      SizeOK.rowSet hout (SizeOK.nat_iff.mpr (sizeOK_getD_lt hv hm _))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hr, hi, hk, hv, hout⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), hi.widen (by omega)⟩,
       SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega), hout.widen (by omega)⟩⟩⟩

private instance : Growth scArrRem := by unfold scArrRem; infer_instance

private noncomputable def scArrLoopReg :
    VerifiedRegion (Countdown.output scArrRem scArrFlag scArrStep) :=
  VerifiedRegion.countdown scArrRem scArrFlag scArrStep scArrStepReg scArrProbe
    (fun s _ => by unfold scArrRem scArrStep; rfl) scArrBound

private theorem scArrLoop_eq (n len : ℕ) (keys vals : List ℕ) :
    (Countdown.output scArrRem scArrFlag scArrStep
      ((len, 0), (keys, vals, List.replicate n 0))).2.2.2 =
      scatterArr n len keys vals := by
  have hgen : ∀ (rem i : ℕ) (out : List ℕ),
      (Countdown.run scArrFlag scArrStep rem ((rem, i), (keys, vals, out))).2.2.2 =
        ((List.range rem).map (fun t => i + t)).foldl
          (fun arr j => arr.set (keys.getD j 0) (vals.getD j 0)) out := by
    intro rem; induction rem with
    | zero => intro _ _; simp [Countdown.run]
    | succ rem ih =>
      intro i out
      simp only [Countdown.run, scArrFlag, ↓reduceIte, scArrStep, Nat.add_sub_cancel]
      rw [ih (i + 1) (out.set (keys.getD i 0) (vals.getD i 0)),
        List.range_succ_eq_map, List.map_cons, List.foldl_cons, Nat.add_zero]
      congr 1; rw [List.map_map]; congr 1; funext t; dsimp only [Function.comp_apply]; omega
  have hmap : (List.range len).map (fun t => 0 + t) = List.range len := by simp
  simpa [Countdown.output, scArrRem, scatterArr, hmap] using
    hgen len 0 (List.replicate n 0)

/-- Compiled `O(n + len + 1)` region computing `scatterArr n len keys vals`. -/
noncomputable def scatterArrRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      scatterArr z.1.1 z.1.2 z.2.1 z.2.2) :=
  ((verified_moving_action (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => (z.1.1, z)))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ)) =>
        (((z.2.1.2, 0), (z.2.2.1, z.2.2.2, z.1)) : ScArrSt)))
    |>.thenDo scArrLoopReg
    |>.thenDo (verified_moving_action (fun s : ScArrSt => s.2.2.2))).congr
      (fun z => scArrLoop_eq z.1.1 z.1.2 z.2.1 z.2.2)

theorem scatterArrRegion_cost (z : (ℕ × ℕ) × (List ℕ × List ℕ)) :
    scatterArrRegion.plan.cost z ≤ 6 * z.1.1 + 3 * z.1.2 + 10 := by
  dsimp only [scatterArrRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have hloop : scArrLoopReg.plan.cost ((z.1.2, 0), (z.2.1, z.2.2, List.replicate z.1.1 0)) ≤
      3 * z.1.2 + 1 :=
    countdown_charge_le_const_one scArrFlag scArrStep z.1.2 _
  change (((1 + (6 * z.1.1 + 5)) + 1) + scArrLoopReg.plan.cost _) + 1 ≤ _
  omega

/-! ## 5. Compiled `qolBuildPrepRegion` (`O(n + m + n * k + 1)`) -/

private def sumNatStep (c : ℕ × List ℕ) (acc i : ℕ) : ℕ := acc + c.2.getD i 0
private def sumNatWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth sumNatWork := by unfold sumNatWork; infer_instance

private noncomputable def sumNatFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (sumNatStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ℕ × List ℕ => c.1) sumNatStep,
    sumNatWork, foldPlan_cost (fun c : ℕ × List ℕ => c.1) sumNatStep)

private def maxNatStep (c : ℕ × List ℕ) (acc i : ℕ) : ℕ := qMax acc (c.2.getD i 0)
private def maxNatWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth maxNatWork := by unfold maxNatWork; infer_instance

private noncomputable def maxNatFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (maxNatStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ℕ × List ℕ => c.1) maxNatStep,
    maxNatWork, foldPlan_cost (fun c : ℕ × List ℕ => c.1) maxNatStep)

private theorem maxNatFold_eq (k : ℕ) (arr : List ℕ) :
    (List.range k).foldl (maxNatStep (k, arr)) 0 = rangeMax k (fun i => arr.getD i 0) := by
  unfold rangeMax
  exact congrArg (fun f => (List.range k).foldl f 0)
    (funext fun acc => funext fun i => qMax_eq _ _)

private def fMaxStep (c : ℕ × List (ℕ × ℕ)) (acc idx : ℕ) : ℕ :=
  let p := c.2.getD idx (0, 0)
  qMax acc (qAbsDiff p.1 p.2)

private def fMaxWork (z : (ℕ × List (ℕ × ℕ)) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth fMaxWork := by unfold fMaxWork; infer_instance

private noncomputable def fMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (z.1, (List.range z.1.1).foldl (fMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : ℕ × List (ℕ × ℕ) => c.1) fMaxStep,
    fMaxWork, foldPlan_cost (fun c : ℕ × List (ℕ × ℕ) => c.1) fMaxStep)

private theorem fMaxFold_eq (len : ℕ) (fP : List (ℕ × ℕ)) :
    (List.range len).foldl (fMaxStep (len, fP)) 0 =
      rangeMax len (fun idx => let p := fP.getD idx (0, 0); natAbsDiff p.1 p.2) := by
  unfold rangeMax
  exact congrArg (fun f => (List.range len).foldl f 0)
    (funext fun acc => funext fun idx => by unfold fMaxStep; rw [qMax_eq, qAbsDiff_eq])

/-- Pure scalar computation of `QOLPrepMeta` from `(x.1, mIn, nAct, hSum, cMax, fMax)`. -/
private def qolPrepMetaIR (xm : QOLMeta) (mIn nAct hSum cMax fMax : ℕ) : QOLPrepMeta :=
  let n := xm.1.1; let m := xm.1.2.1; let k := xm.1.2.2
  let Uc := xm.2.1.1; let Dπ := xm.2.1.2
  let σN := xm.2.2.1.1; let σD := xm.2.2.1.2.1
  let εN := xm.2.2.1.2.2.1; let εD := xm.2.2.1.2.2.2
  let κN := xm.2.2.2.1; let κD := xm.2.2.2.2.1; let Df := xm.2.2.2.2.2
  let cInf := (m + 1) * (cMax + 1)
  let qK := 2 * k * (2 * n + mIn)
  let Dw := Dπ * σN * εD * κN
  let Dℓ := 16 * n * εD * Uc * (hSum + 1)
  let wMax := 2 * (1 + σD + εN * κD)
  let K0 := qK * ((1 + fMax) * (1 + fMax)) * Dw * Dℓ
  let DMax := 4 * wMax * (cInf + 2)
  let boxM := qMax (4 * (1 + fMax)) (2 * (K0 + 1) * DMax + 2)
  let Ureq :=
    qMax (128 * εD)
      (qMax boxM
        (qMax (2 * cInf + 2)
          (qMax (2 * wMax + 2)
            (qMax (2 * wMax * (2 * cInf + 2))
              (qMax (K0 + 1) (fMax + 1))))))
  let qU := Dw * Dℓ * Df * (Ureq + 1)
  let qEps := εN * (qU / (4 * εD))
  let scDℓ := Dw * Df * (Ureq + 1)
  let scDw := Dℓ * Df * (Ureq + 1)
  let scDem := σN * εD * κN * Dℓ * (Ureq + 1)
  ((mIn, nAct, hSum), (cMax, fMax, Ureq), (Dw, Dℓ, qU, qEps), (boxM, scDℓ, scDw, scDem))

private theorem qolPrepMetaIR_eq (x : QOLFlat) (topo : SccTopoOut) (hcirc : List ℕ) :
    let actEdge := qolActEdges x.1.1.2.1 topo.2.2
    let hOut := qolHCircOutList x.1.1.1 x.1.1.2.1 x.2.1.1 hcirc
    let hSum := rangeSum x.1.1.2.1 (fun e => hcirc.getD e 0)
    let actVert := qolActVerts x.1.1.1 hOut
    let cMax := max (rangeMax x.1.1.1 (fun v => x.2.2.1.2.1.getD v 0))
      (rangeMax x.1.1.2.1 (fun e => x.2.2.1.2.2.getD e 0))
    let fMax := rangeMax (x.1.1.1 * x.1.1.2.2)
      (fun idx => let p := x.2.2.2.getD idx (0, 0); natAbsDiff p.1 p.2)
    qolPrepMetaIR x.1 actEdge.length actVert.length hSum cMax fMax =
      (qolBuildPrep x topo hcirc).1 := by
  unfold qolPrepMetaIR qolBuildPrep
  simp only [qMax_eq, sq]

private abbrev PrepIn := QOLFlat × (List ℕ × List ℕ)
private abbrev PrepS1 := QOLFlat × (List ℕ × List ℕ)
private abbrev PrepS2 := (QOLFlat × ℕ) × (List ℕ × List ℕ × List ℕ)
private abbrev PrepS3 := (QOLFlat × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private noncomputable def prepStage1Reg :
    VerifiedRegion (fun z : PrepIn =>
      (z.1, (qolActEdges z.1.1.1.2.1 z.2.1, z.2.2))) :=
  ((verified_moving_action (fun z : PrepIn => ((((0, z.1.1.1.2.1), z.2.1) : CmpIn), (z.1, z.2.2))))
    |>.thenDo (compactKeepRegion.first (QOLFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CmpIn × List ℕ) × (QOLFlat × List ℕ) => (z.2.1, (z.1.2, z.2.2))))).congr
      (fun z => by dsimp only; rw [compactList_zero])

private theorem prepStage1Reg_cost (z : PrepIn) :
    prepStage1Reg.plan.cost z ≤ 13 * z.1.1.1.2.1 + 20 := by
  dsimp only [prepStage1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hc := compactKeepRegion_cost ((0, z.1.1.1.2.1), z.2.1)
  dsimp only at hc
  change (1 + compactKeepRegion.plan.cost _) + 1 ≤ _
  omega

private noncomputable def prepStage2Reg :
    VerifiedRegion (fun z : PrepS1 =>
      let x := z.1; let actE := z.2.1; let hcirc := z.2.2
      ((x, rangeSum x.1.1.2.1 (fun e => hcirc.getD e 0)),
       (actE, hcirc, qolHCircOutList x.1.1.1 x.1.1.2.1 x.2.1.1 hcirc))) :=
  ((verified_moving_action
      (fun z : PrepS1 =>
        let x := z.1; let m := x.1.1.2.1; let n := x.1.1.1
        (((m, z.2.2), (0 : ℕ)), ((n, m), x.1, x.2.1.1, x.2.1.2, x.2.2, z.2.1))))
    |>.thenDo (sumNatFoldReg.first
      ((ℕ × ℕ) × QOLMeta × List ℕ × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          ((ℕ × ℕ) × QOLMeta × List ℕ × List ℕ ×
            ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × List ℕ) =>
        let hcirc := z.1.1.2; let hSum := z.1.2
        let nm := z.2.1; let xm := z.2.2.1; let tails := z.2.2.2.1
        let heads := z.2.2.2.2.1; let rest := z.2.2.2.2.2.1; let actE := z.2.2.2.2.2.2
        ((nm, (tails, hcirc)), (xm, heads, rest, hSum, actE))))
    |>.thenDo (bucketSumKeepRegion.first
      (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) ×
          (QOLMeta × List ℕ × ((List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)) × ℕ × List ℕ) =>
        let tails := z.1.1.2.1; let hcirc := z.1.1.2.2; let hOut := z.1.2
        let xm := z.2.1; let heads := z.2.2.1; let rest := z.2.2.2.1
        let hSum := z.2.2.2.2.1; let actE := z.2.2.2.2.2
        ((((xm, ((tails, heads), rest)) : QOLFlat), hSum), (actE, hcirc, hOut))))).congr
      (fun _ => rfl)

private theorem prepStage2Reg_cost (z : PrepS1) :
    prepStage2Reg.plan.cost z ≤ 6 * z.1.1.1.1 + 7 * z.1.1.1.2.1 + 18 := by
  dsimp only [prepStage2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hb := bucketSumKeepRegion_cost ((z.1.1.1.1, z.1.1.1.2.1), (z.1.2.1.1, z.2.2))
  dsimp only at hb
  change (((1 + (4 * z.1.1.1.2.1 + 3)) + 1) + bucketSumKeepRegion.plan.cost _) + 1 ≤ _
  omega

private noncomputable def prepStage3Reg :
    VerifiedRegion (fun z : PrepS2 =>
      let n := z.1.1.1.1.1
      let actV := qolActVerts n z.2.2.2
      (z.1, (z.2.1, actV, qolVertIdxList n actV, z.2.2.1, z.2.2.2))) :=
  ((verified_moving_action
      (fun z : PrepS2 => ((((1, z.1.1.1.1.1), z.2.2.2) : CmpIn), (z.1, z.2.1, z.2.2.1))))
    |>.thenDo (compactKeepRegion.first ((QOLFlat × ℕ) × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CmpIn × List ℕ) × ((QOLFlat × ℕ) × List ℕ × List ℕ) =>
        ((z.1.1.1.2, z.1.2), (z.2.1, z.2.2.1, z.2.2.2, z.1.1.2))))
    |>.thenDo (scatterIdxKeepRegion.first ((QOLFlat × ℕ) × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × List ℕ) × ((QOLFlat × ℕ) × List ℕ × List ℕ × List ℕ) =>
        (z.2.1, (z.2.2.1, z.1.1.2, z.1.2, z.2.2.2.1, z.2.2.2.2))))).congr (fun z => by
      dsimp only; rw [compactList_one])

private theorem prepStage3Reg_cost (z : PrepS2) :
    prepStage3Reg.plan.cost z ≤ 22 * z.1.1.1.1.1 + 30 := by
  dsimp only [prepStage3Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hc := compactKeepRegion_cost ((1, z.1.1.1.1.1), z.2.2.2)
  have hs := scatterIdxKeepRegion_cost (z.1.1.1.1.1, compactList 1 z.1.1.1.1.1 z.2.2.2)
  have hlen : (compactList 1 z.1.1.1.1.1 z.2.2.2).length ≤ z.1.1.1.1.1 := by
    unfold compactList; exact (List.length_filter_le _ _).trans (by simp)
  dsimp only at hc hs
  change (((1 + compactKeepRegion.plan.cost _) + 1) + scatterIdxKeepRegion.plan.cost _) + 1 ≤ _
  omega

private abbrev PrepArrs := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev PrepS4a := (QOLFlat × ℕ × ℕ) × PrepArrs
private abbrev PrepS4b := (QOLFlat × ℕ × ℕ) × PrepArrs

private noncomputable def prepStage4aReg :
    VerifiedRegion (fun z : PrepS3 =>
      let x := z.1.1
      let cMaxV := rangeMax x.1.1.1 (fun v => x.2.2.1.2.1.getD v 0)
      (((x, z.1.2, cMaxV), z.2) : PrepS4a)) :=
  ((verified_moving_action
      (fun z : PrepS3 =>
        let x := z.1.1
        (((x.1.1.1, x.2.2.1.2.1), (0 : ℕ)),
         (x.1, x.2.1, x.2.2.1.1, x.2.2.1.2.2, x.2.2.2, z.1.2, z.2))))
    |>.thenDo (maxNatFoldReg.first
      (QOLMeta × (List ℕ × List ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × PrepArrs))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (QOLMeta × (List ℕ × List ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × PrepArrs) =>
        let cV := z.1.1.2; let cMaxV := z.1.2
        let xm := z.2.1; let th := z.2.2.1; let piN := z.2.2.2.1
        let cE := z.2.2.2.2.1; let fP := z.2.2.2.2.2.1
        let hSum := z.2.2.2.2.2.2.1; let pArrs := z.2.2.2.2.2.2.2
        ((((xm, (th, (piN, cV, cE), fP)) : QOLFlat), hSum, cMaxV), pArrs)))).congr (fun z => by
      dsimp only; rw [maxNatFold_eq])

private theorem prepStage4aReg_cost (z : PrepS3) :
    prepStage4aReg.plan.cost z ≤ 4 * z.1.1.1.1.1 + 6 := by
  dsimp only [prepStage4aReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (4 * z.1.1.1.1.1 + 3)) + 1) ≤ _
  omega

private noncomputable def prepStage4bReg :
    VerifiedRegion (fun z : PrepS4a =>
      let x := z.1.1; let hSum := z.1.2.1; let cMaxV := z.1.2.2
      let cMaxE := rangeMax x.1.1.2.1 (fun e => x.2.2.1.2.2.getD e 0)
      (((x, hSum, max cMaxV cMaxE), z.2) : PrepS4b)) :=
  ((verified_moving_action
      (fun z : PrepS4a =>
        let x := z.1.1
        (((x.1.1.2.1, x.2.2.1.2.2), (0 : ℕ)),
         (x.1, x.2.1, x.2.2.1.1, x.2.2.1.2.1, x.2.2.2, z.1.2.1, z.1.2.2, z.2))))
    |>.thenDo (maxNatFoldReg.first
      (QOLMeta × (List ℕ × List ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ × PrepArrs))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (QOLMeta × (List ℕ × List ℕ) × List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ × PrepArrs) =>
        let cE := z.1.1.2; let cMaxE := z.1.2
        let xm := z.2.1; let th := z.2.2.1; let piN := z.2.2.2.1
        let cV := z.2.2.2.2.1; let fP := z.2.2.2.2.2.1
        let hSum := z.2.2.2.2.2.2.1; let cMaxV := z.2.2.2.2.2.2.2.1
        let pArrs := z.2.2.2.2.2.2.2.2
        ((((xm, (th, (piN, cV, cE), fP)) : QOLFlat), hSum, qMax cMaxV cMaxE), pArrs)))).congr
      (fun z => by dsimp only; rw [maxNatFold_eq, qMax_eq])

private theorem prepStage4bReg_cost (z : PrepS4a) :
    prepStage4bReg.plan.cost z ≤ 4 * z.1.1.1.1.2.1 + 6 := by
  dsimp only [prepStage4bReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (4 * z.1.1.1.1.2.1 + 3)) + 1) ≤ _
  omega

private abbrev PrepS4c := (QOLFlat × ℕ × ℕ × ℕ) × PrepArrs
private abbrev MetaIn := QOLMeta × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev MetaMid :=
  QOLMeta × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)

private def qolPrepMetaPart1 (u : MetaIn) : MetaMid :=
  let xm := u.1; let mIn := u.2.1; let nAct := u.2.2.1
  let hSum := u.2.2.2.1; let cMax := u.2.2.2.2.1; let fMax := u.2.2.2.2.2
  let n := xm.1.1; let m := xm.1.2.1; let k := xm.1.2.2
  let Uc := xm.2.1.1; let Dπ := xm.2.1.2
  let σN := xm.2.2.1.1; let σD := xm.2.2.1.2.1
  let εN := xm.2.2.1.2.2.1; let εD := xm.2.2.1.2.2.2
  let κN := xm.2.2.2.1; let κD := xm.2.2.2.2.1
  let cInf := (m + 1) * (cMax + 1)
  let qK := 2 * k * (2 * n + mIn)
  let Dw := Dπ * σN * εD * κN
  let Dℓ := 16 * n * εD * Uc * (hSum + 1)
  let wMax := 2 * (1 + σD + εN * κD)
  let K0 := qK * ((1 + fMax) * (1 + fMax)) * Dw * Dℓ
  let DMax := 4 * wMax * (cInf + 2)
  let boxM := qMax (4 * (1 + fMax)) (2 * (K0 + 1) * DMax + 2)
  (xm, (mIn, nAct, hSum), (cMax, fMax), (Dw, Dℓ, wMax, cInf, K0, DMax, boxM))

private def qolPrepMetaPart2 (u : MetaMid) : QOLPrepMeta :=
  let xm := u.1
  let mIn := u.2.1.1; let nAct := u.2.1.2.1; let hSum := u.2.1.2.2
  let cMax := u.2.2.1.1; let fMax := u.2.2.1.2
  let Dw := u.2.2.2.1; let Dℓ := u.2.2.2.2.1; let wMax := u.2.2.2.2.2.1
  let cInf := u.2.2.2.2.2.2.1; let K0 := u.2.2.2.2.2.2.2.1
  let boxM := u.2.2.2.2.2.2.2.2.2
  let σN := xm.2.2.1.1; let εN := xm.2.2.1.2.2.1; let εD := xm.2.2.1.2.2.2
  let κN := xm.2.2.2.1; let Df := xm.2.2.2.2.2
  let Ureq :=
    qMax (128 * εD)
      (qMax boxM
        (qMax (2 * cInf + 2)
          (qMax (2 * wMax + 2)
            (qMax (2 * wMax * (2 * cInf + 2))
              (qMax (K0 + 1) (fMax + 1))))))
  let qU := Dw * Dℓ * Df * (Ureq + 1)
  let qEps := εN * (qU / (4 * εD))
  let scDℓ := Dw * Df * (Ureq + 1)
  let scDw := Dℓ * Df * (Ureq + 1)
  let scDem := σN * εD * κN * Dℓ * (Ureq + 1)
  ((mIn, nAct, hSum), (cMax, fMax, Ureq), (Dw, Dℓ, qU, qEps), (boxM, scDℓ, scDw, scDem))

private noncomputable def qolPrepMetaReg :
    VerifiedRegion (fun u : MetaIn =>
      qolPrepMetaIR u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) :=
  ((verified_action(qolPrepMetaPart1))
    |>.thenDo (verified_action(qolPrepMetaPart2))).congr (fun _ => rfl)

private noncomputable def prepStage4cReg :
    VerifiedRegion (fun z : PrepS4b =>
      let x := z.1.1; let hSum := z.1.2.1; let cMax := z.1.2.2
      let fMax := rangeMax (x.1.1.1 * x.1.1.2.2)
        (fun idx => let p := x.2.2.2.getD idx (0, 0); natAbsDiff p.1 p.2)
      (((x, hSum, cMax, fMax), z.2) : PrepS4c)) :=
  ((verified_moving_action
      (fun z : PrepS4b =>
        let x := z.1.1
        (((x.1.1.1 * x.1.1.2.2, x.2.2.2), (0 : ℕ)),
         (x.1, x.2.1, x.2.2.1, z.1.2.2, z.1.2.1, z.2))))
    |>.thenDo (fMaxFoldReg.first
      (QOLMeta × (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × ℕ × ℕ × PrepArrs))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) ×
          (QOLMeta × (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × ℕ × ℕ × PrepArrs) =>
        let fP := z.1.1.2; let fMax := z.1.2
        let xm := z.2.1; let th := z.2.2.1; let pvc := z.2.2.2.1
        let cMax := z.2.2.2.2.1; let hSum := z.2.2.2.2.2.1; let pArrs := z.2.2.2.2.2.2
        ((((xm, (th, pvc, fP)) : QOLFlat), hSum, cMax, fMax), pArrs)))).congr (fun z => by
      dsimp only; rw [fMaxFold_eq])

private theorem prepStage4cReg_cost (z : PrepS4b) :
    prepStage4cReg.plan.cost z ≤ 4 * (z.1.1.1.1.1 * z.1.1.1.1.2.2) + 6 := by
  dsimp only [prepStage4cReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((1 + (4 * (z.1.1.1.1.1 * z.1.1.1.1.2.2) + 3)) + 1) ≤ _
  omega

private noncomputable def prepStage4dReg :
    VerifiedRegion (fun z : PrepS4c =>
      let x := z.1.1; let hSum := z.1.2.1; let cMax := z.1.2.2.1; let fMax := z.1.2.2.2
      let actE := z.2.1; let actV := z.2.2.1; let vIdx := z.2.2.2.1
      let hcirc := z.2.2.2.2.1; let hOut := z.2.2.2.2.2
      (x, ((qolPrepMetaIR x.1 actE.length actV.length hSum cMax fMax,
        ((actE, actV), (vIdx, hcirc, hOut))) : QOLPrep))) :=
  ((verified_moving_action
      (fun z : PrepS4c =>
        let x := z.1.1; let hSum := z.1.2.1; let cMax := z.1.2.2.1; let fMax := z.1.2.2.2
        (((x.1, z.2.1.length, z.2.2.1.length, hSum, cMax, fMax) : MetaIn), (x, z.2))))
    |>.thenDo (qolPrepMetaReg.first (QOLFlat × PrepArrs))
    |>.thenDo (verified_moving_action
      (fun z : QOLPrepMeta × (QOLFlat × PrepArrs) =>
        let pA := z.2.2
        (z.2.1, ((z.1, ((pA.1, pA.2.1), (pA.2.2.1, pA.2.2.2.1, pA.2.2.2.2))) : QOLPrep))))).congr
      (fun _ => rfl)

private theorem prepStage4dReg_cost (z : PrepS4c) :
    prepStage4dReg.plan.cost z ≤ 6 := by
  dsimp only [prepStage4dReg, qolPrepMetaReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  omega

/-- Compiled `O(n + m + n * k + 1)` region building `qolBuildPrep` from `(x, intraMask, hcirc)`. -/
noncomputable def qolBuildPrepRegion :
    VerifiedRegion (fun z : PrepIn => (z.1, qolBuildPrep z.1 (0, ([], z.2.1)) z.2.2)) :=
  (prepStage1Reg
    |>.thenDo prepStage2Reg
    |>.thenDo prepStage3Reg
    |>.thenDo prepStage4aReg
    |>.thenDo prepStage4bReg
    |>.thenDo prepStage4cReg
    |>.thenDo prepStage4dReg).congr (fun z => by
      dsimp only
      refine Prod.ext rfl ?_
      have hmeta := qolPrepMetaIR_eq z.1 (0, ([], z.2.1)) z.2.2
      dsimp only at hmeta
      exact Prod.ext hmeta rfl)

theorem qolBuildPrepRegion_cost (z : PrepIn) :
    qolBuildPrepRegion.plan.cost z ≤
      32 * z.1.1.1.1 + 24 * z.1.1.1.2.1 + 4 * (z.1.1.1.1 * z.1.1.1.2.2) + 104 := by
  dsimp only [qolBuildPrepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  set s1 := (z.1, (qolActEdges z.1.1.1.2.1 z.2.1, z.2.2))
  set hOut := qolHCircOutList z.1.1.1.1 z.1.1.1.2.1 z.1.2.1.1 z.2.2
  set hSum := rangeSum z.1.1.1.2.1 (fun e => z.2.2.getD e 0)
  set s2 := ((z.1, hSum), (qolActEdges z.1.1.1.2.1 z.2.1, z.2.2, hOut))
  set pArrs : PrepArrs :=
    (qolActEdges z.1.1.1.2.1 z.2.1, qolActVerts z.1.1.1.1 hOut,
     qolVertIdxList z.1.1.1.1 (qolActVerts z.1.1.1.1 hOut), z.2.2, hOut)
  set s3 : PrepS3 := ((z.1, hSum), pArrs)
  set cMaxV := rangeMax z.1.1.1.1 (fun v => z.1.2.2.1.2.1.getD v 0)
  set cMaxE := rangeMax z.1.1.1.2.1 (fun e => z.1.2.2.1.2.2.getD e 0)
  set fMax := rangeMax (z.1.1.1.1 * z.1.1.1.2.2)
    (fun idx => let p := z.1.2.2.2.getD idx (0, 0); natAbsDiff p.1 p.2)
  set s4a : PrepS4a := ((z.1, hSum, cMaxV), pArrs)
  set s4b : PrepS4b := ((z.1, hSum, max cMaxV cMaxE), pArrs)
  set s4c : PrepS4c := ((z.1, hSum, max cMaxV cMaxE, fMax), pArrs)
  have h1 := prepStage1Reg_cost z
  have h2 := prepStage2Reg_cost s1
  have h3 := prepStage3Reg_cost s2
  have h4a := prepStage4aReg_cost s3
  have h4b := prepStage4bReg_cost s4a
  have h4c := prepStage4cReg_cost s4b
  have h4d := prepStage4dReg_cost s4c
  dsimp only [s1, s2, s3, s4a, s4b, s4c] at h1 h2 h3 h4a h4b h4c h4d ⊢
  omega

/-! ## 6. Compiled Modular Stream Emitter (`qolEmitSqStreamKeepRegion`) -/

private theorem concatNat_eq_append (a b : List ℕ) :
    BlockFlow.Word.Setup.Matrix.concatNat ((a.length, b.length), a, b) = a ++ b := by
  unfold BlockFlow.Word.Setup.Matrix.concatNat BlockFlow.Word.Setup.Matrix.concatNatEntry
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, Coordinates.read]
    by_cases h : i < a.length
    · rw [if_pos h, List.getElem_append_left h, List.getElem?_eq_getElem h, Option.getD_some]
    · rw [if_neg h, List.getElem_append_right (by omega)]
      have hlt : i - a.length < b.length := by simp at hi1; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]

private noncomputable def appendNatReg :
    VerifiedRegion (fun z : List ℕ × List ℕ => z.1 ++ z.2) :=
  ((verified_moving_action (fun z : List ℕ × List ℕ => ((z.1.length, z.2.length), z)))
    |>.thenDo BlockFlow.Word.Setup.Matrix.concatNatRegion
    |>.thenDo (verified_moving_action
      (fun z : BlockFlow.Word.Setup.Matrix.ConcatNatIn × List ℕ => z.2))).congr
    (fun z => concatNat_eq_append z.1 z.2)

private theorem appendNatReg_cost (z : List ℕ × List ℕ) :
    appendNatReg.plan.cost z ≤ 3 * (z.1.length + z.2.length) + 6 := by
  dsimp only [appendNatReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
  change ((1 + (3 * (z.1.length + z.2.length) + 4)) + 1) ≤ _
  omega

private abbrev EmZ := QOLFlat × QOLPrep

private def emQK (z : EmZ) : ℕ := 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1)
private def emQM (z : EmZ) : ℕ := 2 * emQK z + 3 + z.2.1.1.2.1
private def emQJ (z : EmZ) : ℕ := 2 * emQK z + 1
private def emQN (z : EmZ) : ℕ :=
  let n := z.1.1.1.1; let k := z.1.1.1.2.2
  let mIn := z.2.1.1.1; let nAct := z.2.1.1.2.1
  k * (n + 1) + (2 * nAct + 4) + (2 * k * n - 1) + mIn * (2 * k - 1) + n * (2 * k - 1)

-- Segment 0: 9-word header
private def emHdrWord (z : EmZ) (idx : ℕ) : ℕ :=
  if idx = 0 then 7
  else if idx = 1 then 1
  else if idx = 2 then 5
  else if idx = 3 then emQN z
  else if idx = 4 then emQM z
  else if idx = 5 then z.2.1.2.2.1.2.2.1
  else if idx = 6 then z.2.1.2.2.1.2.2.2
  else if idx = 7 then 1
  else emQM z

private def emHdrWork (_z : EmZ) : ℕ := 3 * 9 + 4
private instance : Growth emHdrWork := by unfold emHdrWork; infer_instance

private noncomputable def emHdrKeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range 9).map (emHdrWord z))) :=
  verified_bounded(Algorithm.fillRows (fun _ : EmZ => 9) emHdrWord,
    emHdrWork, fill_cost (fun _ : EmZ => 9) emHdrWord)

-- Arc endpoints split into 3 tiny contiguous sub-arrays:
-- `[0 .. qK)`, `[qK .. 2*qK)`, `[2*qK .. qM)` (2 words per arc: tail then head)
private def arcEnd1Word (z : EmZ) (i : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let k := x.1.1.2.2
  let tails := x.2.1.1; let heads := x.2.1.2
  let mIn := p.1.1.1; let actE := p.2.1.1
  let nPi := 2 * k * n; let nEd := 2 * k * mIn
  let a := i / 2; let isH := i % 2
  if a < nPi then
    let q := a / 2; let dir := a % 2; let j := q / n; let v := q % n
    let vh := j * (n + 1) + v; let rh := j * (n + 1) + n
    if isH = 1 then (if dir = 0 then rh else vh) else (if dir = 0 then vh else rh)
  else if a < nPi + nEd then
    let off := a - nPi; let q := off / 2; let dir := off % 2
    let j := q / mIn; let idx := q % mIn; let e := actE.getD idx 0
    let hu := j * (n + 1) + tails.getD e 0; let hv := j * (n + 1) + heads.getD e 0
    if isH = 1 then (if dir = 0 then hv else hu) else (if dir = 0 then hu else hv)
  else
    let off := a - (nPi + nEd); let q := off / 2; let dir := off % 2
    let j := q / n; let v := q % n
    let vh := j * (n + 1) + v; let rh := j * (n + 1) + n
    if isH = 1 then (if dir = 0 then rh else vh) else (if dir = 0 then vh else rh)

private def arcEnd2Word (z : EmZ) (i : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let k := x.1.1.2.2
  let tails := x.2.1.1; let heads := x.2.1.2
  let mIn := p.1.1.1; let nAct := p.1.1.2.1
  let actE := p.2.1.1; let vIdx := p.2.2.1
  let nPi := 2 * k * n; let nEd := 2 * k * mIn
  let nVH := k * (n + 1); let vFix0 := nVH + (2 * nAct + 4)
  let vEd0 := vFix0 + (nPi - 1); let vD0 := vEd0 + mIn * (2 * k - 1)
  let b := i / 2; let isH := i % 2
  if b < nPi then
    if isH = 1 then (if b + 1 = nPi then nVH + 1 else vFix0 + b)
    else (if b = 0 then nVH else vFix0 + (b - 1))
  else if b < nPi + nEd then
    let off := b - nPi; let q := off / 2; let dir := off % 2
    let j := q / mIn; let idx := q % mIn; let s := 2 * j + dir
    let e := actE.getD idx 0
    if isH = 1 then
      if s + 1 = 2 * k then nVH + 4 + 2 * vIdx.getD (heads.getD e 0) 0
      else vEd0 + idx * (2 * k - 1) + s
    else
      if s = 0 then nVH + 4 + 2 * vIdx.getD (tails.getD e 0) 0 + 1
      else vEd0 + idx * (2 * k - 1) + (s - 1)
  else
    let off := b - (nPi + nEd); let q := off / 2; let dir := off % 2
    let j := q / n; let v0 := q % n; let s := 2 * j + dir
    if isH = 1 then (if s + 1 = 2 * k then nVH + 3 else vD0 + v0 * (2 * k - 1) + s)
    else (if s = 0 then nVH + 2 else vD0 + v0 * (2 * k - 1) + (s - 1))

private def arcEnd3Word (z : EmZ) (i : ℕ) : ℕ :=
  let nVH := z.1.1.1.2.2 * (z.1.1.1.1 + 1)
  let r := i / 2; let isH := i % 2
  if r = 0 then (if isH = 1 then nVH else nVH + 1)
  else if r = 1 then (if isH = 1 then nVH + 3 else nVH + 2)
  else if r = 2 then (if isH = 1 then nVH + 2 else nVH + 3)
  else
    let j := r - 3
    if isH = 1 then nVH + 4 + 2 * j + 1 else nVH + 4 + 2 * j

private def arcEnd12Work (z : EmZ) : ℕ := 3 * (2 * emQK z) + 4
private def arcEnd3Work (z : EmZ) : ℕ := 3 * (2 * (3 + z.2.1.1.2.1)) + 4
private instance : Growth arcEnd12Work := by unfold arcEnd12Work emQK; infer_instance
private instance : Growth arcEnd3Work := by unfold arcEnd3Work; infer_instance

private noncomputable def arcEnd1KeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (2 * emQK z)).map (arcEnd1Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 2 * emQK z) arcEnd1Word,
    arcEnd12Work, fill_cost (fun z : EmZ => 2 * emQK z) arcEnd1Word)

private noncomputable def arcEnd2KeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (2 * emQK z)).map (arcEnd2Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 2 * emQK z) arcEnd2Word,
    arcEnd12Work, fill_cost (fun z : EmZ => 2 * emQK z) arcEnd2Word)

private noncomputable def arcEnd3KeepReg :
    VerifiedRegion (fun z : EmZ =>
      (z, (List.range (2 * (3 + z.2.1.1.2.1))).map (arcEnd3Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 2 * (3 + z.2.1.1.2.1)) arcEnd3Word,
    arcEnd3Work, fill_cost (fun z : EmZ => 2 * (3 + z.2.1.1.2.1)) arcEnd3Word)

private def allArcEnds (z : EmZ) : List ℕ :=
  ((List.range (2 * emQK z)).map (arcEnd1Word z) ++
   (List.range (2 * emQK z)).map (arcEnd2Word z)) ++
  (List.range (2 * (3 + z.2.1.1.2.1))).map (arcEnd3Word z)

private noncomputable def emArcEndsKeepReg :
    VerifiedRegion (fun z : EmZ => (z, allArcEnds z)) :=
  (arcEnd1KeepReg
    |>.thenDo (arcEnd2KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action
      (fun u : List ℕ × EmZ => (u.2, u.1)))
    |>.thenDo (arcEnd3KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action
      (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emArcEndsKeepReg_cost (z : EmZ) :
    emArcEndsKeepReg.plan.cost z ≤ 24 * emQM z + 40 := by
  dsimp only [emArcEndsKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := appendNatReg_cost
    ((List.range (2 * emQK z)).map (arcEnd1Word z),
     (List.range (2 * emQK z)).map (arcEnd2Word z))
  have h2 := appendNatReg_cost
    ((List.range (2 * emQK z)).map (arcEnd1Word z) ++
     (List.range (2 * emQK z)).map (arcEnd2Word z),
     (List.range (2 * (3 + z.2.1.1.2.1))).map (arcEnd3Word z))
  simp only [List.length_append, List.length_map, List.length_range] at h1 h2
  change (((((((((3 * (2 * emQK z) + 4) + (3 * (2 * emQK z) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) + (3 * (2 * (3 + z.2.1.1.2.1)) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  have hqM : emQM z = 2 * emQK z + 3 + z.2.1.1.2.1 := rfl
  omega

-- Arc bounds split into 3 tiny contiguous sub-arrays (3 words per arc: lo, hi, start):
private def arcBnd1Word (z : EmZ) (i : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let k := x.1.1.2.2
  let piNum := x.2.2.1.1; let fP := x.2.2.2
  let qU := p.1.2.2.1.2.2.1; let boxM := p.1.2.2.2.1; let scDem := p.1.2.2.2.2.2.2
  let nPi := 2 * k * n
  let a := i / 3; let w := i % 3
  if w = 0 then 0
  else if w = 1 then boxM * qU
  else if a < nPi then
    let q := a / 2; let dir := a % 2; let j := q / n; let v := q % n
    let fp := fP.getD (v * k + j) (0, 0)
    let pfPos := if fp.2 ≤ fp.1 then piNum.getD v 0 * (fp.1 - fp.2) * scDem else 0
    let pfNeg := if fp.1 ≤ fp.2 then piNum.getD v 0 * (fp.2 - fp.1) * scDem else 0
    qU + (if dir = 0 then pfPos else pfNeg)
  else qU

private def arcBnd2Word (z : EmZ) (i : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let m := x.1.1.2.1; let k := x.1.1.2.2; let Uc := x.1.2.1.1
  let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
  let cE := x.2.2.1.2.2; let mIn := p.1.1.1; let hSum := p.1.1.2.2
  let cMax := p.1.2.1.1; let Dℓ := p.1.2.2.1.2.1; let scDℓ := p.1.2.2.2.2.1
  let actE := p.2.1.1; let hCirc := p.2.2.2.1
  let nPi := 2 * k * n; let nEd := 2 * k * mIn
  let cInf := (m + 1) * (cMax + 1)
  let b := i / 3; let w := i % 3
  if b < nPi then
    (if w = 0 then Dℓ
     else if w = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
     else Dℓ + 2 * n * εN * Uc * (hSum + 1)) * scDℓ
  else if b < nPi + nEd then
    let e := actE.getD (((b - nPi) / 2) % mIn) 0
    let cRaw := cE.getD e 0
    let cFin := if cRaw = 0 then cInf else cRaw
    (if w = 0 then 2 * n * εN * hCirc.getD e 0
     else if w = 1 then 2 * n * (8 * εD + εN) * (hSum + 1) * cFin
     else 8 * n * εD * hCirc.getD e 0) * scDℓ
  else
    let dLo := 2 * εN * Uc * (hSum + 1)
    (if w = 0 then dLo
     else if w = 1 then Dℓ + dLo
     else 8 * εD * Uc * (hSum + 1) + dLo) * scDℓ

private def arcBnd3Word (z : EmZ) (i : ℕ) : ℕ :=
  let x := z.1; let p := z.2
  let n := x.1.1.1; let m := x.1.1.2.1; let Uc := x.1.2.1.1
  let εN := x.1.2.2.1.2.2.1; let εD := x.1.2.2.1.2.2.2
  let cV := x.2.2.1.2.1; let hSum := p.1.1.2.2; let cMax := p.1.2.1.1
  let Dℓ := p.1.2.2.1.2.1; let scDℓ := p.1.2.2.2.2.1
  let actV := p.2.1.2; let hOut := p.2.2.2.2
  let cInf := (m + 1) * (cMax + 1)
  let r := i / 3; let w := i % 3
  if r = 0 then
    (if w = 0 then Dℓ
     else if w = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
     else Dℓ + 2 * n * εN * Uc * (hSum + 1)) * scDℓ
  else if r = 1 then
    let sLo := 2 * n * εN * Uc * (hSum + 1)
    (if w = 0 then sLo
     else if w = 1 then Dℓ + sLo
     else 8 * n * εD * Uc * (hSum + 1) + n * εN * Uc * (hSum + 1)) * scDℓ
  else if r = 2 then
    (if w = 0 then Dℓ + 2 * n * εN * Uc * (hSum + 1)
     else if w = 1 then Dℓ + 4 * n * εN * Uc * (hSum + 1)
     else Dℓ + 3 * n * εN * Uc * (hSum + 1)) * scDℓ
  else
    let v := actV.getD (r - 3) 0
    let cRaw := cV.getD v 0
    let cFin := if cRaw = 0 then cInf else cRaw
    (if w = 0 then 2 * n * εN * hOut.getD v 0
     else if w = 1 then 2 * n * (8 * εD + εN) * (hSum + 1) * cFin
     else 8 * n * εD * hOut.getD v 0) * scDℓ

private def arcBnd12Work (z : EmZ) : ℕ := 3 * (3 * emQK z) + 4
private def arcBnd3Work (z : EmZ) : ℕ := 3 * (3 * (3 + z.2.1.1.2.1)) + 4
private instance : Growth arcBnd12Work := by unfold arcBnd12Work emQK; infer_instance
private instance : Growth arcBnd3Work := by unfold arcBnd3Work; infer_instance

private noncomputable def arcBnd1KeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (3 * emQK z)).map (arcBnd1Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 3 * emQK z) arcBnd1Word,
    arcBnd12Work, fill_cost (fun z : EmZ => 3 * emQK z) arcBnd1Word)

private noncomputable def arcBnd2KeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (3 * emQK z)).map (arcBnd2Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 3 * emQK z) arcBnd2Word,
    arcBnd12Work, fill_cost (fun z : EmZ => 3 * emQK z) arcBnd2Word)

private noncomputable def arcBnd3KeepReg :
    VerifiedRegion (fun z : EmZ =>
      (z, (List.range (3 * (3 + z.2.1.1.2.1))).map (arcBnd3Word z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 3 * (3 + z.2.1.1.2.1)) arcBnd3Word,
    arcBnd3Work, fill_cost (fun z : EmZ => 3 * (3 + z.2.1.1.2.1)) arcBnd3Word)

private def allArcBnds (z : EmZ) : List ℕ :=
  ((List.range (3 * emQK z)).map (arcBnd1Word z) ++
   (List.range (3 * emQK z)).map (arcBnd2Word z)) ++
  (List.range (3 * (3 + z.2.1.1.2.1))).map (arcBnd3Word z)

private noncomputable def emArcBndsKeepReg :
    VerifiedRegion (fun z : EmZ => (z, allArcBnds z)) :=
  (arcBnd1KeepReg
    |>.thenDo (arcBnd2KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action
      (fun u : List ℕ × EmZ => (u.2, u.1)))
    |>.thenDo (arcBnd3KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action
      (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emArcBndsKeepReg_cost (z : EmZ) :
    emArcBndsKeepReg.plan.cost z ≤ 36 * emQM z + 40 := by
  dsimp only [emArcBndsKeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := appendNatReg_cost
    ((List.range (3 * emQK z)).map (arcBnd1Word z),
     (List.range (3 * emQK z)).map (arcBnd2Word z))
  have h2 := appendNatReg_cost
    ((List.range (3 * emQK z)).map (arcBnd1Word z) ++
     (List.range (3 * emQK z)).map (arcBnd2Word z),
     (List.range (3 * (3 + z.2.1.1.2.1))).map (arcBnd3Word z))
  simp only [List.length_append, List.length_map, List.length_range] at h1 h2
  change (((((((((3 * (3 * emQK z) + 4) + (3 * (3 * emQK z) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) + (3 * (3 * (3 + z.2.1.1.2.1)) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  have hqM : emQM z = 2 * emQK z + 3 + z.2.1.1.2.1 := rfl
  omega

-- Interleave `allArcEnds` and `allArcBnds` into the `9 * emQM z` edge words:
private abbrev EdgeIntIn := ℕ × List ℕ × List ℕ

private def edgeIntWord (c : EdgeIntIn) (off : ℕ) : ℕ :=
  let a := off / 9; let r := off % 9
  if r = 0 then 8
  else if r = 1 then c.2.1.getD (2 * a) 0
  else if r = 2 then c.2.1.getD (2 * a + 1) 0
  else if r = 3 then c.2.2.getD (3 * a) 0
  else if r = 5 then c.2.2.getD (3 * a + 1) 0
  else if r = 7 then c.2.2.getD (3 * a + 2) 0
  else 0

private def edgeIntWork (c : EdgeIntIn) : ℕ := 3 * (9 * c.1) + 4
private instance : Growth edgeIntWork := by unfold edgeIntWork; infer_instance

private noncomputable def edgeIntReg :
    VerifiedRegion (fun c : EdgeIntIn => (List.range (9 * c.1)).map (edgeIntWord c)) :=
  ((verified_bounded(Algorithm.fillRows (fun c : EdgeIntIn => 9 * c.1) edgeIntWord,
      edgeIntWork, fill_cost (fun c : EdgeIntIn => 9 * c.1) edgeIntWord))
    |>.thenDo (verified_moving_action (fun u : EdgeIntIn × List ℕ => u.2))).congr (fun _ => rfl)

private def emEdgeSeg (z : EmZ) : List ℕ :=
  (List.range (9 * emQM z)).map (edgeIntWord (emQM z, allArcEnds z, allArcBnds z))

private noncomputable def emEdgeSegKeepReg :
    VerifiedRegion (fun z : EmZ => (z, emEdgeSeg z)) :=
  (emArcEndsKeepReg
    |>.thenDo (emArcBndsKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => (((emQM u.1.1, u.2, u.1.2) : EdgeIntIn), u.1.1)))
    |>.thenDo (edgeIntReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emEdgeSegKeepReg_cost (z : EmZ) :
    emEdgeSegKeepReg.plan.cost z ≤ 87 * emQM z + 90 := by
  dsimp only [emEdgeSegKeepReg, edgeIntReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 := emArcEndsKeepReg_cost z
  have h2 := emArcBndsKeepReg_cost z
  change ((((emArcEndsKeepReg.plan.cost z + emArcBndsKeepReg.plan.cost z) + 1) +
    ((3 * (9 * emQM z) + 4) + 1)) + 1) ≤ _
  omega

-- Segment 0+1: header ++ edge segment
private noncomputable def emSeg01KeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range 9).map (emHdrWord z) ++ emEdgeSeg z)) :=
  (emHdrKeepReg
    |>.thenDo (emEdgeSegKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emSeg01KeepReg_cost (z : EmZ) :
    emSeg01KeepReg.plan.cost z ≤ 114 * emQM z + 160 := by
  dsimp only [emSeg01KeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have he := emEdgeSegKeepReg_cost z
  have ha := appendNatReg_cost ((List.range 9).map (emHdrWord z), emEdgeSeg z)
  have hlen1 : (emEdgeSeg z).length = 9 * emQM z := by simp [emEdgeSeg]
  have hlen0 : ((List.range 9).map (emHdrWord z)).length = 9 := by simp
  dsimp only at ha; rw [hlen0, hlen1] at ha
  change ((((3 * 9 + 4 + emEdgeSegKeepReg.plan.cost z) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  omega

-- Segment 2: vertex demand words (`1 + 3 * qN`)
private def emVertWord (z : EmZ) (i : ℕ) : ℕ :=
  if i = 0 then emQN z
  else
    let x := z.1; let p := z.2
    let n := x.1.1.1; let k := x.1.1.2.2
    let piNum := x.2.2.1.1; let fP := x.2.2.2; let scDem := p.1.2.2.2.2.2.2
    let off := i - 1; let w := off / 3; let r := off % 3
    if r = 0 then 2
    else if w < k * (n + 1) then
      let j := w / (n + 1); let v := w % (n + 1)
      if v < n then
        let fp := fP.getD (v * k + j) (0, 0)
        if r = 1 then (if fp.1 ≤ fp.2 then piNum.getD v 0 * (fp.2 - fp.1) * scDem else 0)
        else (if fp.2 < fp.1 then piNum.getD v 0 * (fp.1 - fp.2) * scDem else 0)
      else 0
    else 0

-- Segment 3: 5-word meta + group words (`5 + 3 * qM`)
private def emGrpWord (z : EmZ) (i : ℕ) : ℕ :=
  let qK := emQK z; let qM := emQM z; let qJ := emQJ z
  if i < 5 then
    if i = 0 then 1
    else if i = 1 then 2
    else if i = 2 then qJ
    else if i = 3 then qK
    else qM
  else
    let off := i - 5; let a := off / 3; let r := off % 3
    if r = 0 then 2
    else if r = 1 then (if a < 2 * qK then a else 2 * qK)
    else
      if a < qK then z.2.1.2.2.1.2.2.1
      else if a < 2 * qK then qolFlatTwoWDw z.1 z.2.1.1.1 (a - qK) * z.2.1.2.2.2.2.2.1
      else 1

private def emVertWork (z : EmZ) : ℕ := 3 * (1 + 3 * emQN z) + 4
private def emGrpWork (z : EmZ) : ℕ := 3 * (5 + 3 * emQM z) + 4
private instance : Growth emVertWork := by unfold emVertWork emQN; infer_instance
private instance : Growth emGrpWork := by unfold emGrpWork emQM emQK; infer_instance

private noncomputable def emVertKeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (1 + 3 * emQN z)).map (emVertWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 1 + 3 * emQN z) emVertWord,
    emVertWork, fill_cost (fun z : EmZ => 1 + 3 * emQN z) emVertWord)

private noncomputable def emGrpKeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (5 + 3 * emQM z)).map (emGrpWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 5 + 3 * emQM z) emGrpWord,
    emGrpWork, fill_cost (fun z : EmZ => 5 + 3 * emQM z) emGrpWord)

private noncomputable def emSeg23KeepReg :
    VerifiedRegion (fun z : EmZ =>
      (z, (List.range (1 + 3 * emQN z)).map (emVertWord z) ++
          (List.range (5 + 3 * emQM z)).map (emGrpWord z))) :=
  (emVertKeepReg
    |>.thenDo (emGrpKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emSeg23KeepReg_cost (z : EmZ) :
    emSeg23KeepReg.plan.cost z ≤ 18 * emQN z + 18 * emQM z + 55 := by
  dsimp only [emSeg23KeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have ha := appendNatReg_cost
    ((List.range (1 + 3 * emQN z)).map (emVertWord z),
     (List.range (5 + 3 * emQM z)).map (emGrpWord z))
  simp only [List.length_map, List.length_range] at ha
  change ((((3 * (1 + 3 * emQN z) + 4 + (3 * (5 + 3 * emQM z) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  omega

-- Segment 4: block-group words (`1 + 2 * qJ`)
private def emBlWord (z : EmZ) (i : ℕ) : ℕ :=
  let qK := emQK z; let qJ := emQJ z
  if i = 0 then qJ
  else
    let off := i - 1; let j := off / 2; let r := off % 2
    if r = 0 then 1
    else if j < qK then j
    else if j < 2 * qK then j - qK
    else 0

-- Segment 5: block-pair words (`1 + 4 * qK`)
private def emBpWord (z : EmZ) (i : ℕ) : ℕ :=
  let qK := emQK z
  if i = 0 then qK
  else
    let off := i - 1; let b := off / 4; let r := off % 4
    if r = 0 then 3
    else if r = 1 then b
    else if r = 2 then qK + b
    else qolFlatTwoWDw z.1 z.2.1.1.1 b * qolFlatBlockLoDℓ z.1 z.2 b *
      (z.1.1.2.2.2.2.2 * (z.2.1.2.1.2.2 + 1))

private def emBlWork (z : EmZ) : ℕ := 3 * (1 + 2 * emQJ z) + 4
private def emBpWork (z : EmZ) : ℕ := 3 * (1 + 4 * emQK z) + 4
private instance : Growth emBlWork := by unfold emBlWork emQJ emQK; infer_instance
private instance : Growth emBpWork := by unfold emBpWork emQK; infer_instance

private noncomputable def emBlKeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (1 + 2 * emQJ z)).map (emBlWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 1 + 2 * emQJ z) emBlWord,
    emBlWork, fill_cost (fun z : EmZ => 1 + 2 * emQJ z) emBlWord)

private noncomputable def emBpKeepReg :
    VerifiedRegion (fun z : EmZ => (z, (List.range (1 + 4 * emQK z)).map (emBpWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EmZ => 1 + 4 * emQK z) emBpWord,
    emBpWork, fill_cost (fun z : EmZ => 1 + 4 * emQK z) emBpWord)

private noncomputable def emSeg45KeepReg :
    VerifiedRegion (fun z : EmZ =>
      (z, (List.range (1 + 2 * emQJ z)).map (emBlWord z) ++
          (List.range (1 + 4 * emQK z)).map (emBpWord z))) :=
  (emBlKeepReg
    |>.thenDo (emBpKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun _ => rfl)

private theorem emSeg45KeepReg_cost (z : EmZ) :
    emSeg45KeepReg.plan.cost z ≤ 12 * emQJ z + 24 * emQK z + 30 := by
  dsimp only [emSeg45KeepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have ha := appendNatReg_cost
    ((List.range (1 + 2 * emQJ z)).map (emBlWord z),
     (List.range (1 + 4 * emQK z)).map (emBpWord z))
  simp only [List.length_map, List.length_range] at ha
  change ((((3 * (1 + 2 * emQJ z) + 4 + (3 * (1 + 4 * emQK z) + 4)) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  omega

private theorem allArcEnds_getD (z : EmZ) (a : ℕ) (ha : a < emQM z) (b : Bool) :
    (allArcEnds z).getD (2 * a + if b then 1 else 0) 0 = qolFlatArcEnd z.1 z.2 a b := by
  set qK := emQK z
  set L1 := (List.range (2 * qK)).map (arcEnd1Word z)
  set L2 := (List.range (2 * qK)).map (arcEnd2Word z)
  set L3 := (List.range (2 * (3 + z.2.1.1.2.1))).map (arcEnd3Word z)
  have hL1 : L1.length = 2 * qK := by simp [L1]
  have hL2 : L2.length = 2 * qK := by simp [L2]
  have hL3 : L3.length = 2 * (3 + z.2.1.1.2.1) := by simp [L3]
  have hqM : emQM z = 2 * qK + 3 + z.2.1.1.2.1 := rfl
  set bv : ℕ := if b then 1 else 0
  have hbv : bv < 2 := by cases b <;> simp [bv]
  set idx := 2 * a + bv
  have hlt : idx < ((L1 ++ L2) ++ L3).length := by
    simp only [List.length_append, hL1, hL2, hL3]; dsimp only [idx]; omega
  change ((L1 ++ L2) ++ L3).getD idx 0 = _
  rw [List.getD_eq_getElem _ _ hlt]
  by_cases ha1 : a < qK
  · have h1 : idx < (L1 ++ L2).length := by
      simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
    have h1' : idx < L1.length := by rw [hL1]; dsimp only [idx]; omega
    rw [List.getElem_append_left h1, List.getElem_append_left h1']
    simp only [L1, List.getElem_map, List.getElem_range]
    unfold arcEnd1Word qolFlatArcEnd; dsimp only
    have hdiv : idx / 2 = a := by dsimp only [idx]; omega
    have hmod : idx % 2 = bv := by dsimp only [idx]; omega
    have ha1' : a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
    rw [hdiv, hmod, if_pos ha1']; cases b <;> simp [bv]
  · by_cases ha2 : a < 2 * qK
    · have h1 : idx < (L1 ++ L2).length := by
        simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
      have hge : L1.length ≤ idx := by rw [hL1]; dsimp only [idx]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hge]
      simp only [L2, List.getElem_map, List.getElem_range, hL1]
      unfold arcEnd2Word qolFlatArcEnd; dsimp only
      have hdiv : (idx - 2 * qK) / 2 = a - qK := by dsimp only [idx]; omega
      have hmod : (idx - 2 * qK) % 2 = bv := by dsimp only [idx]; omega
      have ha1' : ¬ a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
      have ha2' : a < 2 * (2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1)) := ha2
      rw [hdiv, hmod, if_neg ha1', if_pos ha2']
      dsimp only [qK, emQK]; cases b <;> simp [bv] <;> rfl
    · have hge : (L1 ++ L2).length ≤ idx := by
        simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
      rw [List.getElem_append_right hge]
      simp only [L3, List.getElem_map, List.getElem_range, List.length_append, hL1, hL2]
      unfold arcEnd3Word qolFlatArcEnd; dsimp only
      have hdiv : (idx - (2 * qK + 2 * qK)) / 2 = a - 2 * qK := by dsimp only [idx]; omega
      have hmod : (idx - (2 * qK + 2 * qK)) % 2 = bv := by dsimp only [idx]; omega
      have ha1' : ¬ a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
      have ha2' : ¬ a < 2 * (2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1)) := ha2
      rw [hdiv, hmod, if_neg ha1', if_neg ha2']
      dsimp only [qK, emQK]; cases b <;> simp [bv] <;> rfl

private theorem allArcBnds_getD (z : EmZ) (a : ℕ) (ha : a < emQM z) (w : ℕ) (hw : w < 3) :
    (allArcBnds z).getD (3 * a + w) 0 = qolFlatArcBound z.1 z.2 a w := by
  set qK := emQK z
  set L1 := (List.range (3 * qK)).map (arcBnd1Word z)
  set L2 := (List.range (3 * qK)).map (arcBnd2Word z)
  set L3 := (List.range (3 * (3 + z.2.1.1.2.1))).map (arcBnd3Word z)
  set idx := 3 * a + w
  have hL1 : L1.length = 3 * qK := by simp [L1]
  have hL2 : L2.length = 3 * qK := by simp [L2]
  have hL3 : L3.length = 3 * (3 + z.2.1.1.2.1) := by simp [L3]
  have hqM : emQM z = 2 * qK + 3 + z.2.1.1.2.1 := rfl
  have hlt : idx < ((L1 ++ L2) ++ L3).length := by
    simp only [List.length_append, hL1, hL2, hL3]; dsimp only [idx]; omega
  change ((L1 ++ L2) ++ L3).getD idx 0 = _
  rw [List.getD_eq_getElem _ _ hlt]
  by_cases ha1 : a < qK
  · have h1 : idx < (L1 ++ L2).length := by
      simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
    have h1' : idx < L1.length := by rw [hL1]; dsimp only [idx]; omega
    rw [List.getElem_append_left h1, List.getElem_append_left h1']
    simp only [L1, List.getElem_map, List.getElem_range]
    unfold arcBnd1Word qolFlatArcBound; dsimp only
    have hdiv : idx / 3 = a := by dsimp only [idx]; omega
    have hmod : idx % 3 = w := by dsimp only [idx]; omega
    have ha1' : a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
    rw [hdiv, hmod, if_pos ha1']
  · by_cases ha2 : a < 2 * qK
    · have h1 : idx < (L1 ++ L2).length := by
        simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
      have hge : L1.length ≤ idx := by rw [hL1]; dsimp only [idx]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right hge]
      simp only [L2, List.getElem_map, List.getElem_range, hL1]
      unfold arcBnd2Word qolFlatArcBound; dsimp only
      have hdiv : (idx - 3 * qK) / 3 = a - qK := by dsimp only [idx]; omega
      have hmod : (idx - 3 * qK) % 3 = w := by dsimp only [idx]; omega
      have ha1' : ¬ a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
      have ha2' : a < 2 * (2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1)) := ha2
      rw [hdiv, hmod, if_neg ha1', if_pos ha2']; dsimp only [qK, emQK]; rfl
    · have hge : (L1 ++ L2).length ≤ idx := by
        simp only [List.length_append, hL1, hL2]; dsimp only [idx]; omega
      rw [List.getElem_append_right hge]
      simp only [L3, List.getElem_map, List.getElem_range, List.length_append, hL1, hL2]
      unfold arcBnd3Word qolFlatArcBound; dsimp only
      have hdiv : (idx - (3 * qK + 3 * qK)) / 3 = a - 2 * qK := by dsimp only [idx]; omega
      have hmod : (idx - (3 * qK + 3 * qK)) % 3 = w := by dsimp only [idx]; omega
      have ha1' : ¬ a < 2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1) := ha1
      have ha2' : ¬ a < 2 * (2 * z.1.1.1.2.2 * (2 * z.1.1.1.1 + z.2.1.1.1)) := ha2
      rw [hdiv, hmod, if_neg ha1', if_neg ha2']; dsimp only [qK, emQK]; rfl

def qolEmitLen (z : EmZ) : ℕ :=
  qolSqStreamLen (emQN z) (emQM z) (emQJ z) (emQK z)

private theorem emAllSegs_eq (z : EmZ) :
    (((List.range 9).map (emHdrWord z) ++ emEdgeSeg z) ++
      ((List.range (1 + 3 * emQN z)).map (emVertWord z) ++
       (List.range (5 + 3 * emQM z)).map (emGrpWord z))) ++
    ((List.range (1 + 2 * emQJ z)).map (emBlWord z) ++
     (List.range (1 + 4 * emQK z)).map (emBpWord z)) =
      qolEmitSqStream z := by
  set s0 := (List.range 9).map (emHdrWord z)
  set s1 := emEdgeSeg z
  set s2 := (List.range (1 + 3 * emQN z)).map (emVertWord z)
  set s3 := (List.range (5 + 3 * emQM z)).map (emGrpWord z)
  set s4 := (List.range (1 + 2 * emQJ z)).map (emBlWord z)
  set s5 := (List.range (1 + 4 * emQK z)).map (emBpWord z)
  have hL0 : s0.length = 9 := by simp [s0]
  have hL1 : s1.length = 9 * emQM z := by simp [s1, emEdgeSeg]
  have hL2 : s2.length = 1 + 3 * emQN z := by simp [s2]
  have hL3 : s3.length = 5 + 3 * emQM z := by simp [s3]
  have hL4 : s4.length = 1 + 2 * emQJ z := by simp [s4]
  have hL5 : s5.length = 1 + 4 * emQK z := by simp [s5]
  unfold qolEmitSqStream
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_range, hL0, hL1, hL2, hL3, hL4, hL5]
    unfold qolSqStreamLen emQN emQM emQJ emQK; dsimp only [emQK]; omega
  · intro idx hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    set eEnd := 9 + 9 * emQM z
    set vEnd := eEnd + 1 + 3 * emQN z
    set gStart := vEnd + 5
    set gEnd := gStart + 3 * emQM z
    set blEnd := gEnd + 1 + 2 * emQJ z
    have hq01 : (s0 ++ s1).length = eEnd := by simp [hL0, hL1, eEnd]
    have hq23 : (s2 ++ s3).length = 1 + 3 * emQN z + (5 + 3 * emQM z) := by simp [hL2, hL3]
    have hq0123 : ((s0 ++ s1) ++ (s2 ++ s3)).length = gEnd := by
      simp only [List.length_append, hq01, hq23]; dsimp only [gEnd, gStart, vEnd]; omega
    by_cases h9 : idx < 9
    · have h01 : idx < (s0 ++ s1).length := by omega
      have h0123 : idx < ((s0 ++ s1) ++ (s2 ++ s3)).length := by omega
      rw [List.getElem_append_left h0123, List.getElem_append_left h01,
        List.getElem_append_left (by omega)]
      simp only [s0, List.getElem_map, List.getElem_range]
      unfold qolEmitSqWord emHdrWord emQN emQM emQK; dsimp only; rw [if_pos h9]
    · by_cases he : idx < eEnd
      · have h01 : idx < (s0 ++ s1).length := by omega
        have h0123 : idx < ((s0 ++ s1) ++ (s2 ++ s3)).length := by omega
        rw [List.getElem_append_left h0123, List.getElem_append_left h01,
          List.getElem_append_right (by omega)]
        simp only [s1, emEdgeSeg, List.getElem_map, List.getElem_range, hL0]
        set a := (idx - 9) / 9
        have ha : a < emQM z := by dsimp only [a, eEnd] at *; omega
        have hE0 := allArcEnds_getD z a ha false
        have hE1 := allArcEnds_getD z a ha true
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hE0
        simp only [↓reduceIte] at hE1
        have hB0 := allArcBnds_getD z a ha 0 (by decide)
        have hB1 := allArcBnds_getD z a ha 1 (by decide)
        have hB2 := allArcBnds_getD z a ha 2 (by decide)
        simp only [Nat.add_zero] at hB0
        dsimp only [eEnd, emQM, emQK] at he
        unfold qolEmitSqWord edgeIntWord; dsimp only
        rw [if_neg h9, if_pos he]
        dsimp only [a] at hE0 hE1 hB0 hB1 hB2
        rw [hE0, hE1, hB0, hB1, hB2]
      · by_cases hv : idx < vEnd
        · have h0123 : idx < ((s0 ++ s1) ++ (s2 ++ s3)).length := by
            rw [hq0123]; dsimp only [gEnd, gStart] at *; omega
          rw [List.getElem_append_left h0123, List.getElem_append_right (by omega),
            List.getElem_append_left (by rw [hq01, hL2]; dsimp only [vEnd] at *; omega)]
          simp only [s2, List.getElem_map, List.getElem_range, hq01]
          by_cases heq : idx = eEnd
          · subst heq
            dsimp only [eEnd, vEnd, emQN, emQM, emQK] at h9 he hv ⊢
            unfold qolEmitSqWord emVertWord; dsimp only
            rw [if_neg h9, if_neg he, if_pos hv]; simp [emQN]
          · have hne : idx - eEnd ≠ 0 := by omega
            have hsub : idx - eEnd - 1 = idx - (eEnd + 1) := by omega
            dsimp only [eEnd, vEnd, emQN, emQM, emQK] at h9 he hv heq hne hsub ⊢
            unfold qolEmitSqWord emVertWord; dsimp only
            rw [if_neg h9, if_neg he, if_pos hv, if_neg hne, if_neg heq, hsub]
        · by_cases hg : idx < gEnd
          · have h0123 : idx < ((s0 ++ s1) ++ (s2 ++ s3)).length := by omega
            rw [List.getElem_append_left h0123, List.getElem_append_right (by omega),
              List.getElem_append_right (by rw [hq01, hL2]; dsimp only [vEnd] at *; omega)]
            simp only [s3, List.getElem_map, List.getElem_range, hq01, hL2]
            have hsub0 : idx - eEnd - (1 + 3 * emQN z) = idx - vEnd := by
              dsimp only [vEnd]; omega
            rw [hsub0]
            by_cases hgs : idx < gStart
            · have h5 : idx - vEnd < 5 := by dsimp only [gStart] at *; omega
              dsimp only [eEnd, vEnd, gStart, emQN, emQM, emQJ, emQK] at h9 he hv hgs h5 ⊢
              unfold qolEmitSqWord emGrpWord emQJ emQK emQM; dsimp only
              rw [if_neg h9, if_neg he, if_neg hv, if_pos h5, if_pos hgs]; rfl
            · have h5 : ¬ idx - vEnd < 5 := by dsimp only [gStart] at *; omega
              have hsub5 : idx - vEnd - 5 = idx - gStart := by dsimp only [gStart]; omega
              dsimp only [eEnd, vEnd, gStart, gEnd, emQN, emQM, emQJ, emQK] at *
              unfold qolEmitSqWord emGrpWord emQJ emQK emQM; dsimp only
              rw [if_neg h9, if_neg he, if_neg hv, if_neg h5, if_neg hgs, if_pos hg, hsub5]
          · by_cases hbl : idx < blEnd
            · rw [List.getElem_append_right (by omega),
                List.getElem_append_left (by rw [hq0123, hL4]; dsimp only [blEnd] at *; omega)]
              simp only [s4, List.getElem_map, List.getElem_range, hq0123]
              have hgs : ¬ idx < gStart := by dsimp only [gEnd] at *; omega
              by_cases heq : idx = gEnd
              · subst heq
                dsimp only [eEnd, vEnd, gStart, gEnd, blEnd, emQN, emQM, emQJ, emQK] at *
                unfold qolEmitSqWord emBlWord emQJ emQK; dsimp only
                rw [if_neg h9, if_neg he, if_neg hv, if_neg hgs, if_neg hg, if_pos hbl]; simp
              · have hne : idx - gEnd ≠ 0 := by omega
                have hsub : idx - gEnd - 1 = idx - (gEnd + 1) := by omega
                dsimp only [eEnd, vEnd, gStart, gEnd, blEnd, emQN, emQM, emQJ, emQK] at *
                unfold qolEmitSqWord emBlWord emQJ emQK; dsimp only
                rw [if_neg h9, if_neg he, if_neg hv, if_neg hgs, if_neg hg, if_pos hbl,
                  if_neg hne, if_neg heq, hsub]
            · rw [List.getElem_append_right (by omega),
                List.getElem_append_right (by rw [hq0123, hL4]; dsimp only [blEnd] at *; omega)]
              simp only [s5, List.getElem_map, List.getElem_range, hq0123, hL4]
              have hsub0 : idx - gEnd - (1 + 2 * emQJ z) = idx - blEnd := by
                dsimp only [blEnd]; omega
              rw [hsub0]
              have hgs : ¬ idx < gStart := by dsimp only [gEnd] at *; omega
              by_cases heq : idx = blEnd
              · subst heq
                dsimp only [eEnd, vEnd, gStart, gEnd, blEnd, emQN, emQM, emQJ, emQK] at *
                unfold qolEmitSqWord emBpWord emQK; dsimp only
                rw [if_neg h9, if_neg he, if_neg hv, if_neg hgs, if_neg hg, if_neg hbl]; simp
              · have hne : idx - blEnd ≠ 0 := by omega
                have hsub : idx - blEnd - 1 = idx - (blEnd + 1) := by omega
                dsimp only [eEnd, vEnd, gStart, gEnd, blEnd, emQN, emQM, emQJ, emQK] at *
                unfold qolEmitSqWord emBpWord emQK; dsimp only
                rw [if_neg h9, if_neg he, if_neg hv, if_neg hgs, if_neg hg, if_neg hbl,
                  if_neg hne, if_neg heq, hsub]

/-- Retaining `O(k * (n + m) + 1)` region emitting `qolEmitSqStream z`. -/
noncomputable def qolEmitSqStreamKeepRegion :
    VerifiedRegion (fun z : EmZ => (z, qolEmitSqStream z)) :=
  (emSeg01KeepReg
    |>.thenDo (emSeg23KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))
    |>.thenDo (emSeg45KeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun u : (EmZ × List ℕ) × List ℕ => ((u.2, u.1.2), u.1.1)))
    |>.thenDo (appendNatReg.first EmZ)
    |>.thenDo (verified_moving_action (fun u : List ℕ × EmZ => (u.2, u.1)))).congr (fun z => by
      dsimp only; exact Prod.ext rfl (emAllSegs_eq z))

theorem qolEmitSqStreamKeepRegion_cost (z : EmZ) :
    qolEmitSqStreamKeepRegion.plan.cost z ≤ 18 * qolEmitLen z + 270 := by
  dsimp only [qolEmitSqStreamKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h01 := emSeg01KeepReg_cost z
  have h23 := emSeg23KeepReg_cost z
  have h45 := emSeg45KeepReg_cost z
  have ha1 := appendNatReg_cost
    ((List.range 9).map (emHdrWord z) ++ emEdgeSeg z,
     (List.range (1 + 3 * emQN z)).map (emVertWord z) ++
     (List.range (5 + 3 * emQM z)).map (emGrpWord z))
  have ha2 := appendNatReg_cost
    (((List.range 9).map (emHdrWord z) ++ emEdgeSeg z) ++
     ((List.range (1 + 3 * emQN z)).map (emVertWord z) ++
      (List.range (5 + 3 * emQM z)).map (emGrpWord z)),
     (List.range (1 + 2 * emQJ z)).map (emBlWord z) ++
     (List.range (1 + 4 * emQK z)).map (emBpWord z))
  have hlenE : (emEdgeSeg z).length = 9 * emQM z := by simp [emEdgeSeg]
  simp only [List.length_append, List.length_map, List.length_range, hlenE] at ha1 ha2
  change ((((((((emSeg01KeepReg.plan.cost z + emSeg23KeepReg.plan.cost z) + 1) +
    appendNatReg.plan.cost _) + 1) + emSeg45KeepReg.plan.cost z) + 1) +
    appendNatReg.plan.cost _) + 1) ≤ _
  have hL : qolEmitLen z = 9 + 9 * emQM z + (1 + 3 * emQN z) + 5 + 3 * emQM z +
      (1 + 2 * emQJ z) + (1 + 4 * emQK z) := by
    unfold qolEmitLen qolSqStreamLen; omega
  omega

theorem qolEmitLen_le (z : EmZ)
    (hm : z.2.1.1.1 ≤ z.1.1.1.2.1) (hn : z.2.1.1.2.1 ≤ z.1.1.1.1)
    (hn1 : 1 ≤ z.1.1.1.1) (hk : 1 ≤ z.1.1.1.2.2) :
    qolEmitLen z ≤ 200 * (z.1.1.1.2.2 * (z.1.1.1.1 + z.1.1.1.2.1) + 1) := by
  unfold qolEmitLen qolSqStreamLen emQN emQM emQJ emQK; dsimp only
  set n := z.1.1.1.1; set m := z.1.1.1.2.1; set k := z.1.1.1.2.2
  set mIn := z.2.1.1.1; set nAct := z.2.1.1.2.1
  have h1 : k * (n + 1) ≤ k * n + k := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : 2 * k * n = 2 * (k * n) := by ring
  have h3 : mIn * (2 * k - 1) ≤ 2 * (k * m) := by
    have := Nat.mul_le_mul hm (show 2 * k - 1 ≤ 2 * k by omega)
    calc mIn * (2 * k - 1) ≤ m * (2 * k) := this
      _ = 2 * (k * m) := by ring
  have h4 : n * (2 * k - 1) ≤ 2 * (k * n) := by
    have := Nat.mul_le_mul_left n (show 2 * k - 1 ≤ 2 * k by omega)
    calc n * (2 * k - 1) ≤ n * (2 * k) := this
      _ = 2 * (k * n) := by ring
  have h5 : 2 * k * (2 * n + mIn) ≤ 4 * (k * n) + 2 * (k * m) := by
    have : 2 * k * (2 * n + mIn) ≤ 2 * k * (2 * n + m) := Nat.mul_le_mul_left _ (by omega)
    calc 2 * k * (2 * n + mIn) ≤ 2 * k * (2 * n + m) := this
      _ = 4 * (k * n) + 2 * (k * m) := by ring
  have h6 : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  have h7 : k * (n + m) = k * n + k * m := Nat.mul_add k n m
  have h8 : k ≤ k * n := Nat.le_mul_of_pos_right k hn1
  omega

/-! ## 7. Tape Slicer (`qolSliceTapeRegion`) -/

/-- Power-of-two-sqrt tape cap (`qolTapeCap ≤ qolTapeCapPow2 ≤ 3 * qolTapeCap`). -/
def qolTapeCapPow2 (C_tape d_tape n m k ε₀Den qU : ℕ) : ℕ :=
  C_tape * (6000 * (k * (n + m) + 1) * (sqrtPow2 (4 * ε₀Den) + 1)) *
    (Nat.clog 2 (20 * qU + 20) + 2) ^ d_tape

theorem qolTapeCap_le_pow2 (C_tape d_tape n m k ε₀Den qU : ℕ) (hε : 1 ≤ ε₀Den) :
    qolTapeCap C_tape d_tape n m k ε₀Den qU ≤
      qolTapeCapPow2 C_tape d_tape n m k ε₀Den qU := by
  unfold qolTapeCap qolTapeCapPow2
  have hs := sqrt_le_sqrtPow2 (n := 4 * ε₀Den) (by omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))

theorem qolTapeCapPow2_le (C_tape d_tape n m k ε₀Den qU : ℕ) (hε : 1 ≤ ε₀Den) :
    qolTapeCapPow2 C_tape d_tape n m k ε₀Den qU ≤
      3 * qolTapeCap C_tape d_tape n m k ε₀Den qU := by
  unfold qolTapeCap qolTapeCapPow2
  have hs := sqrtPow2_le (n := 4 * ε₀Den) (by omega)
  have h1 : sqrtPow2 (4 * ε₀Den) + 1 ≤ 3 * (Nat.sqrt (4 * ε₀Den) + 1) := by omega
  calc C_tape * (6000 * (k * (n + m) + 1) * (sqrtPow2 (4 * ε₀Den) + 1)) *
        (Nat.clog 2 (20 * qU + 20) + 2) ^ d_tape
      ≤ C_tape * (6000 * (k * (n + m) + 1) * (3 * (Nat.sqrt (4 * ε₀Den) + 1))) *
        (Nat.clog 2 (20 * qU + 20) + 2) ^ d_tape :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
    _ = 3 * (C_tape * (6000 * (k * (n + m) + 1) * (Nat.sqrt (4 * ε₀Den) + 1)) *
        (Nat.clog 2 (20 * qU + 20) + 2) ^ d_tape) := by ring

/-- Parameters for `qolSliceTape`: `((n, m, k, ε₀Den, qU), xs)`. -/
abbrev QOLSliceIn := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ

/-- Slices `xs` to at most `qolTapeCapPow2` bits and normalizes each entry to `0` or `1`. -/
def qolSliceTape (C_tape d_tape : ℕ) (z : QOLSliceIn) : List ℕ :=
  let n := z.1.1; let m := z.1.2.1; let k := z.1.2.2.1
  let εD := z.1.2.2.2.1; let qU := z.1.2.2.2.2; let xs := z.2
  let cap := qolTapeCapPow2 C_tape d_tape n m k εD qU
  (List.range (min xs.length cap)).map fun i => if xs.getD i 0 = 0 then 0 else 1

private def qSliceBitWord (z : ℕ × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD i 0 = 0 then 0 else 1

private def qSliceBitWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth qSliceBitWork := by unfold qSliceBitWork; infer_instance

private noncomputable def qSliceBitTabReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range z.1).map (qSliceBitWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) qSliceBitWord,
    qSliceBitWork, fill_cost (fun z : ℕ × List ℕ => z.1) qSliceBitWord)

/-- Compiled `O(min xs.length cap + log qU + log εD + d_tape + 1)` region for `qolSliceTape`. -/
noncomputable def qolSliceTapeRegion (C_tape d_tape : ℕ) :
    VerifiedRegion (qolSliceTape C_tape d_tape) :=
  ((verified_moving_action (fun z : QOLSliceIn => (20 * z.1.2.2.2.2 + 20, z)))
    |>.thenDo (ceilLogRegion.first QOLSliceIn)
    |>.thenDo (verified_moving_action (fun z : ℕ × QOLSliceIn => (z.1 + 2, z.2)))
    |>.thenDo ((powNatRegion d_tape).first QOLSliceIn)
    |>.thenDo (verified_moving_action (fun z : ℕ × QOLSliceIn => (4 * z.2.1.2.2.2.1, (z.1, z.2))))
    |>.thenDo (sqrtPow2Region.first (ℕ × QOLSliceIn))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × QOLSliceIn) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.tableRegion [C_tape]).first (ℕ × (ℕ × QOLSliceIn)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (ℕ × (ℕ × QOLSliceIn)) =>
      let cT := Coordinates.read z.1 0
      let sq := z.2.1; let pw := z.2.2.1; let s := z.2.2.2
      let n := s.1.1; let m := s.1.2.1; let k := s.1.2.2.1
      let cap := cT * (6000 * (k * (n + m) + 1) * (sq + 1)) * pw
      (qMin s.2.length cap, s.2)))
    |>.thenDo qSliceBitTabReg
    |>.thenDo (verified_moving_action (fun z : (ℕ × List ℕ) × List ℕ => z.2))).congr (fun z => by
      dsimp only [qolSliceTape, qolTapeCapPow2]
      simp only [Coordinates.read, List.getElem?_cons_zero, Option.getD_some, qMin_eq]
      rfl)

theorem qolSliceTapeRegion_cost (C_tape d_tape : ℕ) (z : QOLSliceIn) :
    let cap := qolTapeCapPow2 C_tape d_tape z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2
    (qolSliceTapeRegion C_tape d_tape).plan.cost z ≤
      3 * min z.2.length cap + 2 * (20 * z.1.2.2.2.2 + 20).log2 +
        6 * (4 * z.1.2.2.2.1).log2 + 2 * d_tape + 60 := by
  intro cap
  have hp := powNatRegion_cost_le d_tape (Nat.clog 2 (20 * z.1.2.2.2.2 + 20) + 2)
  have hsq := sqrtPow2Region_cost (4 * z.1.2.2.2.1)
  have htab : ∀ u, qSliceBitTabReg.plan.cost u = 3 * u.1 + 4 := fun _ => rfl
  dsimp only [qolSliceTapeRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, ceilLogRegion, VerifiedRegion.ofBound_cost, ceilLogWork,
    BlockFlow.MaxFlow.Public.Write.table_cost, List.length_cons, List.length_nil, htab]
  have hread : Coordinates.read [C_tape] 0 = C_tape := rfl
  rw [hread, qMin_eq]
  change (((((((((1 + (2 * (20 * z.1.2.2.2.2 + 20).log2 + 6)) + 1) +
    (powNatRegion d_tape).plan.cost (Nat.clog 2 (20 * z.1.2.2.2.2 + 20) + 2)) + 1) +
    sqrtPow2Region.plan.cost (4 * z.1.2.2.2.1)) + 1) + (2 * (0 + 1) + 3)) + 1) +
    (3 * min z.2.length cap + 4)) + 1 ≤ _
  omega

theorem qolSliceTape_length_le_cap (C_tape d_tape : ℕ) (z : QOLSliceIn) :
    (qolSliceTape C_tape d_tape z).length ≤
      qolTapeCapPow2 C_tape d_tape z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 := by
  simp [qolSliceTape]

theorem qolSliceTape_metric_le (C_tape d_tape : ℕ) (z : QOLSliceIn) :
    inputMetric (qolSliceTape C_tape d_tape z) ≤
      qolTapeCapPow2 C_tape d_tape z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 + 2 := by
  have h1 := inputMetric_list_nat_le (qolSliceTape C_tape d_tape z) 1 (fun a ha => by
    simp only [qolSliceTape, List.mem_map, List.mem_range] at ha
    obtain ⟨_, _, rfl⟩ := ha; split_ifs <;> omega)
  have hlen := qolSliceTape_length_le_cap C_tape d_tape z
  omega

theorem qolSliceTape_of_bools (C_tape d_tape n m k εD qU : ℕ) (bs : List Bool)
    (hN : qolTapeCapPow2 C_tape d_tape n m k εD qU ≤ bs.length) :
    qolSliceTape C_tape d_tape ((n, m, k, εD, qU), bs.map fun b => if b then 1 else 0) =
      (bs.take (qolTapeCapPow2 C_tape d_tape n m k εD qU)).map fun b => if b then 1 else 0 := by
  unfold qolSliceTape; dsimp only
  have hmin : min (bs.map fun b => if b then 1 else 0).length
      (qolTapeCapPow2 C_tape d_tape n m k εD qU) =
      qolTapeCapPow2 C_tape d_tape n m k εD qU := by simp [Nat.min_eq_right hN]
  rw [hmin]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hN]
  · intro i hi1 hi2
    have hilt : i < qolTapeCapPow2 C_tape d_tape n m k εD qU := by simpa using hi1
    have hlt_bs : i < bs.length := lt_of_lt_of_le hilt hN
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp [hlt_bs]), List.getElem_map]
    cases bs[i] <;> simp

end BlockFlow.Word.DirectedSpectral
