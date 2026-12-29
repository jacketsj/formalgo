import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SweepMath
import MachineKit.MovingRegion

set_option linter.all false

/-!
# Directed Spectral Cuts: Compiled Word-RAM Sorting & Sweep Regions

Compiles the pure functional kernels of `SweepMath.lean` into verified `MachineKit` word-RAM
regions with explicit near-linear cost bounds:

1. `breakpointMinKeepRegion` & `breakpointMinRegion`:
   exact 1D global minimizer of `DualCert.piecewiseK` in
   `O(N log(L · D^2 + 2))` word-RAM steps.
2. `forwardCutKeepRegion` & `forwardCutRegion`:
   exact incremental prefix cut-cost array `cuts[0..n]` in
   `O((n + m) log(2 n + 2))` word-RAM steps (retaining its input without list copies).
3. `thresholdSweepRegion`:
   exact balanced threshold-cut sweep over all proper threshold cuts of a `DirectedCutData`
   graph in `O((n + m) log(n + Smax + 2))` word-RAM steps.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates MachineKit.Control
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith

/-! ## Shared helper: zero-initialized `List ℕ` -/

private def zeroNatWork (len : ℕ) : ℕ := 3 * len + 4
private instance : Growth zeroNatWork := by unfold zeroNatWork; infer_instance

private noncomputable def zeroNatRegion :
    VerifiedRegion (fun len : ℕ => (len, (List.range len).map (fun _ => (0 : ℕ)))) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun (_ _ : ℕ) => (0 : ℕ)),
    zeroNatWork, fill_cost (fun len : ℕ => len) (fun (_ _ : ℕ) => (0 : ℕ)))

/-! ## Part 1: Compiled 1D Breakpoint Minimizer (`breakpointMinRegion`) -/

private def bpEntryWork (x : BreakpointInput) : ℕ := 3 * x.1.1 + 4
private instance : Growth bpEntryWork := by unfold bpEntryWork; infer_instance

private noncomputable def bpEntryRegion :
    VerifiedRegion (fun x : BreakpointInput => (x, (List.range x.1.1).map (bpEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : BreakpointInput => x.1.1) bpEntry,
    bpEntryWork, fill_cost (fun x : BreakpointInput => x.1.1) bpEntry)

private def bpSlopeWork (z : BreakpointInput × (ℕ × ℕ)) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth bpSlopeWork := by unfold bpSlopeWork; infer_instance

private noncomputable def bpSlopeRegion :
    VerifiedRegion (fun z : BreakpointInput × (ℕ × ℕ) =>
      (z.1, (List.range z.1.1.1).foldl (bpSlopeStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : BreakpointInput => x.1.1) bpSlopeStep,
    bpSlopeWork, foldPlan_cost (fun x : BreakpointInput => x.1.1) bpSlopeStep)

private abbrev BpScanCtx := (BreakpointInput × ℕ) × List Entry
private abbrev BpScanState := ℕ × ℕ × ℕ × ℕ

private def bpScanWork (z : BpScanCtx × BpScanState) : ℕ := 4 * z.1.1.1.1.1 + 3
private instance : Growth bpScanWork := by unfold bpScanWork; infer_instance

private noncomputable def bpScanRegion :
    VerifiedRegion (fun z : BpScanCtx × BpScanState =>
      (z.1, (List.range z.1.1.1.1.1).foldl (bpScanStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : BpScanCtx => u.1.1.1.1) bpScanStep,
    bpScanWork, foldPlan_cost (fun u : BpScanCtx => u.1.1.1.1) bpScanStep)

private noncomputable def bpKeepFinishRegion :
    VerifiedRegion (fun z : BpScanCtx × BpScanState => (z.1.1.1, (z.2.2.2.1, z.2.2.2.2))) :=
  VerifiedRegion.action _ (compile_moving_region(
    (Algorithm.act (fun z : BpScanCtx × BpScanState => (z.1.1.1, (z.2.2.2.1, z.2.2.2.2)))).kernel))

/-- Compiled retaining region for `breakpointMin`: `x ↦ (x, breakpointMin x)`. -/
noncomputable def breakpointMinKeepRegion :
    VerifiedRegion (fun x : BreakpointInput => (x, breakpointMin x)) :=
  let s1 := bpEntryRegion
  let s2 := s1.thenDo (verified_action(fun z : BreakpointInput × List Entry =>
    ((z.1, (0, 0)), z.2)))
  let s3 := s2.thenDo (bpSlopeRegion.first (List Entry))
  let s4 := s3.thenDo (verified_action(fun z : (BreakpointInput × (ℕ × ℕ)) × List Entry =>
    ((z.1.1.1.2.1 * (z.1.1.1.2.2 * z.1.1.1.2.2), z.2), z.1)))
  let s5 := s4.thenDo (Arith.radixSortRegion.first (BreakpointInput × (ℕ × ℕ)))
  let s6 := s5.thenDo (verified_action(fun z : List Entry × (BreakpointInput × (ℕ × ℕ)) =>
    (((z.2.1, z.2.2.1), z.1),
      if z.2.2.2 ≤ z.2.2.1 then (z.2.2.2, 1, 0, 1) else (z.2.2.2, 0, 0, 1))))
  let s7 := s6.thenDo bpScanRegion
  (s7.thenDo bpKeepFinishRegion).congr (fun _ => rfl)

/-- Cost bound for `breakpointMinKeepRegion`. -/
theorem breakpointMinKeepRegion_cost (x : BreakpointInput) :
    breakpointMinKeepRegion.plan.cost x ≤
      (Nat.log2 (x.1.2.1 * (x.1.2.2 * x.1.2.2)) + 1) * (11 * x.1.1 + 20) +
        11 * x.1.1 + 24 := by
  let entries := (List.range x.1.1).map (bpEntry x)
  have hlen : entries.length = x.1.1 := by simp [entries]
  have hsort := Arith.radixSortRegion_cost (x.1.2.1 * (x.1.2.2 * x.1.2.2)) entries
  rw [hlen] at hsort
  change (((((((3 * x.1.1 + 4) + 1) + (4 * x.1.1 + 3)) + 1) +
    Arith.radixSortRegion.plan.cost (x.1.2.1 * (x.1.2.2 * x.1.2.2), entries)) + 1) +
    (4 * x.1.1 + 3)) + 1 ≤ _
  omega

private noncomputable def bpFinishRegion :
    VerifiedRegion (fun z : BreakpointInput × (ℕ × ℕ) => z.2) :=
  VerifiedRegion.action _ (compile_moving_region(
    (Algorithm.act (fun z : BreakpointInput × (ℕ × ℕ) => z.2)).kernel))

/-- Compiled region for `breakpointMin`. -/
noncomputable def breakpointMinRegion : VerifiedRegion breakpointMin :=
  (breakpointMinKeepRegion.thenDo bpFinishRegion).congr (fun _ => rfl)

/-- Cost bound for `breakpointMinRegion`. -/
theorem breakpointMinRegion_cost (x : BreakpointInput) :
    breakpointMinRegion.plan.cost x ≤
      (Nat.log2 (x.1.2.1 * (x.1.2.2 * x.1.2.2)) + 1) * (11 * x.1.1 + 20) +
        11 * x.1.1 + 25 := by
  have h := breakpointMinKeepRegion_cost x
  change breakpointMinKeepRegion.plan.cost x + 1 ≤ _
  omega

/-! ## Part 2: Compiled Event-Sorted Forward Cut Sweep (`forwardCutRegion`) -/

private def fwdEventWork (x : FwdCutInput) : ℕ := 3 * (x.1.1 + x.1.2) + 4
private instance : Growth fwdEventWork := by unfold fwdEventWork; infer_instance

private noncomputable def fwdEventRegion :
    VerifiedRegion (fun x : FwdCutInput =>
      (x, (List.range (x.1.1 + x.1.2)).map (fwdEvent x))) :=
  verified_bounded(Algorithm.fillRows (fun x : FwdCutInput => x.1.1 + x.1.2) fwdEvent,
    fwdEventWork, fill_cost (fun x : FwdCutInput => x.1.1 + x.1.2) fwdEvent)

private abbrev FwdFoldCtx := FwdCutInput × List Entry
private abbrev FwdFoldState := ℕ × List ℕ × List ℕ

private def fwdFoldWork (z : FwdFoldCtx × FwdFoldState) : ℕ :=
  4 * (z.1.1.1.1 + z.1.1.1.2) + 3
private instance : Growth fwdFoldWork := by unfold fwdFoldWork; infer_instance

private noncomputable def fwdFoldRegion :
    VerifiedRegion (fun z : FwdFoldCtx × FwdFoldState =>
      (z.1, (List.range (z.1.1.1.1 + z.1.1.1.2)).foldl (fwdStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : FwdFoldCtx => u.1.1.1 + u.1.1.2) fwdStep,
    fwdFoldWork, foldPlan_cost (fun u : FwdFoldCtx => u.1.1.1 + u.1.1.2) fwdStep)

/-- Compiled retaining region for `forwardCutArray`: `x ↦ (x, forwardCutArray x)`.
Avoids duplicating graph arrays across the forward and backward sweeps. -/
noncomputable def forwardCutKeepRegion :
    VerifiedRegion (fun x : FwdCutInput => (x, forwardCutArray x)) :=
  let s1 := fwdEventRegion
  let s2 := s1.thenDo (verified_action(fun z : FwdCutInput × List Entry =>
    ((2 * z.1.1.1, z.2), z.1)))
  let s3 := s2.thenDo (Arith.radixSortRegion.first FwdCutInput)
  let s4 := s3.thenDo (verified_action(fun z : List Entry × FwdCutInput =>
    (z.2.1.1, (z.2, z.1))))
  let s5 := s4.thenDo (zeroNatRegion.first FwdFoldCtx)
  let s6 := s5.thenDo (verified_action(fun z : (ℕ × List ℕ) × FwdFoldCtx =>
    (z.1.1 + 1, (z.1.2, z.2))))
  let s7 := s6.thenDo (zeroNatRegion.first (List ℕ × FwdFoldCtx))
  let s8 := s7.thenDo (verified_action(fun z : (ℕ × List ℕ) × (List ℕ × FwdFoldCtx) =>
    (z.2.2, (0, z.2.1, z.1.2))))
  let s9 := s8.thenDo fwdFoldRegion
  (s9.thenDo (verified_action(fun z : FwdFoldCtx × FwdFoldState =>
    (z.1.1, z.2.2.2)))).congr (fun _ => rfl)

/-- Cost bound for `forwardCutKeepRegion`. -/
theorem forwardCutKeepRegion_cost (x : FwdCutInput) :
    forwardCutKeepRegion.plan.cost x ≤
      (Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2) + 20) +
        13 * x.1.1 + 7 * x.1.2 + 33 := by
  let events := (List.range (x.1.1 + x.1.2)).map (fwdEvent x)
  have hlen : events.length = x.1.1 + x.1.2 := by simp [events]
  have hsort := Arith.radixSortRegion_cost (2 * x.1.1) events
  rw [hlen] at hsort
  change (((((((((3 * (x.1.1 + x.1.2) + 4) + 1) +
    Arith.radixSortRegion.plan.cost (2 * x.1.1, events)) + 1) +
    (3 * x.1.1 + 4)) + 1) + (3 * (x.1.1 + 1) + 4)) + 1) +
    (4 * (x.1.1 + x.1.2) + 3)) + 1 ≤ _
  omega

/-- Compiled region for `forwardCutArray`. -/
noncomputable def forwardCutRegion : VerifiedRegion forwardCutArray :=
  (forwardCutKeepRegion.thenDo
    (verified_action(fun z : FwdCutInput × List ℕ => z.2))).congr (fun _ => rfl)

/-- Cost bound for `forwardCutRegion`. -/
theorem forwardCutRegion_cost (x : FwdCutInput) :
    forwardCutRegion.plan.cost x ≤
      (Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2) + 20) +
        13 * x.1.1 + 7 * x.1.2 + 34 := by
  have h := forwardCutKeepRegion_cost x
  change forwardCutKeepRegion.plan.cost x + 1 ≤ _
  omega

/-! ## Part 3: Compiled Threshold-Cut Sweep (`thresholdSweepRegion`) -/

/-! ### Stage 3a: Effective capacities, vertex score sorting, `perm`, `rank`, `rankRev` -/

private def sumCVStep (x : ThresholdSweepInput) (acc i : ℕ) : ℕ :=
  acc + x.2.2.2.2.1.getD i 0
private def sumCVWork (z : ThresholdSweepInput × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth sumCVWork := by unfold sumCVWork; infer_instance

private noncomputable def sumCVRegion :
    VerifiedRegion (fun z : ThresholdSweepInput × ℕ =>
      (z.1, (List.range z.1.1.1).foldl (sumCVStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : ThresholdSweepInput => x.1.1) sumCVStep,
    sumCVWork, foldPlan_cost (fun x : ThresholdSweepInput => x.1.1) sumCVStep)

private def sumCEStep (x : ThresholdSweepInput) (acc i : ℕ) : ℕ :=
  acc + x.2.2.2.2.2.1.getD i 0
private def sumCEWork (z : ThresholdSweepInput × ℕ) : ℕ := 4 * z.1.1.2.1 + 3
private instance : Growth sumCEWork := by unfold sumCEWork; infer_instance

private noncomputable def sumCERegion :
    VerifiedRegion (fun z : ThresholdSweepInput × ℕ =>
      (z.1, (List.range z.1.1.2.1).foldl (sumCEStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : ThresholdSweepInput => x.1.2.1) sumCEStep,
    sumCEWork, foldPlan_cost (fun x : ThresholdSweepInput => x.1.2.1) sumCEStep)

private def sumPiStep (x : ThresholdSweepInput) (acc i : ℕ) : ℕ :=
  acc + x.2.2.2.1.getD i 0
private def sumPiWork (z : ThresholdSweepInput × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth sumPiWork := by unfold sumPiWork; infer_instance

private noncomputable def sumPiRegion :
    VerifiedRegion (fun z : ThresholdSweepInput × ℕ =>
      (z.1, (List.range z.1.1.1).foldl (sumPiStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : ThresholdSweepInput => x.1.1) sumPiStep,
    sumPiWork, foldPlan_cost (fun x : ThresholdSweepInput => x.1.1) sumPiStep)

private def cVEffEntry (z : ThresholdSweepInput × ℕ) (v : ℕ) : ℕ :=
  let r := z.1.2.2.2.2.1.getD v 0
  if r = 0 then z.2 else r
private def cVEffWork (z : ThresholdSweepInput × ℕ) : ℕ := 3 * z.1.1.1 + 4
private instance : Growth cVEffWork := by unfold cVEffWork; infer_instance

private noncomputable def cVEffRegion :
    VerifiedRegion (fun z : ThresholdSweepInput × ℕ =>
      (z, (List.range z.1.1.1).map (cVEffEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ThresholdSweepInput × ℕ => z.1.1.1) cVEffEntry,
    cVEffWork, fill_cost (fun z : ThresholdSweepInput × ℕ => z.1.1.1) cVEffEntry)

private def cEEffEntry (z : ThresholdSweepInput × ℕ) (e : ℕ) : ℕ :=
  let r := z.1.2.2.2.2.2.1.getD e 0
  if r = 0 then z.2 else r
private def cEEffWork (z : ThresholdSweepInput × ℕ) : ℕ := 3 * z.1.1.2.1 + 4
private instance : Growth cEEffWork := by unfold cEEffWork; infer_instance

private noncomputable def cEEffRegion :
    VerifiedRegion (fun z : ThresholdSweepInput × ℕ =>
      (z, (List.range z.1.1.2.1).map (cEEffEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ThresholdSweepInput × ℕ => z.1.1.2.1) cEEffEntry,
    cEEffWork, fill_cost (fun z : ThresholdSweepInput × ℕ => z.1.1.2.1) cEEffEntry)

private def vScoreEntry (x : ThresholdSweepInput) (v : ℕ) : Entry :=
  (x.2.2.2.2.2.2.getD v 0, (0, v))
private def vScoreWork (x : ThresholdSweepInput) : ℕ := 3 * x.1.1 + 4
private instance : Growth vScoreWork := by unfold vScoreWork; infer_instance

private noncomputable def vScoreRegion :
    VerifiedRegion (fun x : ThresholdSweepInput =>
      (x, (List.range x.1.1).map (vScoreEntry x))) :=
  verified_bounded(Algorithm.fillRows (fun x : ThresholdSweepInput => x.1.1) vScoreEntry,
    vScoreWork, fill_cost (fun x : ThresholdSweepInput => x.1.1) vScoreEntry)

private def permExtractEntry (z : ℕ × List Entry) (j : ℕ) : ℕ :=
  (Coordinates.read z.2 j).2.2
private def permExtractWork (z : ℕ × List Entry) : ℕ := 3 * z.1 + 4
private instance : Growth permExtractWork := by unfold permExtractWork; infer_instance

private noncomputable def permExtractRegion :
    VerifiedRegion (fun z : ℕ × List Entry =>
      (z, (List.range z.1).map (permExtractEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List Entry => z.1) permExtractEntry,
    permExtractWork, fill_cost (fun z : ℕ × List Entry => z.1) permExtractEntry)

private def rankScatterStep (z : ℕ × List ℕ) (rk : List ℕ) (j : ℕ) : List ℕ :=
  rk.set (z.2.getD j 0) j
private def rankScatterWork (z : (ℕ × List ℕ) × List ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth rankScatterWork := by unfold rankScatterWork; infer_instance

private noncomputable def rankScatterRegion :
    VerifiedRegion (fun z : (ℕ × List ℕ) × List ℕ =>
      (z.1, (List.range z.1.1).foldl (rankScatterStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) rankScatterStep,
    rankScatterWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) rankScatterStep)

private def rankRevEntry (z : ℕ × List ℕ) (v : ℕ) : ℕ :=
  (z.1 - 1) - z.2.getD v 0
private def rankRevWork (z : ℕ × List ℕ) : ℕ := 3 * z.1 + 4
private instance : Growth rankRevWork := by unfold rankRevWork; infer_instance

private noncomputable def rankRevRegion :
    VerifiedRegion (fun z : ℕ × List ℕ =>
      (z, (List.range z.1).map (rankRevEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List ℕ => z.1) rankRevEntry,
    rankRevWork, fill_cost (fun z : ℕ × List ℕ => z.1) rankRevEntry)

/-- Output of Stage 3a: `((x, piTotal, perm, rank, rankRev), (cVEff, cEEff))`. -/
private abbrev SweepPrepOut :=
  (ThresholdSweepInput × ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ)

private def sweepPrep (x : ThresholdSweepInput) : SweepPrepOut :=
  let n := x.1.1
  let m := x.1.2.1
  let Smax := x.1.2.2.1
  let piNum := x.2.2.2.1
  let cVNum := x.2.2.2.2.1
  let cENum := x.2.2.2.2.2.1
  let score := x.2.2.2.2.2.2
  let cBar := sumPrefix cVNum n + sumPrefix cENum m + 1
  let piTotal := sumPrefix piNum n
  let cVEff := (List.range n).map (fun v => let r := cVNum.getD v 0; if r = 0 then cBar else r)
  let cEEff := (List.range m).map (fun e => let r := cENum.getD e 0; if r = 0 then cBar else r)
  let vEntries := (List.range n).map (fun v => ((score.getD v 0, (0, v)) : Entry))
  let vSorted := Arith.radixSort Smax vEntries
  let perm := (List.range n).map (fun j => (Coordinates.read vSorted j).2.2)
  let rank0 := (List.range n).map (fun _ => 0)
  let rank := (List.range n).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
  let rankRev := (List.range n).map (fun v => (n - 1) - rank.getD v 0)
  ((x, piTotal, perm, rank, rankRev), (cVEff, cEEff))

private noncomputable def sweepPrepSumsRegion :
    VerifiedRegion (fun x : ThresholdSweepInput =>
      ((x, sumPrefix x.2.2.2.2.1 x.1.1 + sumPrefix x.2.2.2.2.2.1 x.1.2.1 + 1),
        sumPrefix x.2.2.2.1 x.1.1)) :=
  let s1 := (verified_action(fun x : ThresholdSweepInput => (x, (0 : ℕ)))).thenDo sumCVRegion
  let s2 := s1.thenDo (verified_action(fun z : ThresholdSweepInput × ℕ => ((z.1, 0), z.2)))
  let s3 := s2.thenDo (sumCERegion.first ℕ)
  let s4 := s3.thenDo (verified_action(fun z : (ThresholdSweepInput × ℕ) × ℕ =>
    ((z.1.1, 0), z.2 + z.1.2 + 1)))
  let s5 := s4.thenDo (sumPiRegion.first ℕ)
  (s5.thenDo (verified_action(fun z : (ThresholdSweepInput × ℕ) × ℕ =>
    ((z.1.1, z.2), z.1.2)))).congr (fun _ => rfl)

private theorem sweepPrepSumsRegion_cost (x : ThresholdSweepInput) :
    sweepPrepSumsRegion.plan.cost x ≤ 8 * x.1.1 + 4 * x.1.2.1 + 13 := by
  change (((((1 + (4 * x.1.1 + 3)) + 1) + (4 * x.1.2.1 + 3)) + 1) +
    (4 * x.1.1 + 3)) + 1 ≤ _
  omega

private abbrev EffCapRest := ℕ × List ℕ × List ℕ

private noncomputable def sweepPrepEffRegion :
    VerifiedRegion (fun z : (ThresholdSweepInput × ℕ) × ℕ =>
      (z.1.1, (z.2,
        (List.range z.1.1.1.1).map (cVEffEntry z.1),
        (List.range z.1.1.1.2.1).map (cEEffEntry z.1)))) :=
  let s1 := cVEffRegion.first ℕ
  let s2 := s1.thenDo (verified_action(fun z : ((ThresholdSweepInput × ℕ) × List ℕ) × ℕ =>
    (z.1.1, (z.2, z.1.2))))
  let s3 := s2.thenDo (cEEffRegion.first (ℕ × List ℕ))
  (s3.thenDo (verified_action(fun z : ((ThresholdSweepInput × ℕ) × List ℕ) × (ℕ × List ℕ) =>
    (z.1.1.1, (z.2.1, z.2.2, z.1.2))))).congr (fun _ => rfl)

private theorem sweepPrepEffRegion_cost (z : (ThresholdSweepInput × ℕ) × ℕ) :
    sweepPrepEffRegion.plan.cost z ≤ 3 * z.1.1.1.1 + 3 * z.1.1.1.2.1 + 10 := by
  change (((3 * z.1.1.1.1 + 4) + 1) + (3 * z.1.1.1.2.1 + 4)) + 1 ≤ _
  omega

private noncomputable def sweepPrepSortRegion :
    VerifiedRegion (fun z : ThresholdSweepInput × EffCapRest =>
      let x := z.1
      let vSorted := Arith.radixSort x.1.2.2.1 ((List.range x.1.1).map (vScoreEntry x))
      let perm := (List.range x.1.1).map (fun j => (Coordinates.read vSorted j).2.2)
      let rank0 := (List.range x.1.1).map (fun _ => 0)
      let rank := (List.range x.1.1).foldl (fun rk j => rk.set (perm.getD j 0) j) rank0
      let rankRev := (List.range x.1.1).map (fun v => (x.1.1 - 1) - rank.getD v 0)
      ((x, z.2.1, perm, rank, rankRev), (z.2.2.1, z.2.2.2))) :=
  let s1 := vScoreRegion.first EffCapRest
  let s2 := s1.thenDo (verified_action(fun z : (ThresholdSweepInput × List Entry) × EffCapRest =>
    ((z.1.1.1.2.2.1, z.1.2), (z.1.1, z.2))))
  let s3 := s2.thenDo (Arith.radixSortRegion.first (ThresholdSweepInput × EffCapRest))
  let s4 := s3.thenDo (verified_action(fun z : List Entry × (ThresholdSweepInput × EffCapRest) =>
    ((z.2.1.1.1, z.1), z.2)))
  let s5 := s4.thenDo (permExtractRegion.first (ThresholdSweepInput × EffCapRest))
  let s6 := s5.thenDo (verified_action(fun z : ((ℕ × List Entry) × List ℕ) ×
      (ThresholdSweepInput × EffCapRest) =>
    (z.1.1.1, (z.1.2, z.2))))
  let s7 := s6.thenDo (zeroNatRegion.first (List ℕ × (ThresholdSweepInput × EffCapRest)))
  let s8 := s7.thenDo (verified_action(fun z : (ℕ × List ℕ) ×
      (List ℕ × (ThresholdSweepInput × EffCapRest)) =>
    (((z.1.1, z.2.1), z.1.2), z.2.2)))
  let s9 := s8.thenDo (rankScatterRegion.first (ThresholdSweepInput × EffCapRest))
  let s10 := s9.thenDo (verified_action(fun z : ((ℕ × List ℕ) × List ℕ) ×
      (ThresholdSweepInput × EffCapRest) =>
    ((z.1.1.1, z.1.2), (z.1.1.2, z.2))))
  let s11 := s10.thenDo (rankRevRegion.first (List ℕ × (ThresholdSweepInput × EffCapRest)))
  (s11.thenDo (verified_action(fun z : ((ℕ × List ℕ) × List ℕ) ×
      (List ℕ × (ThresholdSweepInput × EffCapRest)) =>
    ((z.2.2.1, z.2.2.2.1, z.2.1, z.1.1.2, z.1.2), (z.2.2.2.2.1, z.2.2.2.2.2))))).congr
    (fun _ => rfl)

private theorem sweepPrepSortRegion_cost (z : ThresholdSweepInput × EffCapRest) :
    sweepPrepSortRegion.plan.cost z ≤
      (Nat.log2 z.1.1.2.2.1 + 1) * (11 * z.1.1.1 + 20) + 16 * z.1.1.1 + 35 := by
  let vEntries := (List.range z.1.1.1).map (vScoreEntry z.1)
  have hlen : vEntries.length = z.1.1.1 := by simp [vEntries]
  have hsort := Arith.radixSortRegion_cost z.1.1.2.2.1 vEntries
  rw [hlen] at hsort
  change (((((((((((3 * z.1.1.1 + 4) + 1) +
    Arith.radixSortRegion.plan.cost (z.1.1.2.2.1, vEntries)) + 1) +
    (3 * z.1.1.1 + 4)) + 1) + (3 * z.1.1.1 + 4)) + 1) +
    (4 * z.1.1.1 + 3)) + 1) + (3 * z.1.1.1 + 4)) + 1 ≤ _
  omega

private noncomputable def sweepPrepRegion : VerifiedRegion sweepPrep :=
  ((sweepPrepSumsRegion.thenDo sweepPrepEffRegion).thenDo sweepPrepSortRegion).congr
    (fun _ => rfl)

private theorem sweepPrepRegion_cost (x : ThresholdSweepInput) :
    sweepPrepRegion.plan.cost x ≤
      (Nat.log2 x.1.2.2.1 + 1) * (11 * x.1.1 + 20) +
        27 * x.1.1 + 7 * x.1.2.1 + 58 := by
  let z1 : (ThresholdSweepInput × ℕ) × ℕ :=
    ((x, sumPrefix x.2.2.2.2.1 x.1.1 + sumPrefix x.2.2.2.2.2.1 x.1.2.1 + 1),
      sumPrefix x.2.2.2.1 x.1.1)
  let z2 : ThresholdSweepInput × EffCapRest :=
    (x, (sumPrefix x.2.2.2.1 x.1.1,
      (List.range x.1.1).map (cVEffEntry z1.1),
      (List.range x.1.2.1).map (cEEffEntry z1.1)))
  have h1 := sweepPrepSumsRegion_cost x
  have h2 : sweepPrepEffRegion.plan.cost z1 ≤ 3 * x.1.1 + 3 * x.1.2.1 + 10 :=
    sweepPrepEffRegion_cost z1
  have h3 : sweepPrepSortRegion.plan.cost z2 ≤
      (Nat.log2 x.1.2.2.1 + 1) * (11 * x.1.1 + 20) + 16 * x.1.1 + 35 :=
    sweepPrepSortRegion_cost z2
  change (sweepPrepSumsRegion.plan.cost x + sweepPrepEffRegion.plan.cost z1) +
    sweepPrepSortRegion.plan.cost z2 ≤ _
  omega

/-! ### Stage 3b: Forward and backward cut arrays via `forwardCutKeepRegion` -/

private abbrev SweepRest1 :=
  SweepGraphMeta × (List ℕ × List ℕ × List ℕ × List ℕ) × ℕ × List ℕ × List ℕ

private abbrev SweepRest2 :=
  SweepGraphMeta × (List ℕ × List ℕ × List ℕ × List ℕ) × ℕ × List ℕ × List ℕ × List ℕ

private abbrev SweepCutsOut :=
  ((ThresholdSweepInput × ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ

private def sweepCuts (u : SweepPrepOut) : SweepCutsOut :=
  let x := u.1.1
  let n := x.1.1
  let m := x.1.2.1
  let tail := x.2.1
  let head := x.2.2.1
  let piTotal := u.1.2.1
  let perm := u.1.2.2.1
  let rank := u.1.2.2.2.1
  let rankRev := u.1.2.2.2.2
  let cVEff := u.2.1
  let cEEff := u.2.2
  let fwdCut := forwardCutArray ((n, m), (tail, head, cVEff, cEEff, rank))
  let bwdCut := forwardCutArray ((n, m), (tail, head, cVEff, cEEff, rankRev))
  (((x, piTotal, perm), (fwdCut, bwdCut)), rank)

private noncomputable def sweepCutsRegion : VerifiedRegion sweepCuts :=
  let s1 := verified_action(fun u : SweepPrepOut =>
    let x := u.1.1
    (((x.1.1, x.1.2.1), (x.2.1, x.2.2.1, u.2.1, u.2.2, u.1.2.2.2.1)),
      ((x.1, (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2),
        u.1.2.1, u.1.2.2.1, u.1.2.2.2.2) : SweepRest1)))
  let s2 := s1.thenDo (forwardCutKeepRegion.first SweepRest1)
  let s3 := s2.thenDo (verified_action(fun z : (FwdCutInput × List ℕ) × SweepRest1 =>
    let f := z.1.1
    let r := z.2
    (((f.1.1, f.1.2), (f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, r.2.2.2.2)),
      ((r.1, r.2.1, r.2.2.1, r.2.2.2.1, f.2.2.2.2.2, z.1.2) : SweepRest2))))
  let s4 := s3.thenDo (forwardCutKeepRegion.first SweepRest2)
  (s4.thenDo (verified_action(fun z : (FwdCutInput × List ℕ) × SweepRest2 =>
    let f := z.1.1
    let r := z.2
    let x : ThresholdSweepInput :=
      (r.1, (f.2.1, f.2.2.1, r.2.1.1, r.2.1.2.1, r.2.1.2.2.1, r.2.1.2.2.2))
    (((x, r.2.2.1, r.2.2.2.1), (r.2.2.2.2.2, z.1.2)), r.2.2.2.2.1)))).congr (fun _ => rfl)

private theorem sweepCutsRegion_cost (u : SweepPrepOut) :
    sweepCutsRegion.plan.cost u ≤
      2 * ((Nat.log2 (2 * u.1.1.1.1) + 1) * (11 * (u.1.1.1.1 + u.1.1.1.2.1) + 20) +
        13 * u.1.1.1.1 + 7 * u.1.1.1.2.1 + 33) + 3 := by
  let x := u.1.1
  let f1 : FwdCutInput := ((x.1.1, x.1.2.1), (x.2.1, x.2.2.1, u.2.1, u.2.2, u.1.2.2.2.1))
  let f2 : FwdCutInput := ((x.1.1, x.1.2.1), (x.2.1, x.2.2.1, u.2.1, u.2.2, u.1.2.2.2.2))
  have h1 : forwardCutKeepRegion.plan.cost f1 ≤
      (Nat.log2 (2 * u.1.1.1.1) + 1) * (11 * (u.1.1.1.1 + u.1.1.1.2.1) + 20) +
        13 * u.1.1.1.1 + 7 * u.1.1.1.2.1 + 33 :=
    forwardCutKeepRegion_cost f1
  have h2 : forwardCutKeepRegion.plan.cost f2 ≤
      (Nat.log2 (2 * u.1.1.1.1) + 1) * (11 * (u.1.1.1.1 + u.1.1.1.2.1) + 20) +
        13 * u.1.1.1.1 + 7 * u.1.1.1.2.1 + 33 :=
    forwardCutKeepRegion_cost f2
  change (((1 + forwardCutKeepRegion.plan.cost f1) + 1) +
    forwardCutKeepRegion.plan.cost f2) + 1 ≤ _
  omega

/-! ### Stage 3c: Prefix scan and `0/1` indicator array construction -/

private abbrev PrefixScanCtx := (ThresholdSweepInput × ℕ × List ℕ) × (List ℕ × List ℕ)
private abbrev PrefixScanState := ℕ × ℕ × ℕ × ℕ × ℕ

private def prefixScanWork (z : PrefixScanCtx × PrefixScanState) : ℕ :=
  4 * z.1.1.1.1.1 + 3
private instance : Growth prefixScanWork := by unfold prefixScanWork; infer_instance

private theorem prefixScan_cost_le (z : PrefixScanCtx × PrefixScanState) :
    (foldPlan (fun ctx : PrefixScanCtx => ctx.1.1.1.1 - 1) prefixScanStep).cost z ≤
      prefixScanWork z :=
  (foldPlan_cost (fun ctx : PrefixScanCtx => ctx.1.1.1.1 - 1) prefixScanStep z).trans
    (by unfold prefixScanWork; omega)

private noncomputable def prefixScanRegion :
    VerifiedRegion (fun z : PrefixScanCtx × PrefixScanState =>
      (z.1, (List.range (z.1.1.1.1.1 - 1)).foldl (prefixScanStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun ctx : PrefixScanCtx => ctx.1.1.1.1 - 1) prefixScanStep,
    prefixScanWork, prefixScan_cost_le)

private def cutIndEntry (z : (ℕ × ℕ) × List ℕ) (v : ℕ) : ℕ × ℕ :=
  if z.2.getD v 0 < z.1.2 then (1, 0) else (0, 0)
private def cutIndWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth cutIndWork := by unfold cutIndWork; infer_instance

private noncomputable def cutIndRegion :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ =>
      (z, (List.range z.1.1).map (cutIndEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.1) cutIndEntry,
    cutIndWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) cutIndEntry)

private def sweepSelect (z : SweepCutsOut) : (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ) :=
  let n := z.1.1.1.1.1
  let finSt := (List.range (n - 1)).foldl (prefixScanStep z.1) (0, 0, 0, 0, 1)
  let bestJ := finSt.2.2.1
  let cutInd := (List.range n).map (fun v => if z.2.getD v 0 < bestJ then (1, 0) else (0, 0))
  ((finSt.2.1, bestJ, finSt.2.2.2.1, finSt.2.2.2.2), cutInd)

private noncomputable def sweepSelectRegion : VerifiedRegion sweepSelect :=
  let s1 := verified_action(fun z : SweepCutsOut => ((z.1, (0, 0, 0, 0, 1)), z.2))
  let s2 := s1.thenDo (prefixScanRegion.first (List ℕ))
  let s3 := s2.thenDo (verified_action(fun z : (PrefixScanCtx × PrefixScanState) × List ℕ =>
    let n := z.1.1.1.1.1.1
    let st := z.1.2
    (((n, st.2.2.1), z.2), (st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2))))
  let s4 := s3.thenDo (cutIndRegion.first (ℕ × ℕ × ℕ × ℕ))
  (s4.thenDo (verified_action(fun z : (((ℕ × ℕ) × List ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) =>
    (z.2, z.1.2)))).congr (fun _ => rfl)

private theorem sweepSelectRegion_cost (z : SweepCutsOut) :
    sweepSelectRegion.plan.cost z ≤ 7 * z.1.1.1.1.1 + 10 := by
  change ((((1 + (4 * z.1.1.1.1.1 + 3)) + 1) + (3 * z.1.1.1.1.1 + 4)) + 1) ≤ _
  omega

/-- Compiled `O((n + m) log(n + Smax + 2))` word-RAM region for `thresholdSweep`. -/
noncomputable def thresholdSweepRegion : VerifiedRegion thresholdSweep :=
  ((sweepPrepRegion.thenDo sweepCutsRegion).thenDo sweepSelectRegion).congr (fun _ => rfl)

/-- Explicit near-linear cost bound for `thresholdSweepRegion`. -/
theorem thresholdSweepRegion_cost (x : ThresholdSweepInput) :
    thresholdSweepRegion.plan.cost x ≤
      (Nat.log2 x.1.2.2.1 + 1) * (11 * x.1.1 + 20) +
      2 * (Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2.1) + 20) +
      60 * x.1.1 + 21 * x.1.2.1 + 137 := by
  have h1 := sweepPrepRegion_cost x
  have h2 : sweepCutsRegion.plan.cost (sweepPrep x) ≤
      2 * ((Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2.1) + 20) +
        13 * x.1.1 + 7 * x.1.2.1 + 33) + 3 :=
    sweepCutsRegion_cost (sweepPrep x)
  have h3 : sweepSelectRegion.plan.cost (sweepCuts (sweepPrep x)) ≤ 7 * x.1.1 + 10 :=
    sweepSelectRegion_cost (sweepCuts (sweepPrep x))
  change (sweepPrepRegion.plan.cost x + sweepCutsRegion.plan.cost (sweepPrep x)) +
    sweepSelectRegion.plan.cost (sweepCuts (sweepPrep x)) ≤ _
  have hmul : 2 * (Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2.1) + 20) =
      2 * ((Nat.log2 (2 * x.1.1) + 1) * (11 * (x.1.1 + x.1.2.1) + 20)) := Nat.mul_assoc _ _ _
  omega

end BlockFlow.Word.DirectedSpectral
