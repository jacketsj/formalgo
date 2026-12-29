import BlockFlow.Word.Setup.EvalF0
import BlockFlow.Word.Setup.Tables
import BlockFlow.Word.Trial

/-!
# Setup compiled builder: wiring Stages A, B, C, D1, D2 into `build E` and `buildRegion E`

Composes:
1. `pureStage1`: copies `Words` (preserving `x` intact for the first output component) and runs
   `Blocks.buildBlocksRegion` to build `groupSize/Ends/Edges`, `blockSize/Ends/Loads`, `loadSlot`,
   and `CtxMember` rows.
2. `EvalF0.evalF0Region E`: the ONLY `S`-polymorphic call (no `[Loader S]` or `[MetricBound S]`),
   evaluating `|F 0|` sampling words `primal` and `blockHeads`.
3. `pureStage2`: copies `blockHeads` (for both `Ctx` and `Tables`) and runs
   `Cuts.buildCutsRegion` → `Matrix.buildMatrixRegion` → `Tables.buildHeadTailRegion`.
4. Final `ContextLoop.wired` assembles `(x, (((s', (ctxScalars, blockHeads, (mEnds, mFlat))), res), headTail))`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Build

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.FlagRetry.Glue
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Trial
open BlockFlow.Word.Trial.ContextLoop BlockFlow.Word.Trial.HeadCopy
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.EvalF0
open BlockFlow.Word.Setup.Cuts BlockFlow.Word.Setup.Matrix BlockFlow.Word.Setup.Tables

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

abbrev CutWords := List ℕ × List ℕ

abbrev ScaleWords := ℕ × CtxScalars × (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ×
  Tables.HeadScalars × EvalF0.FineWords

abbrev Words := Blocks.StaticWords × Blocks.PointWords × Blocks.StageWords ×
  CutWords × ScaleWords × Lift.ResWords

/-! ## Step 1: Linear-time copy regions for `Words` and sub-structures -/

private theorem rows_len_parts (xs : List Parts) :
    (MachineKit.Control.rows xs).2.length = 2 * xs.length := by
  unfold MachineKit.Control.rows
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    change 2 + 2 * t.length = 2 * (t.length + 1)
    omega

private theorem rows_len_edges (xs : List (ℕ × ℕ × ℕ)) :
    (MachineKit.Control.rows xs).2.length = 3 * xs.length := by
  unfold MachineKit.Control.rows
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    change 3 + 3 * t.length = 3 * (t.length + 1)
    omega

private theorem rows_len_blockHeads (xs : List BlockHead) :
    (MachineKit.Control.rows xs).2.length = 4 * xs.length := by
  unfold MachineKit.Control.rows
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    change 4 + 4 * t.length = 4 * (t.length + 1)
    omega

noncomputable def copyPartsList : VerifiedRegion (fun xs : List Parts => (xs, xs)) :=
  Lift.copyRowList ℕ ℕ

theorem copyPartsList_cost (xs : List Parts) :
    copyPartsList.plan.cost xs = 6 * xs.length + 8 := by
  rw [copyPartsList, Lift.copyRowList_cost, rows_len_parts]
  omega

noncomputable def copyEdgeList : VerifiedRegion (fun xs : List (ℕ × ℕ × ℕ) => (xs, xs)) :=
  Lift.copyRowList ℕ (ℕ × ℕ)

theorem copyEdgeList_cost (xs : List (ℕ × ℕ × ℕ)) :
    copyEdgeList.plan.cost xs = 9 * xs.length + 8 := by
  rw [copyEdgeList, Lift.copyRowList_cost, rows_len_edges]
  omega

noncomputable def copyBlockHeadList : VerifiedRegion (fun xs : List BlockHead => (xs, xs)) :=
  Lift.copyRowList ℕ (ℕ × ℕ × ℕ)

theorem copyBlockHeadList_cost (xs : List BlockHead) :
    copyBlockHeadList.plan.cost xs = 12 * xs.length + 8 := by
  rw [copyBlockHeadList, Lift.copyRowList_cost, rows_len_blockHeads]
  omega

/-- `Blocks.StaticWords` without `inc = (incEnds, incFlat)`. -/
abbrev StaticNoInc := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ ×
  (ℕ × List Parts × List Parts × List Parts)

/-- `Words` without `inc` (`x.1.2.2.2.1`) and `cuts` (`x.2.2.2.1`). -/
abbrev WordsNoIC := StaticNoInc × Blocks.PointWords × Blocks.StageWords ×
  ScaleWords × Lift.ResWords

def staticNoInc (s : Blocks.StaticWords) : StaticNoInc :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.2)

def staticWithInc (s : StaticNoInc) (inc : List ℕ × List ℕ) : Blocks.StaticWords :=
  (s.1, s.2.1, s.2.2.1, inc, s.2.2.2)

def wordsNoIC (x : Words) : WordsNoIC :=
  (staticNoInc x.1, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2)

def wordsWithIC (x : WordsNoIC) (ic : Cuts.IncCuts) : Words :=
  (staticWithInc x.1 ic.1, x.2.1, x.2.2.1, ic.2, x.2.2.2.1, x.2.2.2.2)

noncomputable def copyStaticNoIncRegion : VerifiedRegion (fun x : StaticNoInc => (x, x)) :=
  prodCopy (Lift.scalarCopy (ℕ × ℕ × ℕ × ℕ) rfl)
    (prodCopy copyEdgeList
      (prodCopy natList
        (prodCopy (Lift.scalarCopy ℕ rfl)
          (prodCopy copyPartsList (prodCopy copyPartsList copyPartsList)))))

theorem copyStaticNoIncRegion_cost (x : StaticNoInc) :
    copyStaticNoIncRegion.plan.cost x =
      9 * x.2.1.length + 3 * x.2.2.1.length +
      6 * x.2.2.2.2.1.length + 6 * x.2.2.2.2.2.1.length + 6 * x.2.2.2.2.2.2.length +
      50 := by
  simp only [copyStaticNoIncRegion, prodCopy_cost, Lift.scalarCopy_cost, copyEdgeList_cost,
    copyPartsList_cost]
  change 1 + (9 * x.2.1.length + 8 + (3 * x.2.2.1.length + 4 +
    (1 + (6 * x.2.2.2.2.1.length + 8 +
      (6 * x.2.2.2.2.2.1.length + 8 + (6 * x.2.2.2.2.2.2.length + 8) + 2) + 2) + 2) + 2) + 2) + 2 = _
  omega

noncomputable def copyPointRegion : VerifiedRegion (fun x : Blocks.PointWords => (x, x)) :=
  prodCopy (Lift.scalarCopy ℕ rfl)
    (prodCopy (prodCopy natList (prodCopy natList natList))
      (prodCopy copyPartsList (prodCopy copyPartsList copyPartsList)))

theorem copyPointRegion_cost (x : Blocks.PointWords) :
    copyPointRegion.plan.cost x =
      3 * x.2.1.1.length + 3 * x.2.1.2.1.length + 3 * x.2.1.2.2.length +
      6 * x.2.2.1.length + 6 * x.2.2.2.1.length + 6 * x.2.2.2.2.length + 49 := by
  simp only [copyPointRegion, prodCopy_cost, Lift.scalarCopy_cost, copyPartsList_cost]
  change 1 + ((3 * x.2.1.1.length + 4 +
    (3 * x.2.1.2.1.length + 4 + (3 * x.2.1.2.2.length + 4) + 2) + 2) +
    (6 * x.2.2.1.length + 8 +
      (6 * x.2.2.2.1.length + 8 + (6 * x.2.2.2.2.length + 8) + 2) + 2) + 2) + 2 = _
  omega

noncomputable def copyStageRegion : VerifiedRegion (fun x : Blocks.StageWords => (x, x)) :=
  prodCopy (Lift.scalarCopy (ℕ × ℕ) rfl) copyPartsList

theorem copyStageRegion_cost (x : Blocks.StageWords) :
    copyStageRegion.plan.cost x = 6 * x.2.length + 11 := by
  simp only [copyStageRegion, prodCopy_cost, Lift.scalarCopy_cost, copyPartsList_cost]
  omega

noncomputable def copyWordsNoICRegion : VerifiedRegion (fun x : WordsNoIC => (x, x)) :=
  prodCopy copyStaticNoIncRegion
    (prodCopy copyPointRegion
      (prodCopy copyStageRegion
        (prodCopy (Lift.scalarCopy ScaleWords rfl) (Lift.scalarCopy Lift.ResWords rfl))))

theorem copyWordsNoICRegion_cost (x : WordsNoIC) :
    copyWordsNoICRegion.plan.cost x =
      copyStaticNoIncRegion.plan.cost x.1 + copyPointRegion.plan.cost x.2.1 +
      copyStageRegion.plan.cost x.2.2.1 + 10 := by
  simp only [copyWordsNoICRegion, prodCopy_cost, Lift.scalarCopy_cost]
  omega

/-- Allocate an empty dummy incidence pair `([], [])` in constant work. -/
private noncomputable def emptyIncRegion :
    VerifiedRegion (fun _ : ℕ => (([] : List ℕ), ([] : List ℕ))) :=
  let s1 := verified_action(fun _ : ℕ => (0 : ℕ))
  let s2 := s1.thenDo Cuts.zeroNatRegion
  let s3 := s2.thenDo (Cuts.zeroNatRegion.first (List ℕ))
  (s3.thenDo (verified_action(fun y : (ℕ × List ℕ) × List ℕ => (y.1.2, y.2)))).congr (fun _ => rfl)

private theorem emptyIncRegion_cost (n : ℕ) : emptyIncRegion.plan.cost n = 10 := rfl

/-! ## Step 2: `pureStage1` (wired routing — never copies `inc` or `cuts`) -/

abbrev CtxKeep := CtxScalars × Lift.ResWords × (List ℕ × List CtxMember)

abbrev Stage2Static :=
  StaticNoInc × Blocks.PointWords × Cuts.IncCuts × ScaleWords ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ)

abbrev PureKeep1 := WordsNoIC × CtxKeep × Stage2Static

def pureStage1 (x : Words) : EvalF0.Input × PureKeep1 :=
  let statDummy := staticWithInc (staticNoInc x.1) ([], [])
  let bOut := Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)
  let sc := x.2.2.2.2.1
  let gs := bOut.1.1; let gEnds := bOut.1.2.1; let gEdges := bOut.1.2.2
  let bSz := bOut.2.1.1; let bEnds := bOut.2.1.2.1.1; let bLoads := bOut.2.1.2.1.2
  let lSlot := bOut.2.1.2.2
  let evalIn : EvalF0.Input :=
    (statDummy, x.2.1, x.2.2.1, (sc.1, sc.2.2.1.1, sc.2.2.2.1, sc.2.2.2.2.2),
      (gs, bSz, bEnds, bLoads))
  let ctxKeep : CtxKeep := (sc.2.1, x.2.2.2.2.2, bOut.2.2)
  let st2 : Stage2Static :=
    (staticNoInc x.1, x.2.1, (x.1.2.2.2.1, x.2.2.2.1), sc,
      (gs, gEnds, gEdges), (bSz, bEnds, bLoads, lSlot))
  (evalIn, (wordsNoIC x, ctxKeep, st2))

private noncomputable def copyStaticNoIncPointRegion :
    VerifiedRegion (fun y : StaticNoInc × Blocks.PointWords => (y, y)) :=
  prodCopy copyStaticNoIncRegion copyPointRegion

private noncomputable def copy4NatLists :
    VerifiedRegion (fun y : List ℕ × List ℕ × List ℕ × List ℕ => (y, y)) :=
  prodCopy natList (prodCopy natList (prodCopy natList natList))

private theorem copy4NatLists_cost (y : List ℕ × List ℕ × List ℕ × List ℕ) :
    copy4NatLists.plan.cost y =
      3 * y.1.length + 3 * y.2.1.length + 3 * y.2.2.1.length + 3 * y.2.2.2.length + 22 := by
  simp only [copy4NatLists, prodCopy_cost]
  change 3 * y.1.length + 4 + (3 * y.2.1.length + 4 +
    (3 * y.2.2.1.length + 4 + (3 * y.2.2.2.length + 4) + 2) + 2) + 2 = _
  omega

private abbrev P1Tail := Blocks.StageWords × ScaleWords × Lift.ResWords
private abbrev P1K1 := WordsNoIC × P1Tail × Cuts.IncCuts
private abbrev P1K2 := WordsNoIC × (StaticNoInc × Blocks.PointWords) ×
  Cuts.IncCuts × ScaleWords × Lift.ResWords
private abbrev P1K2a := (StaticNoInc × Blocks.PointWords × Blocks.StageWords) × P1K2
private abbrev P1K3 := Blocks.Input ×
  ((List ℕ × List ℕ) × List ℕ × (List ℕ × List CtxMember)) × P1K2

private def stage1Prep (x : Words) : Blocks.Input × P1K2 :=
  let statDummy := staticWithInc (staticNoInc x.1) ([], [])
  ((statDummy, x.2.1, x.2.2.1),
   (wordsNoIC x, (staticNoInc x.1, x.2.1), (x.1.2.2.2.1, x.2.2.2.1),
    x.2.2.2.2.1, x.2.2.2.2.2))

private def stage1Exec (y : Blocks.Input × P1K2) : EvalF0.Input × PureKeep1 :=
  let bOut := Blocks.buildBlocks y.1
  let k := y.2
  let sc := k.2.2.2.1; let res := k.2.2.2.2
  let gs := bOut.1.1; let gEnds := bOut.1.2.1; let gEdges := bOut.1.2.2
  let bSz := bOut.2.1.1; let bEnds := bOut.2.1.2.1.1; let bLoads := bOut.2.1.2.1.2
  let lSlot := bOut.2.1.2.2
  ((y.1.1, y.1.2.1, y.1.2.2, (sc.1, sc.2.2.1.1, sc.2.2.2.1, sc.2.2.2.2.2),
    (gs, bSz, bEnds, bLoads)),
   (k.1, (sc.2.1, res, bOut.2.2),
    (k.2.1.1, k.2.1.2, k.2.2.1, sc, (gs, gEnds, gEdges), (bSz, bEnds, bLoads, lSlot))))

private noncomputable def stage1PrepRegion : VerifiedRegion stage1Prep :=
  let w0 : Wire (fun x : Words => (wordsNoIC x, ((x.1.2.2.2.1, x.2.2.2.1) : Cuts.IncCuts))) :=
    let w := Wire.id Words
    let s := w.fst
    let sNo := s.fst.pair (s.snd.fst.pair (s.snd.snd.fst.pair s.snd.snd.snd.snd))
    let wNo := sNo.pair (w.snd.fst.pair (w.snd.snd.fst.pair
      (w.snd.snd.snd.snd.fst.pair w.snd.snd.snd.snd.snd)))
    wNo.pair (s.snd.snd.snd.fst.pair w.snd.snd.snd.fst)
  let w2 : Wire (fun y : (WordsNoIC × WordsNoIC) × Cuts.IncCuts =>
      ((y.1.2.1, y.1.2.2.1), ((y.1.1, y.1.2.2.2, y.2) : P1K1))) :=
    let w := Wire.id ((WordsNoIC × WordsNoIC) × Cuts.IncCuts)
    (w.fst.snd.fst.pair w.fst.snd.snd.fst).pair (w.fst.fst.pair (w.fst.snd.snd.snd.pair w.snd))
  let w3 : Wire (fun y :
      ((StaticNoInc × Blocks.PointWords) × (StaticNoInc × Blocks.PointWords)) × P1K1 =>
      (y.1.1.1.1.1,
       (((y.1.1.1, y.1.1.2, y.2.2.1.1),
         (y.2.1, y.1.2, y.2.2.2, y.2.2.1.2.1, y.2.2.1.2.2)) : P1K2a))) :=
    let w := Wire.id (((StaticNoInc × Blocks.PointWords) ×
      (StaticNoInc × Blocks.PointWords)) × P1K1)
    let k1 := w.snd
    let tail := k1.snd.fst
    w.fst.fst.fst.fst.fst.pair
      ((w.fst.fst.fst.pair (w.fst.fst.snd.pair tail.fst)).pair
        (k1.fst.pair (w.fst.snd.pair (k1.snd.snd.pair (tail.snd.fst.pair tail.snd.snd)))))
  let w4 : Wire (fun y : (List ℕ × List ℕ) × P1K2a =>
      ((staticWithInc y.2.1.1 y.1, y.2.1.2.1, y.2.1.2.2), y.2.2)) :=
    let w := Wire.id ((List ℕ × List ℕ) × P1K2a)
    let s := w.snd.fst.fst
    let stat := s.fst.pair (s.snd.fst.pair (s.snd.snd.fst.pair (w.fst.pair s.snd.snd.snd)))
    (stat.pair (w.snd.fst.snd.fst.pair w.snd.fst.snd.snd)).pair w.snd.snd
  let s0 := wired w0 (by unfold w0; wire_nodup)
  let s1 := s0.thenDo (copyWordsNoICRegion.first Cuts.IncCuts)
  let s2 := s1.thenDo (wired w2 (by unfold w2; wire_nodup))
  let s3 := s2.thenDo (copyStaticNoIncPointRegion.first P1K1)
  let s3a := s3.thenDo (wired w3 (by unfold w3; wire_nodup))
  let s3b := s3a.thenDo (emptyIncRegion.first P1K2a)
  (s3b.thenDo (wired w4 (by unfold w4; wire_nodup))).congr (fun _ => rfl)

private noncomputable def stage1ExecRegion : VerifiedRegion stage1Exec :=
  let w6 : Wire (fun y : (Blocks.Input × Blocks.Output) × P1K2 =>
      ((y.1.2.1.1, y.1.2.2.1.1, y.1.2.2.1.2.1.1, y.1.2.2.1.2.1.2),
       (y.1.1, (y.1.2.1.2, y.1.2.2.1.2.2, y.1.2.2.2), y.2))) :=
    let w := Wire.id ((Blocks.Input × Blocks.Output) × P1K2)
    let b := w.fst.snd
    (b.fst.fst.pair (b.snd.fst.fst.pair (b.snd.fst.snd.fst.fst.pair b.snd.fst.snd.fst.snd))).pair
      (w.fst.fst.pair ((b.fst.snd.pair (b.snd.fst.snd.snd.pair b.snd.snd)).pair w.snd))
  let w8 : Wire (fun y :
      ((List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) × P1K3 =>
      let c1 := y.1.1; let c2 := y.1.2
      let inp := y.2.1; let bRest := y.2.2.1; let k := y.2.2.2
      let sc := k.2.2.2.1; let res := k.2.2.2.2
      ((inp.1, inp.2.1, inp.2.2, (sc.1, sc.2.2.1.1, sc.2.2.2.1, sc.2.2.2.2.2), c1),
       (k.1, (sc.2.1, res, bRest.2.2),
        (k.2.1.1, k.2.1.2, k.2.2.1, sc, (c2.1, bRest.1.1, bRest.1.2),
         (c2.2.1, c2.2.2.1, c2.2.2.2, bRest.2.1))))) :=
    let w := Wire.id (((List ℕ × List ℕ × List ℕ × List ℕ) ×
      (List ℕ × List ℕ × List ℕ × List ℕ)) × P1K3)
    let c1 := w.fst.fst; let c2 := w.fst.snd
    let inp := w.snd.fst; let bRest := w.snd.snd.fst; let k := w.snd.snd.snd
    let sc := k.snd.snd.snd.fst; let res := k.snd.snd.snd.snd
    let evalIn := inp.fst.pair (inp.snd.fst.pair (inp.snd.snd.pair
      ((sc.fst.pair (sc.snd.snd.fst.fst.pair (sc.snd.snd.snd.fst.pair sc.snd.snd.snd.snd.snd))).pair c1)))
    let ctxKeep := sc.snd.fst.pair (res.pair bRest.snd.snd)
    let st2 := k.snd.fst.fst.pair (k.snd.fst.snd.pair (k.snd.snd.fst.pair (sc.pair
      ((c2.fst.pair (bRest.fst.fst.pair bRest.fst.snd)).pair
       (c2.snd.fst.pair (c2.snd.snd.fst.pair (c2.snd.snd.snd.pair bRest.snd.fst)))))))
    evalIn.pair (k.fst.pair (ctxKeep.pair st2))
  let s5 := Blocks.buildBlocksRegion.first P1K2
  let s6 := s5.thenDo (wired w6 (by unfold w6; wire_nodup))
  let s7 := s6.thenDo (copy4NatLists.first P1K3)
  (s7.thenDo (wired w8 (by unfold w8; wire_nodup))).congr (fun _ => rfl)

noncomputable def pureStage1Region : VerifiedRegion pureStage1 :=
  (stage1PrepRegion.thenDo stage1ExecRegion).congr (fun _ => rfl)

private theorem thenDo_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    [Loader A] [Layout.MetricBound B]
    {f : A → B} {g : B → C} (a : VerifiedRegion f) (b : VerifiedRegion g) (x : A) :
    (a.thenDo b).plan.cost x = a.plan.cost x + b.plan.cost (f x) := rfl

private theorem first_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    {f : A → B} (a : VerifiedRegion f) (x : A × C) :
    (a.first C).plan.cost x = a.plan.cost x.1 := rfl

private theorem congr_cost {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {f g : A → B} (a : VerifiedRegion f) (h : ∀ x, f x = g x) (x : A) :
    (a.congr h).plan.cost x = a.plan.cost x := rfl

private theorem wired_cost {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {f : A → B} (w : Wire f) (h : w.order.Nodup) (x : A) :
    (wired w h).plan.cost x = 1 := rfl

private theorem bucketIndices_lens (B : ℕ) (keys : List ℕ) :
    let out := Bucket.bucketIndices B keys
    out.1.length = B ∧ out.2.1.length = B ∧ out.2.2.1.length = keys.length := by
  have hcnt : (Bucket.countKeys B keys).length = B := by
    have aux : ∀ k (st : List ℕ),
        ((List.range k).foldl (Bucket.countKeysStep keys) st).length = st.length := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro st
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range k).foldl (Bucket.countKeysStep keys) st
        have hcur : cur.length = st.length := ih st
        unfold Bucket.countKeysStep; simp only [List.length_set, hcur]
    unfold Bucket.countKeys; rw [aux]; simp
  have hpre : (Bucket.prefixStartsEnds (Bucket.countKeys B keys)).2.length = B := by
    have aux : ∀ k (st : List ℕ × List ℕ × ℕ),
        ((List.range k).foldl (Bucket.prefixStep (Bucket.countKeys B keys)) st).2.1.length =
        st.2.1.length := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro st
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range k).foldl (Bucket.prefixStep (Bucket.countKeys B keys)) st
        have hcur : cur.2.1.length = st.2.1.length := ih st
        unfold Bucket.prefixStep; simp only [List.length_set, hcur]
    unfold Bucket.prefixStartsEnds; dsimp only; rw [aux]; simp [hcnt]
  have hsc : ∀ k (st : List ℕ × List ℕ × List ℕ),
      ((List.range k).foldl (Bucket.scatterIdxStep keys) st).2.1.length = st.2.1.length := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro st
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (Bucket.scatterIdxStep keys) st
      have hcur : cur.2.1.length = st.2.1.length := ih st
      unfold Bucket.scatterIdxStep; simp only [List.length_set, hcur]
  unfold Bucket.bucketIndices
  dsimp only
  refine ⟨hcnt, hpre, ?_⟩
  rw [hsc]; simp

private theorem blocks_list_lens (x : Blocks.Input) :
    let b := Blocks.buildBlocks x
    b.1.1.length = x.1.1.2.2.1 ∧
    b.2.1.1.length = x.1.1.2.2.2 ∧
    b.2.1.2.1.1.length = x.1.1.2.2.2 ∧
    b.2.1.2.1.2.length = x.1.2.2.1.length := by
  unfold Blocks.buildBlocks
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (bucketIndices_lens _ _).1
  · exact (bucketIndices_lens _ _).1
  · exact (bucketIndices_lens _ _).2.1
  · exact (bucketIndices_lens _ _).2.2

private theorem stage1PrepRegion_cost (x : Words) :
    stage1PrepRegion.plan.cost x =
      1 + copyWordsNoICRegion.plan.cost (wordsNoIC x) + 1 +
      copyStaticNoIncPointRegion.plan.cost (staticNoInc x.1, x.2.1) + 1 +
      emptyIncRegion.plan.cost x.1.1.1 + 1 := by
  unfold stage1PrepRegion
  rw [congr_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost]
  rw [first_cost, first_cost, first_cost]
  rw [wired_cost, wired_cost, wired_cost, wired_cost]
  rfl

private theorem stage1ExecRegion_cost (y : Blocks.Input × P1K2) :
    stage1ExecRegion.plan.cost y =
      Blocks.buildBlocksRegion.plan.cost y.1 + 1 +
      copy4NatLists.plan.cost
        ((Blocks.buildBlocks y.1).1.1,
         (Blocks.buildBlocks y.1).2.1.1,
         (Blocks.buildBlocks y.1).2.1.2.1.1,
         (Blocks.buildBlocks y.1).2.1.2.1.2) + 1 := by
  unfold stage1ExecRegion
  rw [congr_cost, thenDo_cost, thenDo_cost, thenDo_cost]
  rw [first_cost, first_cost]
  rw [wired_cost, wired_cost]

theorem pureStage1Region_cost (x : Words)
    (hm : x.1.2.1.length = x.1.1.2.1)
    (hJ : x.1.2.2.1.length = x.1.1.2.2.1)
    (hcoeff : x.1.2.2.2.2.2.1.length = x.1.1.2.1)
    (hdem : x.1.2.2.2.2.2.2.1.length = x.1.1.1)
    (hcap : x.1.2.2.2.2.2.2.2.length = x.1.1.2.1)
    (hfl : x.2.1.2.1.1.length = x.1.1.2.1)
    (hsl : x.2.1.2.1.2.1.length = x.1.1.2.1)
    (hld : x.2.1.2.1.2.2.length = x.1.1.2.2.1)
    (hyb : x.2.1.2.2.1.length = x.1.1.1)
    (hyc : x.2.1.2.2.2.1.length = x.1.1.2.1)
    (hyl : x.2.1.2.2.2.2.length = x.1.1.2.2.1)
    (hlin : x.2.2.1.2.length = x.1.1.2.1 + (x.1.1.2.1 + x.1.1.2.2.1)) :
    let n := x.1.1.1; let m := x.1.1.2.1; let J := x.1.1.2.2.1; let K := x.1.1.2.2.2
    pureStage1Region.plan.cost x ≤
      50 * n + 260 * m + 160 * J + 60 * K + 450 := by
  intro n m J K
  have hcw := copyWordsNoICRegion_cost (wordsNoIC x)
  have hcs := copyStaticNoIncRegion_cost (staticNoInc x.1)
  have hcp := copyPointRegion_cost x.2.1
  have hcst := copyStageRegion_cost x.2.2.1
  let statDummy := staticWithInc (staticNoInc x.1) ([], [])
  have hb := Blocks.buildBlocksRegion_cost (statDummy, x.2.1, x.2.2.1) hm hJ
  have hbl := blocks_list_lens (statDummy, x.2.1, x.2.2.1)
  have hc4 := copy4NatLists_cost
    ((Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.2.1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.2.1.2)
  have hcsp : copyStaticNoIncPointRegion.plan.cost (staticNoInc x.1, x.2.1) =
      copyStaticNoIncRegion.plan.cost (staticNoInc x.1) + copyPointRegion.plan.cost x.2.1 + 2 :=
    prodCopy_cost copyStaticNoIncRegion copyPointRegion (staticNoInc x.1, x.2.1)
  unfold pureStage1Region
  rw [congr_cost, thenDo_cost, stage1PrepRegion_cost, stage1ExecRegion_cost, emptyIncRegion_cost]
  have hst1 : (stage1Prep x).1 = (statDummy, x.2.1, x.2.2.1) := rfl
  rw [hst1]
  generalize copyWordsNoICRegion.plan.cost (wordsNoIC x) = cW at hcw ⊢
  generalize copyStaticNoIncPointRegion.plan.cost (staticNoInc x.1, x.2.1) = cSP at hcsp ⊢
  generalize Blocks.buildBlocksRegion.plan.cost (statDummy, x.2.1, x.2.2.1) = cB at hb ⊢
  generalize copy4NatLists.plan.cost
    ((Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.2.1.1,
     (Blocks.buildBlocks (statDummy, x.2.1, x.2.2.1)).2.1.2.1.2) = c4 at hc4 ⊢
  dsimp only [wordsNoIC, staticNoInc, staticWithInc, statDummy] at hcw hcs hcsp hb hbl hc4 ⊢
  omega

/-- Pure `Growth` for `inputMetric (pureStage1 x)`. -/
private theorem pureStage1_metric_growth :
    Growth (fun x : Words => inputMetric (pureStage1 x)) := by
  let ob := Classical.choice (pureStage1Region.code.outputBound
    (ht := pureStage1Region.growth) pureStage1Region.plan.correct)
  let cap := capacity (A := Words) (Loader.reserve (A := Words))
  letI : Growth cap := by unfold cap capacity; infer_instance
  letI := pureStage1Region.growth
  let live (x : Words) := ob.cap.eval (cap x) (pureStage1Region.plan.cost x)
  letI : Growth live := ob.cap.small inferInstance inferInstance
  let b (x : Words) := Layout.width (A := EvalF0.Input × PureKeep1) * live x
  letI : Growth b := by unfold b; infer_instance
  refine Growth.of_le (g := b) (fun x => ?_)
  have hs := ob.size (Loader.sizeOK x)
  have hm := ob.cap.mono (m := cap x) (n := cap x) (i := 0) (j := pureStage1Region.plan.cost x)
    le_rfl (Nat.zero_le _)
  exact Layout.MetricBound.bound (hs.widen hm)

/-! ## Step 3: `pureStage2` (wired routing + Cuts → Matrix → Tables, preserving `(inc, cuts)`) -/

abbrev Stage2In := (List ℕ × List BlockHead) × Stage2Static

def makeCutsIn (st2 : Stage2Static) : CutsIn :=
  let stat := st2.1; let pt := st2.2.1; let ic := st2.2.2.1; let sc := st2.2.2.2.1
  let dims := stat.1
  let n := dims.1; let m := dims.2.1; let J := dims.2.2.1
  let D := stat.2.2.2.1
  let S_pt := pt.1
  let nG := sc.1
  let hN := sc.2.2.2.1.1.1; let hD := sc.2.2.2.1.1.2
  ((n, m, J, D, S_pt, nG, hN, hD),
   stat.2.1, ic.1, pt.2.1,
   (stat.2.2.2.2.2.1, stat.2.2.2.2.2.2, stat.2.2.2.2.1), ic.2)

def makeMatrixIn (st2 : Stage2Static) (cOut : CutsOut) : MatrixIn :=
  let stat := st2.1; let pt := st2.2.1; let ic := st2.2.2.1; let sc := st2.2.2.2.1
  let grp := st2.2.2.2.2.1; let blk := st2.2.2.2.2.2
  let m := stat.1.2.1; let J := stat.1.2.2.1
  let D := stat.2.2.2.1; let nG := sc.1
  let hN := sc.2.2.2.1.1.1; let hD := sc.2.2.2.1.1.2
  let L := ic.2.1.length
  ((m, J, D, nG, hN, hD, L),
   (grp.1, grp.2.1, grp.2.2, stat.2.2.1, blk.1),
   (pt.2.1.1, pt.2.1.2.2, stat.2.2.2.2.1),
   cOut)

def makeTablesIn (primal : List ℕ) (bh : List BlockHead) (st2 : Stage2Static)
    (mOut : MatrixOut) : TablesIn :=
  let stat := st2.1; let ic := st2.2.2.1; let sc := st2.2.2.2.1; let blk := st2.2.2.2.2.2
  let m := stat.1.2.1; let J := stat.1.2.2.1; let K := stat.1.2.2.2
  let L := ic.2.1.length; let nG := sc.1
  ((m, J, K, L, nG), sc.2.2.1.2, sc.2.2.2.2.1, stat.2.1,
   (blk.2.1, blk.2.2.1, blk.2.2.2, blk.1),
   (primal, bh), mOut)

def pureStage2 (y : Stage2In) : List BlockHead × Tables.HeadTail × Cuts.IncCuts :=
  let cKeep := Cuts.buildCutsKeep (makeCutsIn y.2)
  let mOut := Matrix.buildMatrix (makeMatrixIn y.2 cKeep.1)
  let ht := Tables.buildHeadTail (makeTablesIn y.1.1 y.1.2 y.2 mOut)
  (y.1.2, ht, cKeep.2)

private abbrev Copy5 := List (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List Parts × List ℕ

private noncomputable def copy5Region : VerifiedRegion (fun z : Copy5 => (z, z)) :=
  prodCopy copyEdgeList (prodCopy natList (prodCopy natList (prodCopy copyPartsList natList)))

private theorem copy5Region_cost (z : Copy5) :
    copy5Region.plan.cost z =
      9 * z.1.length + 3 * z.2.1.length + 3 * z.2.2.1.length +
      6 * z.2.2.2.1.length + 3 * z.2.2.2.2.length + 36 := by
  simp only [copy5Region, prodCopy_cost, copyEdgeList_cost, copyPartsList_cost]
  change 9 * z.1.length + 8 + (3 * z.2.1.length + 4 + (3 * z.2.2.1.length + 4 +
    (6 * z.2.2.2.1.length + 8 + (3 * z.2.2.2.2.length + 4) + 2) + 2) + 2) + 2 = _
  omega

/-- Tiny 2-array action extracting `L := cuts.1.length` without touching the other arrays. -/
private noncomputable def cutLenRegion : VerifiedRegion (fun c : CutWords => (c.1.length, c)) :=
  verified_action(fun c : CutWords => (c.1.length, c))

private abbrev S2K0 :=
  List BlockHead × List BlockHead × List ℕ ×
  ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × List Parts × List Parts) ×
  (ℕ × List ℕ) × Cuts.IncCuts × ScaleWords × (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ)

private abbrev S2K0b :=
  Copy5 × Copy5 ×
  List BlockHead × List BlockHead × List ℕ ×
  ((ℕ × ℕ × ℕ × ℕ) × List ℕ × ℕ × List Parts × List Parts) ×
  (ℕ × List ℕ) × (List ℕ × List ℕ) × ScaleWords × (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ)

private abbrev S2Keep1 :=
  List BlockHead ×
  ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × Tables.HeadScalars) ×
  (List (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List Parts × List ℕ) ×
  ((List ℕ × List ℕ × List ℕ) × List ℕ × (List ℕ × List ℕ × List ℕ)) ×
  (List ℕ × List BlockHead)

private abbrev S2Keep2 :=
  (List BlockHead × Cuts.IncCuts) ×
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × Tables.HeadScalars) ×
  List (ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List BlockHead)

private def stage2Prep (y : Stage2In) : CutsIn × (List ℕ × S2Keep1) :=
  let st2 := y.2
  let stat := st2.1; let pt := st2.2.1; let ic := st2.2.2.1; let sc := st2.2.2.2.1
  let grp := st2.2.2.2.2.1; let blk := st2.2.2.2.2.2
  let dims := stat.1
  let keep1 : S2Keep1 :=
    (y.1.2, ((dims.2.1, dims.2.2.1, dims.2.2.2, stat.2.2.2.1, sc.1,
        sc.2.2.2.1.1.1, sc.2.2.2.1.1.2, ic.2.1.length), sc.2.2.1.2, sc.2.2.2.2.1),
     (stat.2.1, pt.2.1.1, pt.2.1.2.2, stat.2.2.2.2.1, blk.1),
     (grp, stat.2.2.1, (blk.2.1, blk.2.2.1, blk.2.2.2)), (y.1.1, y.1.2))
  (makeCutsIn st2, (blk.1, keep1))

private def stage2Exec (z : CutsIn × (List ℕ × S2Keep1)) :
    List BlockHead × Tables.HeadTail × Cuts.IncCuts :=
  let cKeep := Cuts.buildCutsKeep z.1
  let bSzTab := z.2.1; let k := z.2.2
  let sc := k.2.1.1; let c2 := k.2.2.1; let gb := k.2.2.2.1
  let matIn : MatrixIn :=
    ((sc.1, sc.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1,
        sc.2.2.2.2.2.2.2),
     (gb.1.1, gb.1.2.1, gb.1.2.2, gb.2.1, c2.2.2.2.2),
     (c2.2.1, c2.2.2.1, c2.2.2.2.1), cKeep.1)
  let mOut := Matrix.buildMatrix matIn
  let tabIn : TablesIn :=
    ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.2.2.2.2, sc.2.2.2.2.1),
     k.2.1.2.1, k.2.1.2.2, c2.1, (gb.2.2.1, gb.2.2.2.1, gb.2.2.2.2, bSzTab),
     k.2.2.2.2, mOut)
  (k.1, Tables.buildHeadTail tabIn, cKeep.2)

set_option maxHeartbeats 1500000 in
private noncomputable def stage2PrepRegion : VerifiedRegion stage2Prep :=
  let w1 : Wire (fun y : Stage2In => (y.1.2, (y.1.1, y.2))) :=
    let w := Wire.id Stage2In
    w.fst.snd.pair (w.fst.fst.pair w.snd)
  let w3 : Wire (fun y : (List BlockHead × List BlockHead) × (List ℕ × Stage2Static) =>
      let st2 := y.2.2; let stat := st2.1; let pt := st2.2.1; let blk := st2.2.2.2.2.2
      ((stat.2.1, pt.2.1.1, pt.2.1.2.2, stat.2.2.2.2.1, blk.1),
       (y.1.1, y.1.2, y.2.1,
        (stat.1, stat.2.2.1, stat.2.2.2.1, stat.2.2.2.2.2.1, stat.2.2.2.2.2.2),
        (pt.1, pt.2.1.2.1), st2.2.2.1, st2.2.2.2.1, st2.2.2.2.2.1,
        (blk.2.1, blk.2.2.1, blk.2.2.2)))) :=
    let w := Wire.id ((List BlockHead × List BlockHead) × (List ℕ × Stage2Static))
    let st2 := w.snd.snd; let stat := st2.fst; let pt := st2.snd.fst; let blk := st2.snd.snd.snd.snd.snd
    let c5 := stat.snd.fst.pair (pt.snd.fst.fst.pair (pt.snd.fst.snd.snd.pair
      (stat.snd.snd.snd.snd.fst.pair blk.fst)))
    let stKeep := stat.fst.pair (stat.snd.snd.fst.pair (stat.snd.snd.snd.fst.pair
      (stat.snd.snd.snd.snd.snd.fst.pair stat.snd.snd.snd.snd.snd.snd)))
    c5.pair (w.fst.fst.pair (w.fst.snd.pair (w.snd.fst.pair (stKeep.pair
      ((pt.fst.pair pt.snd.fst.snd.fst).pair (st2.snd.snd.fst.pair (st2.snd.snd.snd.fst.pair
        (st2.snd.snd.snd.snd.fst.pair (blk.snd.fst.pair (blk.snd.snd.fst.pair blk.snd.snd.snd))))))))))
  let w5a : Wire (fun y : (Copy5 × Copy5) × S2K0 =>
      (y.2.2.2.2.2.2.1.2,
       (y.1.1, y.1.2, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
        y.2.2.2.2.2.2.1.1, y.2.2.2.2.2.2.2))) :=
    let w := Wire.id ((Copy5 × Copy5) × S2K0)
    let k := w.snd
    let ic := k.snd.snd.snd.snd.snd.fst
    ic.snd.pair (w.fst.fst.pair (w.fst.snd.pair
      (k.fst.pair (k.snd.fst.pair (k.snd.snd.fst.pair (k.snd.snd.snd.fst.pair
        (k.snd.snd.snd.snd.fst.pair (ic.fst.pair k.snd.snd.snd.snd.snd.snd))))))))
  let w5b : Wire (fun y : (ℕ × CutWords) × S2K0b =>
      let L := y.1.1; let cuts := y.1.2
      let c1 := y.2.1; let c2 := y.2.2.1
      let bhCtx := y.2.2.2.1; let bhTab := y.2.2.2.2.1; let primal := y.2.2.2.2.2.1
      let st := y.2.2.2.2.2.2.1; let pt := y.2.2.2.2.2.2.2.1
      let inc := y.2.2.2.2.2.2.2.2.1
      let sc := y.2.2.2.2.2.2.2.2.2.1; let grp := y.2.2.2.2.2.2.2.2.2.2.1
      let blk := y.2.2.2.2.2.2.2.2.2.2.2
      let dims := st.1
      let cutsIn : CutsIn :=
        ((dims.1, dims.2.1, dims.2.2.1, st.2.2.1, pt.1, sc.1, sc.2.2.2.1.1.1, sc.2.2.2.1.1.2),
         c1.1, inc, (c1.2.1, pt.2, c1.2.2.1),
         (st.2.2.2.1, st.2.2.2.2, c1.2.2.2.1), cuts)
      let keep1 : S2Keep1 :=
        (bhCtx, ((dims.2.1, dims.2.2.1, dims.2.2.2, st.2.2.1, sc.1,
            sc.2.2.2.1.1.1, sc.2.2.2.1.1.2, L), sc.2.2.1.2, sc.2.2.2.2.1),
         (c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c1.2.2.2.2),
         (grp, st.2.1, blk), (primal, bhTab))
      (cutsIn, (c2.2.2.2.2, keep1))) :=
    let w := Wire.id ((ℕ × CutWords) × S2K0b)
    let L := w.fst.fst; let cuts := w.fst.snd
    let c1 := w.snd.fst; let c2 := w.snd.snd.fst
    let r := w.snd.snd.snd
    let bhCtx := r.fst; let bhTab := r.snd.fst; let primal := r.snd.snd.fst
    let st := r.snd.snd.snd.fst; let pt := r.snd.snd.snd.snd.fst
    let inc := r.snd.snd.snd.snd.snd.fst
    let sc := r.snd.snd.snd.snd.snd.snd.fst
    let grp := r.snd.snd.snd.snd.snd.snd.snd.fst
    let blk := r.snd.snd.snd.snd.snd.snd.snd.snd
    let dims := st.fst
    let cutsIn := (dims.fst.pair (dims.snd.fst.pair (dims.snd.snd.fst.pair
      (st.snd.snd.fst.pair (pt.fst.pair (sc.fst.pair
        (sc.snd.snd.snd.fst.fst.fst.pair sc.snd.snd.snd.fst.fst.snd))))))).pair
      (c1.fst.pair (inc.pair ((c1.snd.fst.pair (pt.snd.pair c1.snd.snd.fst)).pair
        ((st.snd.snd.snd.fst.pair (st.snd.snd.snd.snd.pair c1.snd.snd.snd.fst)).pair cuts))))
    let keep1 := bhCtx.pair
      (((dims.snd.fst.pair (dims.snd.snd.fst.pair (dims.snd.snd.snd.pair
          (st.snd.snd.fst.pair (sc.fst.pair (sc.snd.snd.snd.fst.fst.fst.pair
            (sc.snd.snd.snd.fst.fst.snd.pair L))))))).pair
        (sc.snd.snd.fst.snd.pair sc.snd.snd.snd.snd.fst)).pair
       ((c2.fst.pair (c2.snd.fst.pair (c2.snd.snd.fst.pair (c2.snd.snd.snd.fst.pair c1.snd.snd.snd.snd)))).pair
        ((grp.pair (st.snd.fst.pair blk)).pair (primal.pair bhTab))))
    cutsIn.pair (c2.snd.snd.snd.snd.pair keep1)
  let s1 := wired w1 (by unfold w1; wire_nodup)
  let s2 := s1.thenDo (copyBlockHeadList.first (List ℕ × Stage2Static))
  let s3 := s2.thenDo (wired w3 (by unfold w3; wire_nodup))
  let s4 := s3.thenDo (copy5Region.first S2K0)
  let s5a := s4.thenDo (wired w5a (by unfold w5a; wire_nodup))
  let s5c := s5a.thenDo (cutLenRegion.first S2K0b)
  (s5c.thenDo (wired w5b (by unfold w5b; wire_nodup))).congr (fun _ => rfl)

set_option maxHeartbeats 1200000 in
private noncomputable def stage2ExecRegion : VerifiedRegion stage2Exec :=
  let w7 : Wire (fun y : (CutsOut × Cuts.IncCuts) × (List ℕ × S2Keep1) =>
      let bSzTab := y.2.1; let k := y.2.2
      let sc := k.2.1.1; let c2 := k.2.2.1; let gb := k.2.2.2.1
      let matIn : MatrixIn :=
        ((sc.1, sc.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1,
            sc.2.2.2.2.2.2.2),
         (gb.1.1, gb.1.2.1, gb.1.2.2, gb.2.1, c2.2.2.2.2),
         (c2.2.1, c2.2.2.1, c2.2.2.2.1), y.1.1)
      let keep2 : S2Keep2 :=
        ((k.1, y.1.2), ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.2.2.2.2, sc.2.2.2.2.1),
            k.2.1.2.1, k.2.1.2.2), c2.1,
         (gb.2.2.1, gb.2.2.2.1, gb.2.2.2.2, bSzTab), k.2.2.2.2)
      (matIn, keep2)) :=
    let w := Wire.id ((CutsOut × Cuts.IncCuts) × (List ℕ × S2Keep1))
    let bSzTab := w.snd.fst; let k := w.snd.snd
    let sc := k.snd.fst.fst; let c2 := k.snd.snd.fst; let gb := k.snd.snd.snd.fst
    let matIn := (sc.fst.pair (sc.snd.fst.pair (sc.snd.snd.snd.fst.pair
      (sc.snd.snd.snd.snd.fst.pair (sc.snd.snd.snd.snd.snd.fst.pair
        (sc.snd.snd.snd.snd.snd.snd.fst.pair sc.snd.snd.snd.snd.snd.snd.snd)))))).pair
      ((gb.fst.fst.pair (gb.fst.snd.fst.pair (gb.fst.snd.snd.pair (gb.snd.fst.pair c2.snd.snd.snd.snd)))).pair
       ((c2.snd.fst.pair (c2.snd.snd.fst.pair c2.snd.snd.snd.fst)).pair w.fst.fst))
    let keep2 := (k.fst.pair w.fst.snd).pair
      (((sc.fst.pair (sc.snd.fst.pair (sc.snd.snd.fst.pair
          (sc.snd.snd.snd.snd.snd.snd.snd.pair sc.snd.snd.snd.snd.fst)))).pair
        (k.snd.fst.snd.fst.pair k.snd.fst.snd.snd)).pair
       (c2.fst.pair ((gb.snd.snd.fst.pair (gb.snd.snd.snd.fst.pair (gb.snd.snd.snd.snd.pair bSzTab))).pair
         k.snd.snd.snd.snd)))
    matIn.pair keep2
  let w9 : Wire (fun y : MatrixOut × S2Keep2 =>
      let k := y.2
      ((k.2.1.1, k.2.1.2.1, k.2.1.2.2, k.2.2.1, k.2.2.2.1, k.2.2.2.2, y.1), k.1)) :=
    let w := Wire.id (MatrixOut × S2Keep2)
    let k := w.snd
    (k.snd.fst.fst.pair (k.snd.fst.snd.fst.pair (k.snd.fst.snd.snd.pair
      (k.snd.snd.fst.pair (k.snd.snd.snd.fst.pair (k.snd.snd.snd.snd.pair w.fst)))))).pair k.fst
  let w11 : Wire (fun y : Tables.HeadTail × (List BlockHead × Cuts.IncCuts) =>
      (y.2.1, y.1, y.2.2)) :=
    let w := Wire.id (Tables.HeadTail × (List BlockHead × Cuts.IncCuts))
    w.snd.fst.pair (w.fst.pair w.snd.snd)
  let s6 := Cuts.buildCutsKeepRegion.first (List ℕ × S2Keep1)
  let s7 := s6.thenDo (wired w7 (by unfold w7; wire_nodup))
  let s8 := s7.thenDo (Matrix.buildMatrixRegion.first S2Keep2)
  let s9 := s8.thenDo (wired w9 (by unfold w9; wire_nodup))
  let s10 := s9.thenDo (Tables.buildHeadTailRegion.first (List BlockHead × Cuts.IncCuts))
  (s10.thenDo (wired w11 (by unfold w11; wire_nodup))).congr (fun _ => rfl)

noncomputable def pureStage2Region : VerifiedRegion pureStage2 :=
  (stage2PrepRegion.thenDo stage2ExecRegion).congr (fun y => by
    unfold pureStage2 stage2Prep stage2Exec makeCutsIn makeMatrixIn makeTablesIn
    rfl)

private theorem seq_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    {f : A → B} {g : B → C} (a : VerifiedRegion f) (b : VerifiedRegion g)
    (c : A → ℕ) [Growth c] (hc : ∀ x, a.plan.cost x + b.plan.cost (f x) ≤ c x) (x : A) :
    (seq a b c hc).plan.cost x = a.plan.cost x + b.plan.cost (f x) := rfl

private theorem stage2PrepRegion_cost (y : Stage2In) :
    stage2PrepRegion.plan.cost y =
      1 + copyBlockHeadList.plan.cost y.1.2 + 1 +
      copy5Region.plan.cost
        (y.2.1.2.1, y.2.2.1.2.1.1, y.2.2.1.2.1.2.2, y.2.1.2.2.2.2.1, y.2.2.2.2.2.2.1) + 1 +
      1 + 1 := by
  unfold stage2PrepRegion
  rw [congr_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost]
  rw [first_cost, first_cost, first_cost]
  rw [wired_cost, wired_cost, wired_cost, wired_cost]
  rfl

private theorem stage2ExecRegion_cost (z : CutsIn × (List ℕ × S2Keep1)) :
    let cOut := Cuts.buildCuts z.1
    let bSzTab := z.2.1; let k := z.2.2
    let sc := k.2.1.1; let c2 := k.2.2.1; let gb := k.2.2.2.1
    let matIn : MatrixIn :=
      ((sc.1, sc.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1,
          sc.2.2.2.2.2.2.2),
       (gb.1.1, gb.1.2.1, gb.1.2.2, gb.2.1, c2.2.2.2.2),
       (c2.2.1, c2.2.2.1, c2.2.2.2.1), cOut)
    let mOut := Matrix.buildMatrix matIn
    let tabIn : TablesIn :=
      ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.2.2.2.2, sc.2.2.2.2.1),
       k.2.1.2.1, k.2.1.2.2, c2.1, (gb.2.2.1, gb.2.2.2.1, gb.2.2.2.2, bSzTab),
       k.2.2.2.2, mOut)
    stage2ExecRegion.plan.cost z =
      Cuts.buildCutsKeepRegion.plan.cost z.1 + 1 +
      Matrix.buildMatrixRegion.plan.cost matIn + 1 +
      Tables.buildHeadTailRegion.plan.cost tabIn + 1 := by
  intro cOut bSzTab k sc c2 gb matIn mOut tabIn
  unfold stage2ExecRegion
  rw [congr_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost, thenDo_cost]
  rw [first_cost, first_cost, first_cost]
  rw [wired_cost, wired_cost, wired_cost]
  dsimp only [cOut, Cuts.buildCuts, matIn, mOut, tabIn]

theorem pureStage2Region_cost_exact (y : Stage2In) :
    let st2 := y.2
    let cIn := makeCutsIn st2
    let cOut := Cuts.buildCuts cIn
    let mIn := makeMatrixIn st2 cOut
    let mOut := Matrix.buildMatrix mIn
    let tIn := makeTablesIn y.1.1 y.1.2 st2 mOut
    pureStage2Region.plan.cost y =
      1 + copyBlockHeadList.plan.cost y.1.2 + 1 +
      copy5Region.plan.cost
        (st2.1.2.1, st2.2.1.2.1.1, st2.2.1.2.1.2.2, st2.1.2.2.2.2.1, st2.2.2.2.2.2.1) + 1 +
      1 + 1 +
      (Cuts.buildCutsKeepRegion.plan.cost cIn + 1 +
      Matrix.buildMatrixRegion.plan.cost mIn + 1 +
      Tables.buildHeadTailRegion.plan.cost tIn + 1) := by
  intro st2 cIn cOut mIn mOut tIn
  unfold pureStage2Region
  rw [congr_cost, thenDo_cost, stage2PrepRegion_cost, stage2ExecRegion_cost]
  dsimp only [stage2Prep, cIn, cOut, mIn, mOut, tIn, makeCutsIn, makeMatrixIn, makeTablesIn]

private theorem bucketEntries_flat_len (B : ℕ) (xs : List Bucket.Tagged) :
    (Bucket.bucketEntries B xs).2.2.length = xs.length := by
  have aux : ∀ k (st : List ℕ × List Bucket.Entry),
      ((List.range k).foldl (Bucket.scatterTagStep xs) st).2.length = st.2.length := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (Bucket.scatterTagStep xs) st
      have hcur : cur.2.length = st.2.length := ih st
      unfold Bucket.scatterTagStep
      simp only [List.length_set, hcur]
  unfold Bucket.bucketEntries
  dsimp only
  rw [aux]
  simp

private theorem buildCuts_col_eq_row_len (cIn : CutsIn) :
    (Cuts.buildCuts cIn).2.1.2.2.2.1.length = (Cuts.buildCuts cIn).2.2.2.length := by
  unfold Cuts.buildCuts Cuts.buildCutsKeep Cuts.bucketAndStats Cuts.bucketColsAndStats
    Cuts.expandRowRaw
  dsimp only
  rw [bucketEntries_flat_len]
  unfold Cuts.unpackTagged
  simp only [List.length_map, List.length_range]

private theorem buildMatrix_cutRowFlat (mIn : MatrixIn) :
    (Matrix.buildMatrix mIn).2.2.2.1 = mIn.2.2.2.2.2.2 := rfl

private theorem matrixOut_lens (st2 : Stage2Static) :
    let cOut := Cuts.buildCuts (makeCutsIn st2)
    let mIn := makeMatrixIn st2 cOut
    let mOut := Matrix.buildMatrix mIn
    mOut.2.1.1.length = mIn.1.2.2.2.2.2.2 + mIn.1.2.1 ∧
    mOut.2.1.2.2.length = mOut.2.2.2.1.length + mIn.1.1 + mIn.1.2.1 := by
  intro cOut mIn mOut
  have hcr : cOut.2.1.2.2.2.1.length = cOut.2.2.2.length :=
    buildCuts_col_eq_row_len (makeCutsIn st2)
  unfold mOut Matrix.buildMatrix Matrix.buildMatrixConcat Matrix.buildMatrixPass1
  constructor
  · simp [Matrix.concatColLens]
  · simp only [Matrix.flatMassesList, List.length_map, List.length_range]
    change cOut.2.1.2.2.2.1.length + (mIn.1.1 + mIn.1.2.1) =
      cOut.2.2.2.length + mIn.1.1 + mIn.1.2.1
    omega

private theorem evalF0_blockHeads_len {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (s : S) (inp : EvalF0.Input) :
    (EvalF0.evalF0 E (s, inp)).2.2.length =
      inp.1.1.2.1 + inp.1.1.2.1 + inp.1.1.2.2.2 := by
  unfold EvalF0.evalF0 EvalF0.finishC3 EvalF0.blockHeads EvalF0.blockHeadCount EvalF0.prepC1
  simp

private theorem inputMetric_pair_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  have hfold : ∀ (l : List ℕ) (init k : ℕ), init ≤ k → (∀ n ∈ l, n ≤ k) →
      l.foldr max init ≤ k := by
    intro l
    induction l with
    | nil => intro init k hi _; exact hi
    | cons x l ih =>
      intro init k hi hm
      exact max_le (hm x (by simp)) (ih init k hi (fun n hn => hm n (by simp [hn])))
  unfold inputMetric
  apply hfold
  · change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric a) (length_le_inputMetric b)
  · intro n hn
    change n ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b at hn
    rcases List.mem_append.mp hn with h1 | h2
    · exact (le_inputMetric a h1).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric b h2).trans (Nat.le_add_left _ _)

private theorem growth_of_region_metric {A B : Type} [Layout A] [Layout B]
    [Code A ℕ] [Code B ℕ] [Loader A] [Layout.MetricBound A] [Layout.MetricBound B]
    {f : A → B} (r : VerifiedRegion f) :
    Growth (fun a : A => inputMetric (f a)) := by
  let ob := Classical.choice (r.code.outputBound (ht := r.growth) r.plan.correct)
  let cap := capacity (A := A) (Loader.reserve (A := A))
  letI : Growth cap := by unfold cap capacity; infer_instance
  letI := r.growth
  let live (a : A) := ob.cap.eval (cap a) (r.plan.cost a)
  letI : Growth live := ob.cap.small inferInstance inferInstance
  let b (a : A) := Layout.width (A := B) * live a
  letI : Growth b := by unfold b; infer_instance
  refine Growth.of_le (g := b) (fun a => ?_)
  have hs := ob.size (Loader.sizeOK a)
  have hm := ob.cap.mono (m := cap a) (n := cap a) (i := 0) (j := r.plan.cost a)
    le_rfl (Nat.zero_le _)
  exact Layout.MetricBound.bound (hs.widen hm)

private theorem growth_comp_metric {A B : Type} [Code A ℕ] [Code B ℕ]
    {f : A → B} {g : B → ℕ} (hf : Growth (fun a => inputMetric (f a))) (hg : Growth g) :
    Growth (fun a => g (f a)) := by
  obtain ⟨C1, d1, h1⟩ := hg.bound
  obtain ⟨C2, d2, h2⟩ := hf.bound
  refine ⟨C1 * (C2 + 2) ^ d1, d1 * d2, fun a => ?_⟩
  have hpos : 1 ≤ (inputMetric a + 2) ^ d2 := Nat.one_le_pow d2 _ (by omega)
  have hbase : inputMetric (f a) + 2 ≤ (C2 + 2) * (inputMetric a + 2) ^ d2 := by
    calc inputMetric (f a) + 2
        ≤ C2 * (inputMetric a + 2) ^ d2 + 2 * 1 := by have := h2 a; omega
      _ ≤ C2 * (inputMetric a + 2) ^ d2 + 2 * (inputMetric a + 2) ^ d2 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpos) _
      _ = (C2 + 2) * (inputMetric a + 2) ^ d2 := by ring
  calc g (f a)
      ≤ C1 * (inputMetric (f a) + 2) ^ d1 := h1 (f a)
    _ ≤ C1 * ((C2 + 2) * (inputMetric a + 2) ^ d2) ^ d1 :=
        Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left hbase d1)
    _ = C1 * (C2 + 2) ^ d1 * (inputMetric a + 2) ^ (d1 * d2) := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm d2 d1, Nat.mul_assoc]

private theorem makeCutsIn_metric_growth :
    Growth (fun x : Words => inputMetric (makeCutsIn (pureStage1 x).2.2.2)) := by
  let w : Wire makeCutsIn :=
    let st2 := Wire.id Stage2Static
    let stat := st2.fst; let pt := st2.snd.fst; let ic := st2.snd.snd.fst
    let sc := st2.snd.snd.snd.fst; let dims := stat.fst
    (dims.fst.pair (dims.snd.fst.pair (dims.snd.snd.fst.pair (stat.snd.snd.snd.fst.pair
      (pt.fst.pair (sc.fst.pair (sc.snd.snd.snd.fst.fst.fst.pair sc.snd.snd.snd.fst.fst.snd))))))).pair
      (stat.snd.fst.pair (ic.fst.pair (pt.snd.fst.pair
        ((stat.snd.snd.snd.snd.snd.fst.pair (stat.snd.snd.snd.snd.snd.snd.pair
          stat.snd.snd.snd.snd.fst)).pair ic.snd))))
  have hr : Growth (fun st : Stage2Static => inputMetric (makeCutsIn st)) :=
    growth_of_region_metric (wired w (by unfold w; wire_nodup))
  have hst : Growth (fun x : Words => inputMetric (pureStage1 x).2.2.2) := by
    haveI := pureStage1_metric_growth
    exact Growth.of_le (g := fun x => inputMetric (pureStage1 x)) (fun x =>
      (inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2)).le _)
  exact growth_comp_metric (g := fun st => inputMetric (makeCutsIn st)) hst hr

private theorem cuts_metric_growth :
    Growth (fun x : Words => inputMetric (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))) := by
  have hk : Growth (fun x : Words =>
      inputMetric (Cuts.buildCutsKeep (makeCutsIn (pureStage1 x).2.2.2))) :=
    growth_comp_metric (g := fun c => inputMetric (Cuts.buildCutsKeep c))
      makeCutsIn_metric_growth (growth_of_region_metric Cuts.buildCutsKeepRegion)
  haveI := hk
  exact Growth.of_le (g := fun x =>
      inputMetric (Cuts.buildCutsKeep (makeCutsIn (pureStage1 x).2.2.2))) (fun x =>
    (inferInstance : Growth.MetricPath (fun y : CutsOut × Cuts.IncCuts => y.1)).le _)

/-- A `s`-independent upper bound on `pureStage2Region.plan.cost` after `pureStage1` & `evalF0`. -/
noncomputable def stage2CostCap (x : Words) : ℕ :=
  let st2 := (pureStage1 x).2.2.2
  let cIn := makeCutsIn st2
  let cOut := Cuts.buildCuts cIn
  let mIn := makeMatrixIn st2 cOut
  let m := x.1.1.2.1
  let J := x.1.1.2.2.1
  let K := x.1.1.2.2.2
  let L := x.2.2.2.1.1.length
  let p := L + J
  let q := 2 * m + K
  let cutNnz := cOut.2.2.2.length
  let nnz := cutNnz + m + J
  let H := Nat.clog 2 q
  1 + (12 * (m + m + K) + 8) + 1 +
    copy5Region.plan.cost
      (st2.1.2.1, st2.2.1.2.1.1, st2.2.1.2.1.2.2, st2.1.2.2.2.2.1, st2.2.2.2.2.2.1) + 1 +
    1 + 1 +
    Cuts.buildCutsKeepRegion.plan.cost cIn + 1 +
    Matrix.buildMatrixRegion.plan.cost mIn + 1 +
    (120 * m + 160 * J + 35 * K + 90 * L + 80 * nnz +
      2 * (p + nnz) * H + 6 * Nat.log2 (p + q + p) + 6 * Nat.log2 q + 260) + 1

private theorem pureStage2_le_cap {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (s : S) (x : Words) :
    pureStage2Region.plan.cost
      ((EvalF0.evalF0 E (s, (pureStage1 x).1)).2, (pureStage1 x).2.2.2) ≤
      stage2CostCap x := by
  rw [pureStage2Region_cost_exact]
  rw [copyBlockHeadList_cost, evalF0_blockHeads_len]
  have hml := matrixOut_lens (pureStage1 x).2.2.2
  have ht := Tables.buildHeadTailRegion_cost
    (makeTablesIn (EvalF0.evalF0 E (s, (pureStage1 x).1)).2.1
      (EvalF0.evalF0 E (s, (pureStage1 x).1)).2.2
      (pureStage1 x).2.2.2
      (Matrix.buildMatrix (makeMatrixIn (pureStage1 x).2.2.2
        (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)))))
    hml.1 hml.2
  dsimp only
  generalize Tables.buildHeadTailRegion.plan.cost
    (makeTablesIn (EvalF0.evalF0 E (s, (pureStage1 x).1)).2.1
      (EvalF0.evalF0 E (s, (pureStage1 x).1)).2.2
      (pureStage1 x).2.2.2
      (Matrix.buildMatrix (makeMatrixIn (pureStage1 x).2.2.2
        (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))))) = cHT at ht ⊢
  have hcr : (Matrix.buildMatrix (makeMatrixIn (pureStage1 x).2.2.2
      (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)))).2.2.2.1.length =
      (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length :=
    congrArg List.length (buildMatrix_cutRowFlat _)
  have hdims : (pureStage1 x).1.1.1.2.1 = x.1.1.2.1 ∧
      (pureStage1 x).1.1.1.2.2.2 = x.1.1.2.2.2 ∧
      (pureStage1 x).2.2.2.1.1.2.1 = x.1.1.2.1 ∧
      (pureStage1 x).2.2.2.1.1.2.2.1 = x.1.1.2.2.1 ∧
      (pureStage1 x).2.2.2.1.1.2.2.2 = x.1.1.2.2.2 ∧
      (pureStage1 x).2.2.2.2.2.1.2.1.length = x.2.2.2.1.1.length :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold stage2CostCap
  dsimp only [makeTablesIn] at ht
  rw [hcr, hdims.2.2.1, hdims.2.2.2.1, hdims.2.2.2.2.1, hdims.2.2.2.2.2] at ht
  rw [hdims.1, hdims.2.1]
  dsimp only
  omega

private theorem nat_clog2_le (n : ℕ) : Nat.clog 2 n ≤ n := by
  apply Nat.clog_le_of_le_pow
  exact Nat.lt_two_pow_self.le

private theorem stage2CostCap_growth : Growth stage2CostCap := by
  haveI : Growth (fun x : Words => inputMetric (pureStage1 x)) := pureStage1_metric_growth
  haveI : Growth (fun x : Words => inputMetric (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))) :=
    cuts_metric_growth
  haveI hm : Growth (fun x : Words => x.1.1.2.1) :=
    Growth.comp (fun n : ℕ => n) (fun x : Words => x.1.1.2.1)
      ((inferInstance : Growth.MetricPath (fun x : Words => x.1.1.2.1)).le)
  haveI hJ : Growth (fun x : Words => x.1.1.2.2.1) :=
    Growth.comp (fun n : ℕ => n) (fun x : Words => x.1.1.2.2.1)
      ((inferInstance : Growth.MetricPath (fun x : Words => x.1.1.2.2.1)).le)
  haveI hK : Growth (fun x : Words => x.1.1.2.2.2) :=
    Growth.comp (fun n : ℕ => n) (fun x : Words => x.1.1.2.2.2)
      ((inferInstance : Growth.MetricPath (fun x : Words => x.1.1.2.2.2)).le)
  haveI hL : Growth (fun x : Words => x.2.2.2.1.1.length) :=
    Growth.of_le (g := fun x : Words => inputMetric x) (fun x =>
      (le_inputMetric x.2.2.2.1.1 (by change _ ∈ x.2.2.2.1.1.length :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun x : Words => x.2.2.2.1.1)).le x))
  haveI hcutNnz : Growth (fun x : Words =>
      (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length) :=
    Growth.of_le (g := fun x : Words =>
        inputMetric (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))) (fun x =>
      (le_inputMetric (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2
        (by change _ ∈ (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : CutsOut => y.2.2.2)).le _))
  haveI hcopy5 : Growth (fun x : Words =>
      copy5Region.plan.cost
        ((pureStage1 x).2.2.2.1.2.1, (pureStage1 x).2.2.2.2.1.2.1.1,
         (pureStage1 x).2.2.2.2.1.2.1.2.2, (pureStage1 x).2.2.2.1.2.2.2.2.1,
         (pureStage1 x).2.2.2.2.2.2.2.2.1)) := by
    haveI : Growth (fun x : Words => 30 * inputMetric (pureStage1 x) + 40) := inferInstance
    refine Growth.of_le (g := fun x : Words => 30 * inputMetric (pureStage1 x) + 40) (fun x => ?_)
    rw [copy5Region_cost]
    dsimp only
    have h1 : (pureStage1 x).2.2.2.1.2.1.length ≤ inputMetric (pureStage1 x) :=
      (le_inputMetric _ (by change _ ∈ _ :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2.1.2.1)).le _)
    have h2 : (pureStage1 x).2.2.2.2.1.2.1.1.length ≤ inputMetric (pureStage1 x) :=
      (le_inputMetric _ (by change _ ∈ _ :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2.2.1.2.1.1)).le _)
    have h3 : (pureStage1 x).2.2.2.2.1.2.1.2.2.length ≤ inputMetric (pureStage1 x) :=
      (le_inputMetric _ (by change _ ∈ _ :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2.2.1.2.1.2.2)).le _)
    have h4 : (pureStage1 x).2.2.2.1.2.2.2.2.1.length ≤ inputMetric (pureStage1 x) :=
      (le_inputMetric _ (by change _ ∈ _ :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2.1.2.2.2.2.1)).le _)
    have h5 : (pureStage1 x).2.2.2.2.2.2.2.2.1.length ≤ inputMetric (pureStage1 x) :=
      (le_inputMetric _ (by change _ ∈ _ :: _; simp)).trans
        ((inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.2.2.2.2.2.2.2.2.1)).le _)
    omega
  haveI hcutsCost : Growth (fun x : Words =>
      Cuts.buildCutsKeepRegion.plan.cost (makeCutsIn (pureStage1 x).2.2.2)) :=
    growth_comp_metric (g := Cuts.buildCutsKeepRegion.plan.cost)
      makeCutsIn_metric_growth Cuts.buildCutsKeepRegion.growth
  haveI hmatCost : Growth (fun x : Words =>
      Matrix.buildMatrixRegion.plan.cost
        (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)))) := by
    haveI : Growth (fun x : Words =>
        24 * x.1.1.2.1 + 42 * x.1.1.2.2.1 + 16 * x.2.2.2.1.1.length +
        7 * (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length + 90) := inferInstance
    refine Growth.of_le (g := fun x : Words =>
        24 * x.1.1.2.1 + 42 * x.1.1.2.2.1 + 16 * x.2.2.2.1.1.length +
        7 * (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length + 90) (fun x => ?_)
    have hmc := Matrix.buildMatrixRegion_cost
      (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)))
    dsimp only [makeMatrixIn, pureStage1] at hmc ⊢
    have hcr := buildCuts_col_eq_row_len (makeCutsIn (pureStage1 x).2.2.2)
    dsimp only [pureStage1] at hcr
    rw [hcr] at hmc
    exact hmc
  haveI hclog : Growth (fun x : Words => Nat.clog 2 (2 * x.1.1.2.1 + x.1.1.2.2.2)) :=
    Growth.of_le (g := fun x : Words => 2 * x.1.1.2.1 + x.1.1.2.2.2) (fun x => nat_clog2_le _)
  haveI hlog1 : Growth (fun x : Words =>
      Nat.log2 (x.2.2.2.1.1.length + x.1.1.2.2.1 + (2 * x.1.1.2.1 + x.1.1.2.2.2) +
        (x.2.2.2.1.1.length + x.1.1.2.2.1))) :=
    Growth.of_le (g := fun x : Words =>
        x.2.2.2.1.1.length + x.1.1.2.2.1 + (2 * x.1.1.2.1 + x.1.1.2.2.2) +
          (x.2.2.2.1.1.length + x.1.1.2.2.1))
      (fun _ => Nat.log2_le_self _)
  haveI hlog2 : Growth (fun x : Words => Nat.log2 (2 * x.1.1.2.1 + x.1.1.2.2.2)) :=
    Growth.of_le (g := fun x : Words => 2 * x.1.1.2.1 + x.1.1.2.2.2)
      (fun _ => Nat.log2_le_self _)
  unfold stage2CostCap
  dsimp only
  infer_instance

/-! ## Step 4: Top-level `build E` and `buildRegion E` -/

def build {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (x : S × Words) : Words × Trial.Head (Lift.FullCtx S) :=
  let p1 := pureStage1 x.2
  let cOut := EvalF0.evalF0 E (x.1, p1.1)
  let p2 := pureStage2 (cOut.2, p1.2.2.2)
  let ctx : Lift.FullCtx S := ((cOut.1, (p1.2.2.1.1, p2.1, p1.2.2.1.2.2)), p1.2.2.1.2.1)
  (wordsWithIC p1.2.1 p2.2.2, (ctx, p2.2.1))

theorem build_fst {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (x : S × Words) : (build E x).1 = x.2 := rfl

private def buildPreStage2 {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (x : S × Words) : Stage2In × (S × WordsNoIC × CtxKeep) :=
  let p1 := pureStage1 x.2
  let cOut := EvalF0.evalF0 E (x.1, p1.1)
  ((cOut.2, p1.2.2.2), (cOut.1, p1.2.1, p1.2.2.1))

private noncomputable def buildPreStage2Region {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) : VerifiedRegion (buildPreStage2 E) :=
  let w0 : Wire (fun x : S × Words => (x.2, x.1)) :=
    let w := Wire.id (S × Words); w.snd.pair w.fst
  let w1 : Wire (fun y : (EvalF0.Input × PureKeep1) × S => ((y.2, y.1.1), y.1.2)) :=
    let w := Wire.id ((EvalF0.Input × PureKeep1) × S)
    (w.snd.pair w.fst.fst).pair w.fst.snd
  let w2 : Wire (fun y : EvalF0.Output S × PureKeep1 =>
      ((y.1.2, y.2.2.2), (y.1.1, y.2.1, y.2.2.1))) :=
    let w := Wire.id (EvalF0.Output S × PureKeep1)
    (w.fst.snd.pair w.snd.snd.snd).pair (w.fst.fst.pair (w.snd.fst.pair w.snd.snd.fst))
  let r0 := wired w0 (by unfold w0; wire_nodup)
  letI := pureStage1Region.growth
  letI : Growth (fun x : S × Words => pureStage1Region.plan.cost x.2) :=
    Growth.snd (A := S) pureStage1Region.plan.cost
  let c1 (x : S × Words) := 1 + pureStage1Region.plan.cost x.2
  letI : Growth c1 := by unfold c1; infer_instance
  let r1 := seq r0 (pureStage1Region.first S) c1 (fun _ => le_rfl)
  let c2 (x : S × Words) := c1 x + 1
  letI : Growth c2 := by unfold c2; infer_instance
  let r2 := seq r1 (wired w1 (by unfold w1; wire_nodup)) c2 (fun _ => le_rfl)
  letI : Growth (fun x : S × Words =>
      (EvalF0.evalF0Region E).plan.cost (x.1, (pureStage1 x.2).1)) := by
    obtain ⟨C, d, hE⟩ := (EvalF0.evalF0Region E).growth.bound
    letI := pureStage1_metric_growth
    letI : Growth (fun x : S × Words => inputMetric (pureStage1 x.2)) :=
      Growth.snd (A := S) (fun w => inputMetric (pureStage1 w))
    let g (x : S × Words) := C * (inputMetric x + inputMetric (pureStage1 x.2) + 2) ^ d
    have hg : Growth g := by unfold g; infer_instance
    refine Growth.of_le (g := g) (fun x => ?_)
    have hm1 : inputMetric x.1 ≤ inputMetric x :=
      (inferInstance : Growth.MetricPath (fun x : S × Words => x.1)).le x
    have hm2 : inputMetric (pureStage1 x.2).1 ≤ inputMetric (pureStage1 x.2) :=
      (inferInstance : Growth.MetricPath (fun y : EvalF0.Input × PureKeep1 => y.1)).le _
    have hm := inputMetric_pair_le x.1 (pureStage1 x.2).1
    exact (hE _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))
  let c3 (x : S × Words) := c2 x + (EvalF0.evalF0Region E).plan.cost (x.1, (pureStage1 x.2).1)
  letI : Growth c3 := by unfold c3; infer_instance
  let r3 := seq r2 ((EvalF0.evalF0Region E).first PureKeep1) c3 (fun _ => le_rfl)
  let c4 (x : S × Words) := c3 x + 1
  letI : Growth c4 := by unfold c4; infer_instance
  (seq r3 (wired w2 (by unfold w2; wire_nodup)) c4 (fun _ => le_rfl)).congr (fun _ => rfl)

private theorem buildPreStage2Region_cost {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (x : S × Words) :
    (buildPreStage2Region E).plan.cost x =
      1 + pureStage1Region.plan.cost x.2 + 1 +
      (EvalF0.evalF0Region E).plan.cost (x.1, (pureStage1 x.2).1) + 1 := rfl

set_option maxHeartbeats 1200000 in
-- synthesizing Layout/Code for pureStage2Region.first on (S × WordsNoIC × CtxKeep)
noncomputable def buildRegion {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S) :
    VerifiedRegion (build E) :=
  let w3 : Wire (fun y : (List BlockHead × Tables.HeadTail × Cuts.IncCuts) ×
        (S × WordsNoIC × CtxKeep) =>
      (wordsWithIC y.2.2.1 y.1.2.2,
       (((y.2.1, (y.2.2.2.1, y.1.1, y.2.2.2.2.2)), y.2.2.2.2.1), y.1.2.1))) :=
    let w := Wire.id ((List BlockHead × Tables.HeadTail × Cuts.IncCuts) ×
      (S × WordsNoIC × CtxKeep))
    let s := w.snd.fst
    let xNo := w.snd.snd.fst
    let ck := w.snd.snd.snd
    let ic := w.fst.snd.snd
    let stNo := xNo.fst
    let statFull := stNo.fst.pair (stNo.snd.fst.pair (stNo.snd.snd.fst.pair
      (ic.fst.pair stNo.snd.snd.snd)))
    let xFull := statFull.pair (xNo.snd.fst.pair (xNo.snd.snd.fst.pair
      (ic.snd.pair (xNo.snd.snd.snd.fst.pair xNo.snd.snd.snd.snd))))
    let ctx := (s.pair (ck.fst.pair (w.fst.fst.pair ck.snd.snd))).pair ck.snd.fst
    xFull.pair (ctx.pair w.fst.snd.fst)
  let r4 := buildPreStage2Region E
  letI := r4.growth
  letI := stage2CostCap_growth
  letI : Growth (fun x : S × Words => stage2CostCap x.2) :=
    Growth.snd (A := S) stage2CostCap
  let c5 (x : S × Words) := r4.plan.cost x + stage2CostCap x.2
  letI : Growth c5 := by unfold c5; infer_instance
  let r5 := seq r4 (pureStage2Region.first (S × WordsNoIC × CtxKeep)) c5 (fun x => by
    change r4.plan.cost x + pureStage2Region.plan.cost (buildPreStage2 E x).1 ≤ c5 x
    dsimp only [c5, buildPreStage2]
    exact Nat.add_le_add_left (pureStage2_le_cap E x.1 x.2) _)
  let c6 (x : S × Words) := c5 x + 1
  letI : Growth c6 := by unfold c6; infer_instance
  (seq r5 (wired w3 (by unfold w3; wire_nodup)) c6 (fun x => by
    change r4.plan.cost x + pureStage2Region.plan.cost (buildPreStage2 E x).1 + 1 ≤ c6 x
    dsimp only [c6, c5, buildPreStage2]
    exact Nat.add_le_add_right (Nat.add_le_add_left (pureStage2_le_cap E x.1 x.2) _) 1)).congr
    (fun x => by unfold build buildPreStage2; rfl)

private theorem buildRegion_cost_step {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (x : S × Words) :
    (buildRegion E).plan.cost x =
      (buildPreStage2Region E).plan.cost x +
      pureStage2Region.plan.cost (buildPreStage2 E x).1 + 1 := rfl

private theorem buildRegion_cost_exact {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (E : Evaluator S) (x : S × Words) :
    (buildRegion E).plan.cost x =
      1 + pureStage1Region.plan.cost x.2 + 1 +
      (EvalF0.evalF0Region E).plan.cost (x.1, (pureStage1 x.2).1) + 1 +
      pureStage2Region.plan.cost ((EvalF0.evalF0 E (x.1, (pureStage1 x.2).1)).2,
        (pureStage1 x.2).2.2.2) + 1 := by
  rw [buildRegion_cost_step, buildPreStage2Region_cost]
  dsimp only [buildPreStage2]

/-- Master cost bound for `buildRegion E`: linear in the sparse graph/cut/matrix volume
times `(Nat.clog 2 q + 1)`, plus `O(log2 Z)` for the power table, plus `K * T`. -/
theorem buildRegion_cost {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (T : ℕ) (s : S) (x : Words)
    (hm : x.1.2.1.length = x.1.1.2.1)
    (hJ : x.1.2.2.1.length = x.1.1.2.2.1)
    (hcoeff : x.1.2.2.2.2.2.1.length = x.1.1.2.1)
    (hdem : x.1.2.2.2.2.2.2.1.length = x.1.1.1)
    (hcap : x.1.2.2.2.2.2.2.2.length = x.1.1.2.1)
    (hfl : x.2.1.2.1.1.length = x.1.1.2.1)
    (hsl : x.2.1.2.1.2.1.length = x.1.1.2.1)
    (hld : x.2.1.2.1.2.2.length = x.1.1.2.2.1)
    (hyb : x.2.1.2.2.1.length = x.1.1.1)
    (hyc : x.2.1.2.2.2.1.length = x.1.1.2.1)
    (hyl : x.2.1.2.2.2.2.length = x.1.1.2.2.1)
    (hlin : x.2.2.1.2.length = x.1.1.2.1 + (x.1.1.2.1 + x.1.1.2.2.1))
    (hsum : ((List.range x.1.1.2.2.2).map fun B =>
        Coordinates.read (pureStage1 x).1.2.2.2.2.2.1 B).sum = x.1.1.2.2.1)
    (hT : ∀ B < x.1.1.2.2.2, 0 < Coordinates.read (pureStage1 x).1.2.2.2.2.2.1 B →
      E.region.plan.cost (s, EvalF0.reqOfBlock B
        (EvalF0.makeStaticC2 (pureStage1 x).1
          (Arith.powTable (EvalF0.computeZ (pureStage1 x).1))
          (EvalF0.computeZ (pureStage1 x).1))) ≤ T) :
    let n := x.1.1.1; let m := x.1.1.2.1; let J := x.1.1.2.2.1; let K := x.1.1.2.2.2
    let L := x.2.2.2.1.1.length
    let p := L + J; let q := 2 * m + K
    let cutNnz := (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length
    let nnz := cutNnz + m + J
    (buildRegion E).plan.cost (s, x) ≤
      70 * n + 650 * m + 500 * J + 180 * K + 210 * L +
      24 * Cuts.cutWorkSum n x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2 +
      150 * nnz + 2 * (p + nnz) * Nat.clog 2 q +
      6 * Nat.log2 (p + q + p) + 6 * Nat.log2 q +
      9 * Nat.log2 (EvalF0.computeZ (pureStage1 x).1) +
      K * T + 1300 := by
  intro n m J K L p q cutNnz nnz
  have hp1 := pureStage1Region_cost x hm hJ hcoeff hdem hcap hfl hsl hld hyb hyc hyl hlin
  have hf0 := EvalF0.evalF0Region_cost E T s (pureStage1 x).1 hld hsum hT
  have hc5 := copy5Region_cost
    ((pureStage1 x).2.2.2.1.2.1, (pureStage1 x).2.2.2.2.1.2.1.1,
     (pureStage1 x).2.2.2.2.1.2.1.2.2, (pureStage1 x).2.2.2.1.2.2.2.2.1,
     (pureStage1 x).2.2.2.2.2.2.2.2.1)
  have hbl := blocks_list_lens (staticWithInc (staticNoInc x.1) ([], []), x.2.1, x.2.2.1)
  have hcuts := Cuts.buildCutsKeepRegion_cost (makeCutsIn (pureStage1 x).2.2.2) hm
  have hmat := Matrix.buildMatrixRegion_cost
    (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)))
  have hcr := buildCuts_col_eq_row_len (makeCutsIn (pureStage1 x).2.2.2)
  have hp2 := pureStage2_le_cap E s x
  rw [buildRegion_cost_exact]
  unfold stage2CostCap at hp2
  have h1 : (pureStage1 x).2.2.2.1.2.1.length = m := hm
  have h2 : (pureStage1 x).2.2.2.2.1.2.1.1.length = m := hfl
  have h3 : (pureStage1 x).2.2.2.2.1.2.1.2.2.length = J := hld
  have h4 : (pureStage1 x).2.2.2.1.2.2.2.2.1.length = m := hcoeff
  have h5 : (pureStage1 x).2.2.2.2.2.2.2.2.1.length = K := hbl.2.1
  dsimp only at hp1 hf0 hc5 hcuts hmat hp2 ⊢
  rw [h1, h2, h3, h4, h5] at hc5
  have hmm_cr : (makeMatrixIn (pureStage1 x).2.2.2
      (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))).2.2.2.2.1.2.2.2.1.length = cutNnz :=
    hcr
  rw [hmm_cr] at hmat
  have hmc_n : (makeCutsIn (pureStage1 x).2.2.2).1.1 = n := rfl
  have hmc_m : (makeCutsIn (pureStage1 x).2.2.2).1.2.1 = m := rfl
  have hmc_J : (makeCutsIn (pureStage1 x).2.2.2).1.2.2.1 = J := rfl
  have hmc_L : (makeCutsIn (pureStage1 x).2.2.2).2.2.2.2.2.1.length = L := rfl
  have hmc_w : Cuts.cutWorkSum (makeCutsIn (pureStage1 x).2.2.2).1.1
      (makeCutsIn (pureStage1 x).2.2.2).2.2.1.1
      (makeCutsIn (pureStage1 x).2.2.2).2.2.1.2
      (makeCutsIn (pureStage1 x).2.2.2).2.2.2.2.2.1
      (makeCutsIn (pureStage1 x).2.2.2).2.2.2.2.2.2 =
      Cuts.cutWorkSum n x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2 := rfl
  rw [hmc_w, hmc_n, hmc_m, hmc_J, hmc_L] at hcuts
  have hmm_m : (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))).1.1 = m := rfl
  have hmm_J : (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))).1.2.1 = J := rfl
  have hmm_L : (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))).1.2.2.2.2.2.2 = L := rfl
  rw [hmm_m, hmm_J, hmm_L] at hmat
  have hf_m : (pureStage1 x).1.1.1.2.1 = m := rfl
  have hf_J : (pureStage1 x).1.1.1.2.2.1 = J := rfl
  have hf_K : (pureStage1 x).1.1.1.2.2.2 = K := rfl
  rw [hf_m, hf_J, hf_K] at hf0
  dsimp only [n, m, J, K, L, p, q, cutNnz, nnz] at hf0 hcuts hmat hp1 hp2 hc5 ⊢
  -- Generalize heavy expressions so `omega` works on pure Nat atoms with instant kernel check!
  generalize pureStage1Region.plan.cost x = cP1 at hp1 ⊢
  generalize (EvalF0.evalF0Region E).plan.cost (s, (pureStage1 x).1) = cF0 at hf0 ⊢
  generalize pureStage2Region.plan.cost
    ((EvalF0.evalF0 E (s, (pureStage1 x).1)).2, (pureStage1 x).2.2.2) = cP2 at hp2 ⊢
  generalize copy5Region.plan.cost
    ((pureStage1 x).2.2.2.1.2.1, (pureStage1 x).2.2.2.2.1.2.1.1,
     (pureStage1 x).2.2.2.2.1.2.1.2.2, (pureStage1 x).2.2.2.1.2.2.2.2.1,
     (pureStage1 x).2.2.2.2.2.2.2.2.1) = cC5 at hc5 hp2
  generalize Cuts.buildCutsKeepRegion.plan.cost (makeCutsIn (pureStage1 x).2.2.2) = cCuts at hcuts hp2
  generalize Matrix.buildMatrixRegion.plan.cost
    (makeMatrixIn (pureStage1 x).2.2.2 (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2))) =
    cMat at hmat hp2
  generalize (Cuts.buildCuts (makeCutsIn (pureStage1 x).2.2.2)).2.2.2.length = cNnz at hcuts hmat hp2 ⊢
  generalize Cuts.cutWorkSum x.1.1.1 x.1.2.2.2.1.1 x.1.2.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2 = cWork at hcuts ⊢
  generalize Nat.log2 (EvalF0.computeZ (pureStage1 x).1) = cLogZ at hf0 ⊢
  clear hbl hcr hm hJ hcoeff hdem hcap hfl hsl hld hyb hyc hyl hlin hsum hT
    h1 h2 h3 h4 h5 hmm_cr hmc_n hmc_m hmc_J hmc_L hmc_w hmm_m hmm_J hmm_L hf_m hf_J hf_K
  omega

end BlockFlow.Word.Setup.Build
