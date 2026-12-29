import BlockFlow.Word.Program.Startup.ExitBuild
import BlockFlow.Word.Program.Startup.CheckPrep
import Engine.Library.PublicPowerRegion
import Engine.FlagRetryAdapter.Wire
import MachineKit.VerifiedRegionWork

/-! # Stage 1 `wideStartup`: concrete polynomial word passes, compiled region, and `inputMetric` bound

Constructs the complete `StageRegion.LoopInput SolverCfg Store` using ONLY pre-seeded scale words
(`WideSeeds`) and polynomial word passes (Protocol Rule 6), compiles it to a polymorphic
`VerifiedRegion` over arbitrary `Store` without copying `Store` or `xs`, and proves the
non-circular `inputMetric` upper bound (`wideStartup_metric_le_aux`, independent of `w.metricCap`). -/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.WideStartup

open Engine Engine.Library Engine.FixedGrid Engine.FlagRetry.Glue MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.StartupImpl.Collapse
open BlockFlow.Word.Program.StartupImpl.Tables
open BlockFlow.Word.Program.StartupImpl.ExitBuild

/-! ## 1. Concrete `wideStartupBody` and polymorphic `wideStartupImpl` -/

def loadRawStep (x : ParsedCore) (acc : List ℕ) (e : ℕ) : List ℕ :=
  let row := Coordinates.read x.edges e
  let g := row.2.2.1
  if g < x.J then
    acc.set g (Coordinates.read acc g + row.2.2.2 * shiftedStartNum row)
  else
    acc

def loadRawBuild (x : ParsedCore) : List ℕ :=
  (List.range x.m).foldl (loadRawStep x) (List.replicate x.J 0)

abbrev StartupBody := BlockCursorWords × TrimStatic × BoundaryEnv × SolverCfg

def wideStartupBody (z : ParsedCore × WideSeeds) : StartupBody :=
  let x := z.1
  let w := z.2
  let bp := bPowers w.B
  let B10 := bp.1.2.2.1
  let B25 := bp.2.1.1
  let B35 := bp.2.1.2.1
  let B120 := bp.2.2.1
  let B260 := bp.2.2.2.2.1
  let zp := zPowers w.Z
  let Z2 := zp.1
  let Z4 := zp.2.1
  let Z7 := zp.2.2.1
  let Z388 := zp.2.2.2
  let clogU := Nat.clog 2 (w.unit + 1)
  let colRes := collapseRun (rawGraph x)
  let k := colRes.1
  let col := colRes.2
  let jEdges := joinedEdgesOf x col
  let S := x.U * x.U * B260
  let exitStatic := exitStaticBuild (x, B120, k, jEdges, List.range k)
  let exitParams := exitParamsFromBP x w bp
  let benv : BoundaryEnv := ((w.ell, S), exitStatic, exitParams)
  let edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let grpBkt := bucketBuild (x.J, x.m, edgeGrps)
  let trimCoeff := (List.range x.m).map fun e =>
    (Coordinates.read x.edges e).2.2.2 * x.U * B260
  let trimStatic : TrimStatic := ((x.m, x.J), trimCoeff, edgeGrps, grpBkt.1, grpBkt.2.2)
  let loadRaw := loadRawBuild x
  let primal := (List.range (2 * x.m + x.J)).map fun i =>
    if i < x.m then
      shiftedStartNum (Coordinates.read x.edges i) * x.U * B260
    else if i < 2 * x.m then
      shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * B260
    else
      Coordinates.read loadRaw (i - 2 * x.m) * B260
  let prices := List.replicate (k + x.m + x.J) (0, 0)
  let tauW : FractionWords := (x.Lden, 10 * x.Lnum * (1 + x.U))
  let cFlowW := (List.range x.m).map fun e =>
    (x.U, shiftedStartNum (Coordinates.read x.edges e))
  let cSlackW := (List.range x.m).map fun e =>
    (x.U, shiftedSlackNum (Coordinates.read x.edges e))
  let cLoadW := (List.range x.J).map fun j =>
    (Coordinates.read grpBkt.1 j * (x.U * x.U), Coordinates.read loadRaw j)
  let cursor : BlockCursorWords :=
    ((0, 0, 169 * w.ell), (primal, prices), (tauW, cFlowW, cSlackW, cLoadW))
  let inc := incBuild (k, x.m, jEdges)
  let setupDem := demandBuild (k, x.m, x.edges, jEdges, 1)
  let setupEnds := (List.range x.m).map fun e =>
    let uv := Coordinates.read jEdges e
    (uv.1, uv.2, (Coordinates.read x.edges e).2.2.1)
  let setupBlocks := (List.range x.J).map fun j => Coordinates.read x.blocks j
  let setupCoeff := (List.range x.m).map fun e =>
    ((Coordinates.read x.edges e).2.2.2, 0)
  let setupCap := (List.range x.m).map fun e =>
    (capRawNum (Coordinates.read x.edges e), 0)
  let setupStatic : Setup.StaticWords :=
    ((k, x.m, x.J, x.K), setupEnds, setupBlocks, inc, x.U, setupCoeff, setupDem, setupCap)
  let hierControls : Prepare.Controls :=
    ((B35, w.hierGameExp, w.ell, B25, w.hierWidthPow),
     w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)))
  let hierGraph : ArcRowsWords.Input := (k, x.m, jEdges)
  let paramsStatic : ParamsStatic :=
    ((w.B, x.m, x.J, x.K), (w.quality, w.overlap, x.arity),
     (x.Lnum, x.Lden), (x.eps, x.U), w.floorScale)
  let readoutStatic : ReadoutStatic := ((k, x.m, x.J), jEdges)
  let stepScales : StepScaleWords :=
    ((w.unit, w.Z, 4 * w.unit),
     (w.unit, clogU + 6, 2 ^ 52 * Z388),
     (w.Z, w.Z),
     64 * Z2)
  let resScales : ResScaleWords :=
    ((w.Z, w.Z), (Z7, w.Z, w.Z), (4 * w.unit, Z4, 4 * w.unit))
  let fineScales : FineScaleWords :=
    ((w.unit, w.Z, 4 * w.unit), Z2)
  let cfg : SolverCfg :=
    ((hierControls, hierGraph, (B25, B10)),
     paramsStatic, setupStatic, readoutStatic,
     (stepScales, resScales, fineScales, w.reps))
  (cursor, trimStatic, benv, cfg)

def wideStartupImpl {Store : Type} (inp : Stage1Input Store) : LoopInput SolverCfg Store :=
  let body := wideStartupBody (inp.1, inp.2.1)
  ((inp.2.1.fuel, inp.2.1.metricCap),
    (body.1, (inp.2.2.2, 0), body.2.1, body.2.2.1, body.2.2.2, inp.2.2.1))

/-! ## 2. Compiled `VerifiedRegion` for `wideStartupImpl` (zero aliasing: `exitStaticRegion` runs last) -/

private abbrev WsIn := ParsedCore × WideSeeds

private def wsStep1 (z : WsIn) : ArcRowsWords.Input × ℕ × ℕ × ℕ × WsIn :=
  (rawGraph z.1, z.2.B, z.2.Z, z.2.unit + 1, z)

private def wsStep1Plan : Algorithm wsStep1 :=
  (Algorithm.fillRows (fun z : WsIn => z.1.m)
    (fun z e => (Coordinates.read z.1.edges e).1)).map
    fun p => ((p.1.1.n, p.1.1.m, p.2), p.1.2.B, p.1.2.Z, p.1.2.unit + 1, p.1)

private def wsStep1Fee (z : WsIn) : ℕ := 3 * z.1.m + 10

private theorem wsStep1Plan_cost (z : WsIn) : wsStep1Plan.cost z ≤ wsStep1Fee z := by
  change (z.1.m + 1 + (2 * z.1.m + 3)) + 1 ≤ wsStep1Fee z
  unfold wsStep1Fee; omega

private local instance : MachineKit.Control.Growth wsStep1Fee := by
  unfold wsStep1Fee ParsedCore.m; infer_instance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def wsStep1Code := compile_moving_region(wsStep1Plan.kernel)

private noncomputable def wsStep1Region : VerifiedRegion wsStep1 :=
  VerifiedRegion.ofBound wsStep1Plan wsStep1Code wsStep1Fee wsStep1Plan_cost

private abbrev WsPre := ℕ × ZPowers × BPowers × (ℕ × List ℕ) × WsIn

private noncomputable def wsSwap1 :
    VerifiedRegion (fun p : (ℕ × List ℕ) × ℕ × ℕ × ℕ × WsIn =>
      (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)) :=
  verified_moving_action(fun p : (ℕ × List ℕ) × ℕ × ℕ × ℕ × WsIn =>
    (p.2.1, p.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))

private noncomputable def wsSwap2 :
    VerifiedRegion (fun p : BPowers × (ℕ × List ℕ) × ℕ × ℕ × WsIn =>
      (p.2.2.1, p.1, p.2.1, p.2.2.2.1, p.2.2.2.2)) :=
  verified_moving_action(fun p : BPowers × (ℕ × List ℕ) × ℕ × ℕ × WsIn =>
    (p.2.2.1, p.1, p.2.1, p.2.2.2.1, p.2.2.2.2))

private noncomputable def wsSwap3 :
    VerifiedRegion (fun p : ZPowers × BPowers × (ℕ × List ℕ) × ℕ × WsIn =>
      (p.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.2)) :=
  verified_moving_action(fun p : ZPowers × BPowers × (ℕ × List ℕ) × ℕ × WsIn =>
    (p.2.2.2.1, p.1, p.2.1, p.2.2.1, p.2.2.2.2))

/-! `wsPassA`: builds fresh `jEdges` (for `incRegion`), fresh `edgeGrps` (for `bucketRegion`),
`loadRaw`, and `setupDem` (inlined `demandBuild` at scale 1). Zero aliasing! -/

private abbrev WsPassAOut := IncIn × BucketIn × List ℕ × List Parts × WsPre

private def wsPassAFn (u : WsPre) : WsPassAOut :=
  let k := u.2.2.2.1.1
  let col := u.2.2.2.1.2
  let x := u.2.2.2.2.1
  let jEdges := joinedEdgesOf x col
  let edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let loadRaw := loadRawBuild x
  let setupDem := demandBuild (k, x.m, x.edges, jEdges, 1)
  ((k, x.m, jEdges), (x.J, x.m, edgeGrps), loadRaw, setupDem, u)

private def wsPassAPlan : Algorithm wsPassAFn :=
  let p1 := Algorithm.fillRows (fun u : WsPre => u.2.2.2.2.1.m)
    (fun u e =>
      let row := Coordinates.read u.2.2.2.2.1.edges e
      (Coordinates.read u.2.2.2.1.2 row.1.1, Coordinates.read u.2.2.2.1.2 row.1.2))
  let p2 := Algorithm.fillRows (fun s : WsPre × List (ℕ × ℕ) => s.1.2.2.2.2.1.m)
    (fun s e => (Coordinates.read s.1.2.2.2.2.1.edges e).2.2.1)
  let p3 := Algorithm.appendRowsNat
    (fun s : (WsPre × List (ℕ × ℕ)) × List ℕ => s.1.1.2.2.2.2.1.J) (fun _ => 0)
  let p4 := (Algorithm.rangeFoldKeeping
    (fun (s : (WsPre × List (ℕ × ℕ)) × List ℕ) acc e =>
      loadRawStep s.1.1.2.2.2.2.1 acc e)).prepare
    (fun s : ((WsPre × List (ℕ × ℕ)) × List ℕ) × List ℕ =>
      (s.1.1.1.2.2.2.2.1.m, s.1, s.2))
  let p5 := Algorithm.appendRowsDefault Parts
    (fun s : ((WsPre × List (ℕ × ℕ)) × List ℕ) × List ℕ => s.1.1.1.2.2.2.1.1)
  let p6 := (Algorithm.rangeFoldKeeping
    (fun (s : ((WsPre × List (ℕ × ℕ)) × List ℕ) × List ℕ) acc e =>
      let u := s.1.1.1
      let jEdges := s.1.1.2
      demandScatterStep (u.2.2.2.1.1, u.2.2.2.2.1.m, u.2.2.2.2.1.edges, jEdges, 1) acc e)).prepare
    (fun s : (((WsPre × List (ℕ × ℕ)) × List ℕ) × List ℕ) × List Parts =>
      (s.1.1.1.1.2.2.2.2.1.m, s.1, s.2))
  (((((p1.thenDo p2).thenDo p3).thenDo p4).thenDo p5).thenDo p6).map fun s =>
    let u := s.1.1.1.1
    let jEdges := s.1.1.1.2
    let edgeGrps := s.1.1.2
    let loadRaw := s.1.2
    let setupDem := s.2
    let k := u.2.2.2.1.1
    let x := u.2.2.2.2.1
    ((k, x.m, jEdges), (x.J, x.m, edgeGrps), loadRaw, setupDem, u)

private def wsPassAFee (u : WsPre) : ℕ :=
  11 * u.2.2.2.2.1.m + u.2.2.2.1.1 + u.2.2.2.2.1.J + 35

private theorem wsPassAPlan_cost (u : WsPre) : wsPassAPlan.cost u ≤ wsPassAFee u := by
  change (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.J + 1) +
    (1 + (2 * u.2.2.2.2.1.m + 3 + 1)) +
    (u.2.2.2.1.1 + 1) +
    (1 + (2 * u.2.2.2.2.1.m + 3 + 1)) + 1 ≤ wsPassAFee u
  unfold wsPassAFee; omega

private local instance : MachineKit.Control.Growth wsPassAFee := by
  unfold wsPassAFee ParsedCore.m ParsedCore.J; infer_instance

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def wsPassACode := compile_moving_region(wsPassAPlan.kernel)

private noncomputable def wsPassARegion : VerifiedRegion wsPassAFn :=
  VerifiedRegion.ofBound wsPassAPlan wsPassACode wsPassAFee wsPassAPlan_cost

private noncomputable def wsSwapIncBkt :
    VerifiedRegion (fun p : IncOut × BucketIn × List ℕ × List Parts × WsPre =>
      (p.2.1, p.1, p.2.2)) :=
  verified_moving_action(fun p : IncOut × BucketIn × List ℕ × List Parts × WsPre =>
    (p.2.1, p.1, p.2.2))

private abbrev WsPassBIn := BucketOut × IncOut × List ℕ × List Parts × WsPre
private abbrev WsPassB1Out := BlockCursorWords × TrimStatic × WsPassBIn

/-! `wsPassB1`: builds `cursor` and `trimStatic` (fresh `trimCoeff` and `edgeGrps`, moving
`grpBkt.1` and `grpBkt.2.2` linearly!). Wait: `grpBkt.1` is read for `cLoadW` AND moved into
`trimStatic.2.2.2.1`, which is fine in ONE `Algorithm` because `cLoadW` is a fresh `fillRows`
and `grpBkt.1` is moved once into `trimStatic`! -/

private def wsPassB1Fn (s : WsPassBIn) : WsPassB1Out :=
  let grpBkt := s.1
  let loadRaw := s.2.2.1
  let u := s.2.2.2.2
  let bp := u.2.2.1
  let B260 := bp.2.2.2.2.1
  let k := u.2.2.2.1.1
  let x := u.2.2.2.2.1
  let w := u.2.2.2.2.2
  let edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let trimCoeff := (List.range x.m).map fun e =>
    (Coordinates.read x.edges e).2.2.2 * x.U * B260
  let primal := (List.range (2 * x.m + x.J)).map fun i =>
    if i < x.m then
      shiftedStartNum (Coordinates.read x.edges i) * x.U * B260
    else if i < 2 * x.m then
      shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * B260
    else
      Coordinates.read loadRaw (i - 2 * x.m) * B260
  let prices := List.replicate (k + x.m + x.J) (0, 0)
  let tauW : FractionWords := (x.Lden, 10 * x.Lnum * (1 + x.U))
  let cFlowW := (List.range x.m).map fun e =>
    (x.U, shiftedStartNum (Coordinates.read x.edges e))
  let cSlackW := (List.range x.m).map fun e =>
    (x.U, shiftedSlackNum (Coordinates.read x.edges e))
  let cLoadW := (List.range x.J).map fun j =>
    (Coordinates.read grpBkt.1 j * (x.U * x.U), Coordinates.read loadRaw j)
  let cursor : BlockCursorWords :=
    ((0, 0, 169 * w.ell), (primal, prices), (tauW, cFlowW, cSlackW, cLoadW))
  let grpCountsCopy := (List.range x.J).map fun j => Coordinates.read grpBkt.1 j
  let grpMemsCopy := (List.range x.m).map fun i => Coordinates.read grpBkt.2.2 i
  let trimStatic : TrimStatic := ((x.m, x.J), trimCoeff, edgeGrps, grpCountsCopy, grpMemsCopy)
  (cursor, trimStatic, s)

-- Note: since `grpBkt.1.length = x.J` and `grpBkt.2.2.length = x.m`, we don't even need copies if
-- `wsPassB1Fn` drops `grpBkt` and returns `(cursor, trimStatic, (inc, setupDem, u))`!
-- Even simpler and 0 extra loops! Let's return `(cursor, trimStatic, (s.2.1, s.2.2.2.1, s.2.2.2.2))`!

private abbrev WsPassB1CleanOut := BlockCursorWords × TrimStatic × IncOut × List Parts × WsPre

private def wsPassB1CleanFn (s : WsPassBIn) : WsPassB1CleanOut :=
  let grpBkt := s.1
  let inc := s.2.1
  let loadRaw := s.2.2.1
  let setupDem := s.2.2.2.1
  let u := s.2.2.2.2
  let bp := u.2.2.1
  let B260 := bp.2.2.2.2.1
  let k := u.2.2.2.1.1
  let x := u.2.2.2.2.1
  let w := u.2.2.2.2.2
  let edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let trimCoeff := (List.range x.m).map fun e =>
    (Coordinates.read x.edges e).2.2.2 * x.U * B260
  let primal := (List.range (2 * x.m + x.J)).map fun i =>
    if i < x.m then
      shiftedStartNum (Coordinates.read x.edges i) * x.U * B260
    else if i < 2 * x.m then
      shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * B260
    else
      Coordinates.read loadRaw (i - 2 * x.m) * B260
  let prices := List.replicate (k + x.m + x.J) (0, 0)
  let tauW : FractionWords := (x.Lden, 10 * x.Lnum * (1 + x.U))
  let cFlowW := (List.range x.m).map fun e =>
    (x.U, shiftedStartNum (Coordinates.read x.edges e))
  let cSlackW := (List.range x.m).map fun e =>
    (x.U, shiftedSlackNum (Coordinates.read x.edges e))
  let cLoadW := (List.range x.J).map fun j =>
    (Coordinates.read grpBkt.1 j * (x.U * x.U), Coordinates.read loadRaw j)
  let cursor : BlockCursorWords :=
    ((0, 0, 169 * w.ell), (primal, prices), (tauW, cFlowW, cSlackW, cLoadW))
  let trimStatic : TrimStatic := ((x.m, x.J), trimCoeff, edgeGrps, grpBkt.1, grpBkt.2.2)
  (cursor, trimStatic, inc, setupDem, u)

private def wsPassB1Plan : Algorithm wsPassB1CleanFn :=
  let p0 := Algorithm.fillRows (fun s : WsPassBIn => s.2.2.2.2.2.2.2.2.1.m)
    (fun s e => (Coordinates.read s.2.2.2.2.2.2.2.2.1.edges e).2.2.1)
  let p1 := Algorithm.fillRows (fun t : WsPassBIn × List ℕ => t.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let u := t.1.2.2.2.2
      let x := u.2.2.2.2.1
      let B260 := u.2.2.1.2.2.2.2.1
      (Coordinates.read x.edges e).2.2.2 * x.U * B260)
  let p2 := Algorithm.fillRows
    (fun t : (WsPassBIn × List ℕ) × List ℕ =>
      let x := t.1.1.2.2.2.2.2.2.2.2.1
      2 * x.m + x.J)
    (fun t i =>
      let s := t.1.1
      let loadRaw := s.2.2.1
      let u := s.2.2.2.2
      let x := u.2.2.2.2.1
      let B260 := u.2.2.1.2.2.2.2.1
      if i < x.m then
        shiftedStartNum (Coordinates.read x.edges i) * x.U * B260
      else if i < 2 * x.m then
        shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * B260
      else
        Coordinates.read loadRaw (i - 2 * x.m) * B260)
  let p3 := Algorithm.appendRowsDefault Parts
    (fun t : ((WsPassBIn × List ℕ) × List ℕ) × List ℕ =>
      let u := t.1.1.1.2.2.2.2
      u.2.2.2.1.1 + u.2.2.2.2.1.m + u.2.2.2.2.1.J)
  let p4 := Algorithm.fillRows
    (fun t : (((WsPassBIn × List ℕ) × List ℕ) × List ℕ) × List Parts =>
      t.1.1.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let x := t.1.1.1.1.2.2.2.2.2.2.2.2.1
      (x.U, shiftedStartNum (Coordinates.read x.edges e)))
  let p5 := Algorithm.fillRows
    (fun t : ((((WsPassBIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List FractionWords =>
      t.1.1.1.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let x := t.1.1.1.1.1.2.2.2.2.2.2.2.2.1
      (x.U, shiftedSlackNum (Coordinates.read x.edges e)))
  let p6 := Algorithm.fillRows
    (fun t : (((((WsPassBIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List FractionWords) × List FractionWords =>
      t.1.1.1.1.1.1.2.2.2.2.2.2.2.2.1.J)
    (fun t j =>
      let s := t.1.1.1.1.1.1
      let grpBkt := s.1
      let loadRaw := s.2.2.1
      let x := s.2.2.2.2.2.2.2.2.1
      (Coordinates.read grpBkt.1 j * (x.U * x.U), Coordinates.read loadRaw j))
  ((((((p0.thenDo p1).thenDo p2).thenDo p3).thenDo p4).thenDo p5).thenDo p6).map fun t =>
    let s := t.1.1.1.1.1.1.1
    let edgeGrps := t.1.1.1.1.1.1.2
    let trimCoeff := t.1.1.1.1.1.2
    let primal := t.1.1.1.1.2
    let prices := t.1.1.1.2
    let cFlowW := t.1.1.2
    let cSlackW := t.1.2
    let cLoadW := t.2
    let grpBkt := s.1
    let inc := s.2.1
    let setupDem := s.2.2.2.1
    let u := s.2.2.2.2
    let x := u.2.2.2.2.1
    let w := u.2.2.2.2.2
    let tauW : FractionWords := (x.Lden, 10 * x.Lnum * (1 + x.U))
    (((0, 0, 169 * w.ell), (primal, prices), (tauW, cFlowW, cSlackW, cLoadW)),
     ((x.m, x.J), trimCoeff, edgeGrps, grpBkt.1, grpBkt.2.2),
     inc, setupDem, u)

private def wsPassB1Fee (s : WsPassBIn) : ℕ :=
  let u := s.2.2.2.2
  19 * u.2.2.2.2.1.m + 7 * u.2.2.2.2.1.J + u.2.2.2.1.1 + 45

private theorem wsPassB1Plan_cost (s : WsPassBIn) : wsPassB1Plan.cost s ≤ wsPassB1Fee s := by
  let u := s.2.2.2.2
  change (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (2 * u.2.2.2.2.1.m + u.2.2.2.2.1.J + 1 + (2 * (2 * u.2.2.2.2.1.m + u.2.2.2.2.1.J) + 3)) +
    (u.2.2.2.1.1 + u.2.2.2.2.1.m + u.2.2.2.2.1.J + 1) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.J + 1 + (2 * u.2.2.2.2.1.J + 3)) + 1 ≤ wsPassB1Fee s
  unfold wsPassB1Fee; dsimp only [u]; omega

private local instance : MachineKit.Control.Growth wsPassB1Fee := by
  unfold wsPassB1Fee ParsedCore.m ParsedCore.J; infer_instance

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def wsPassB1Code := compile_moving_region(wsPassB1Plan.kernel)

private noncomputable def wsPassB1Region : VerifiedRegion wsPassB1CleanFn :=
  VerifiedRegion.ofBound wsPassB1Plan wsPassB1Code wsPassB1Fee wsPassB1Plan_cost

/-! `wsPassB2`: builds `setupEnds`, `setupBlocks`, `setupCoeff`, `setupCap`, three fresh `jEdges`
copies (for `hierGraph`, `readoutStatic`, and `exitStaticIn`), `colId = List.range k`, and packs
`(exitStaticIn, ((w.fuel, w.metricCap), 0, (w.ell, S), exitParams, cursor, trimStatic, cfg))`!
Notice `x` is moved ONCE into `exitStaticIn` and NEVER aliased! -/

private abbrev WsPassB2Tail :=
  (ℕ × ℕ) × ℕ × (ℕ × ℕ) × Exit.Params × BlockCursorWords × TrimStatic × SolverCfg

private abbrev WsPassB2Out := ExitStaticIn × WsPassB2Tail

private def wsPassB2Fn (v : WsPassB1CleanOut) : WsPassB2Out :=
  let cursor := v.1
  let trimStatic := v.2.1
  let inc := v.2.2.1
  let setupDem := v.2.2.2.1
  let u := v.2.2.2.2
  let clogU := u.1
  let zp := u.2.1
  let Z2 := zp.1
  let Z4 := zp.2.1
  let Z7 := zp.2.2.1
  let Z388 := zp.2.2.2
  let bp := u.2.2.1
  let B10 := bp.1.2.2.1
  let B25 := bp.2.1.1
  let B35 := bp.2.1.2.1
  let B120 := bp.2.2.1
  let B260 := bp.2.2.2.2.1
  let k := u.2.2.2.1.1
  let col := u.2.2.2.1.2
  let x := u.2.2.2.2.1
  let w := u.2.2.2.2.2
  let S := x.U * x.U * B260
  let exitParams := exitParamsFromBP x w bp
  let jEdges := joinedEdgesOf x col
  let setupEnds := (List.range x.m).map fun e =>
    let uv := Coordinates.read jEdges e
    (uv.1, uv.2, (Coordinates.read x.edges e).2.2.1)
  let setupBlocks := (List.range x.J).map fun j => Coordinates.read x.blocks j
  let setupCoeff := (List.range x.m).map fun e =>
    ((Coordinates.read x.edges e).2.2.2, 0)
  let setupCap := (List.range x.m).map fun e =>
    (capRawNum (Coordinates.read x.edges e), 0)
  let setupStatic : Setup.StaticWords :=
    ((k, x.m, x.J, x.K), setupEnds, setupBlocks, inc, x.U, setupCoeff, setupDem, setupCap)
  let hierControls : Prepare.Controls :=
    ((B35, w.hierGameExp, w.ell, B25, w.hierWidthPow),
     w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)))
  let hierGraph : ArcRowsWords.Input := (k, x.m, jEdges)
  let paramsStatic : ParamsStatic :=
    ((w.B, x.m, x.J, x.K), (w.quality, w.overlap, x.arity),
     (x.Lnum, x.Lden), (x.eps, x.U), w.floorScale)
  let readoutStatic : ReadoutStatic := ((k, x.m, x.J), jEdges)
  let stepScales : StepScaleWords :=
    ((w.unit, w.Z, 4 * w.unit),
     (w.unit, clogU + 6, 2 ^ 52 * Z388),
     (w.Z, w.Z),
     64 * Z2)
  let resScales : ResScaleWords :=
    ((w.Z, w.Z), (Z7, w.Z, w.Z), (4 * w.unit, Z4, 4 * w.unit))
  let fineScales : FineScaleWords :=
    ((w.unit, w.Z, 4 * w.unit), Z2)
  let cfg : SolverCfg :=
    ((hierControls, hierGraph, (B25, B10)),
     paramsStatic, setupStatic, readoutStatic,
     (stepScales, resScales, fineScales, w.reps))
  ((x, B120, k, jEdges, List.range k),
   ((w.fuel, w.metricCap), 0, (w.ell, S), exitParams, cursor, trimStatic, cfg))

private def wsPassB2Plan : Algorithm wsPassB2Fn :=
  let pJ1 := Algorithm.fillRows (fun v : WsPassB1CleanOut => v.2.2.2.2.2.2.2.2.1.m)
    (fun v e =>
      let u := v.2.2.2.2
      let row := Coordinates.read u.2.2.2.2.1.edges e
      (Coordinates.read u.2.2.2.1.2 row.1.1, Coordinates.read u.2.2.2.1.2 row.1.2))
  let pJ2 := Algorithm.fillRows (fun t : WsPassB1CleanOut × List (ℕ × ℕ) => t.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let u := t.1.2.2.2.2
      let row := Coordinates.read u.2.2.2.2.1.edges e
      (Coordinates.read u.2.2.2.1.2 row.1.1, Coordinates.read u.2.2.2.1.2 row.1.2))
  let pJ3 := Algorithm.fillRows
    (fun t : (WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ) => t.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let u := t.1.1.2.2.2.2
      let row := Coordinates.read u.2.2.2.2.1.edges e
      (Coordinates.read u.2.2.2.1.2 row.1.1, Coordinates.read u.2.2.2.1.2 row.1.2))
  let pCol := Algorithm.fillRows
    (fun t : ((WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      t.1.1.1.2.2.2.2.2.2.2.1.1)
    (fun _ i => i)
  let pEnds := Algorithm.fillRows
    (fun t : (((WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ =>
      t.1.1.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e =>
      let jEdges := t.1.1.1.2
      let x := t.1.1.1.1.2.2.2.2.2.2.2.2.1
      let uv := Coordinates.read jEdges e
      (uv.1, uv.2, (Coordinates.read x.edges e).2.2.1))
  let pBlks := Algorithm.fillRows
    (fun t : ((((WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ) × List (ℕ × ℕ × ℕ) =>
      t.1.1.1.1.1.2.2.2.2.2.2.2.2.1.J)
    (fun t j => Coordinates.read t.1.1.1.1.1.2.2.2.2.2.2.2.2.1.blocks j)
  let pCoeff := Algorithm.fillRows
    (fun t : (((((WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ) × List (ℕ × ℕ × ℕ)) × List ℕ =>
      t.1.1.1.1.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e => ((Coordinates.read t.1.1.1.1.1.1.2.2.2.2.2.2.2.2.1.edges e).2.2.2, 0))
  let pCap := Algorithm.fillRows
    (fun t : ((((((WsPassB1CleanOut × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List (ℕ × ℕ)) × List ℕ) × List (ℕ × ℕ × ℕ)) × List ℕ) × List Parts =>
      t.1.1.1.1.1.1.1.2.2.2.2.2.2.2.2.1.m)
    (fun t e => (capRawNum (Coordinates.read t.1.1.1.1.1.1.1.2.2.2.2.2.2.2.2.1.edges e), 0))
  ((((((((pJ1.thenDo pJ2).thenDo pJ3).thenDo pCol).thenDo pEnds).thenDo pBlks).thenDo pCoeff).thenDo pCap).map
    fun t =>
      let v := t.1.1.1.1.1.1.1.1
      let jEdges1 := t.1.1.1.1.1.1.1.2
      let jEdges2 := t.1.1.1.1.1.1.2
      let jEdges3 := t.1.1.1.1.1.2
      let colId := t.1.1.1.1.2
      let setupEnds := t.1.1.1.2
      let setupBlocks := t.1.1.2
      let setupCoeff := t.1.2
      let setupCap := t.2
      let cursor := v.1
      let trimStatic := v.2.1
      let inc := v.2.2.1
      let setupDem := v.2.2.2.1
      let u := v.2.2.2.2
      let clogU := u.1
      let zp := u.2.1
      let Z2 := zp.1
      let Z4 := zp.2.1
      let Z7 := zp.2.2.1
      let Z388 := zp.2.2.2
      let bp := u.2.2.1
      let B10 := bp.1.2.2.1
      let B25 := bp.2.1.1
      let B35 := bp.2.1.2.1
      let B120 := bp.2.2.1
      let B260 := bp.2.2.2.2.1
      let k := u.2.2.2.1.1
      let x := u.2.2.2.2.1
      let w := u.2.2.2.2.2
      let S := x.U * x.U * B260
      let exitParams := exitParamsFromBP x w bp
      let setupStatic : Setup.StaticWords :=
        ((k, x.m, x.J, x.K), setupEnds, setupBlocks, inc, x.U, setupCoeff, setupDem, setupCap)
      let hierControls : Prepare.Controls :=
        ((B35, w.hierGameExp, w.ell, B25, w.hierWidthPow),
         w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)))
      let hierGraph : ArcRowsWords.Input := (k, x.m, jEdges1)
      let paramsStatic : ParamsStatic :=
        ((w.B, x.m, x.J, x.K), (w.quality, w.overlap, x.arity),
         (x.Lnum, x.Lden), (x.eps, x.U), w.floorScale)
      let readoutStatic : ReadoutStatic := ((k, x.m, x.J), jEdges2)
      let stepScales : StepScaleWords :=
        ((w.unit, w.Z, 4 * w.unit),
         (w.unit, clogU + 6, 2 ^ 52 * Z388),
         (w.Z, w.Z),
         64 * Z2)
      let resScales : ResScaleWords :=
        ((w.Z, w.Z), (Z7, w.Z, w.Z), (4 * w.unit, Z4, 4 * w.unit))
      let fineScales : FineScaleWords :=
        ((w.unit, w.Z, 4 * w.unit), Z2)
      let cfg : SolverCfg :=
        ((hierControls, hierGraph, (B25, B10)),
         paramsStatic, setupStatic, readoutStatic,
         (stepScales, resScales, fineScales, w.reps))
      ((x, B120, k, jEdges3, colId),
       ((w.fuel, w.metricCap), 0, (w.ell, S), exitParams, cursor, trimStatic, cfg))).congr fun v => by
    unfold wsPassB2Fn joinedEdgesOf
    dsimp only
    simp only [List.map_id']

private def wsPassB2Fee (v : WsPassB1CleanOut) : ℕ :=
  let u := v.2.2.2.2
  18 * u.2.2.2.2.1.m + 3 * u.2.2.2.1.1 + 3 * u.2.2.2.2.1.J + 50

private theorem wsPassB2Plan_cost (v : WsPassB1CleanOut) : wsPassB2Plan.cost v ≤ wsPassB2Fee v := by
  let u := v.2.2.2.2
  change (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.1.1 + 1 + (2 * u.2.2.2.1.1 + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.J + 1 + (2 * u.2.2.2.2.1.J + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) +
    (u.2.2.2.2.1.m + 1 + (2 * u.2.2.2.2.1.m + 3)) + 1 ≤ wsPassB2Fee v
  unfold wsPassB2Fee; dsimp only [u]; omega

private local instance : MachineKit.Control.Growth wsPassB2Fee := by
  unfold wsPassB2Fee ParsedCore.m ParsedCore.J; infer_instance

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def wsPassB2Code := compile_moving_region(wsPassB2Plan.kernel)

private noncomputable def wsPassB2Region : VerifiedRegion wsPassB2Fn :=
  VerifiedRegion.ofBound wsPassB2Plan wsPassB2Code wsPassB2Fee wsPassB2Plan_cost

private abbrev WsBodyOut := (ℕ × ℕ) × ℕ × StartupBody

private noncomputable def wsPackFinal :
    VerifiedRegion (fun p : Exit.Static × WsPassB2Tail =>
      ((p.2.1, p.2.2.1,
        (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, (p.2.2.2.1, p.1, p.2.2.2.2.1), p.2.2.2.2.2.2.2)) :
        WsBodyOut)) :=
  verified_moving_action(fun p : Exit.Static × WsPassB2Tail =>
    ((p.2.1, p.2.2.1,
      (p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, (p.2.2.2.1, p.1, p.2.2.2.2.1), p.2.2.2.2.2.2.2)) :
      WsBodyOut))

noncomputable def wideStartupBodyHeaderRegion :
    VerifiedRegion (fun z : WsIn => ((z.2.fuel, z.2.metricCap), (0 : ℕ), wideStartupBody z)) :=
  ((((((((((((wsStep1Region.thenDo
    (collapseRegion.first (ℕ × ℕ × ℕ × WsIn))).thenDo
    wsSwap1).thenDo
    (bPowersRegion.first ((ℕ × List ℕ) × ℕ × ℕ × WsIn))).thenDo
    wsSwap2).thenDo
    (zPowersRegion.first (BPowers × (ℕ × List ℕ) × ℕ × WsIn))).thenDo
    wsSwap3).thenDo
    (ceilLogRegion.first (ZPowers × BPowers × (ℕ × List ℕ) × WsIn))).thenDo
    wsPassARegion).thenDo
    (incRegion.first (BucketIn × List ℕ × List Parts × WsPre))).thenDo
    wsSwapIncBkt).thenDo
    (bucketRegion.first (IncOut × List ℕ × List Parts × WsPre))).thenDo
    ((wsPassB1Region.thenDo wsPassB2Region).thenDo
      ((exitStaticRegion.first WsPassB2Tail).thenDo wsPackFinal))) |>.congr fun _ => rfl

private theorem collapseRun_fst_le (g : ArcRowsWords.Input) : (collapseRun g).1 ≤ g.1 + 1 := by
  rw [collapseRun_eq]
  unfold collapseSpecFn
  split_ifs with h
  · dsimp only
    have hle := List.length_filter_le
      (fun u : Fin g.1 => decide ((Digraph.mk
        (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩)
        (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩)).root u ≠ u))
      (List.finRange g.1)
    rw [List.length_finRange] at hle
    omega
  · dsimp only; omega

theorem wideStartupBodyHeaderRegion_cost (z : WsIn) :
    wideStartupBodyHeaderRegion.plan.cost z ≤
      400 * (z.1.n + z.1.m + z.1.J + z.1.K + 1) + 2 * z.2.unit + 10 := by
  set colRes := collapseRun (rawGraph z.1)
  set bp := bPowers z.2.B
  set zp := zPowers z.2.Z
  set clogU := Nat.clog 2 (z.2.unit + 1)
  set pre : WsPre := (clogU, zp, bp, colRes, z)
  set jEdges := joinedEdgesOf z.1 colRes.2
  set edgeGrps := (List.range z.1.m).map fun e => (Coordinates.read z.1.edges e).2.2.1
  set loadRaw := loadRawBuild z.1
  set setupDem := demandBuild (colRes.1, z.1.m, z.1.edges, jEdges, 1)
  set incIn : IncIn := (colRes.1, z.1.m, jEdges)
  set inc := incBuild incIn
  set bktIn : BucketIn := (z.1.J, z.1.m, edgeGrps)
  set grpBkt := bucketBuild bktIn
  set b1In : WsPassBIn := (grpBkt, inc, loadRaw, setupDem, pre)
  set b1Out := wsPassB1CleanFn b1In
  set exIn : ExitStaticIn := (z.1, bp.2.2.1, colRes.1, jEdges, List.range colRes.1)
  have hcost : wideStartupBodyHeaderRegion.plan.cost z =
      wsStep1Fee z +
      collapseRegion.plan.cost (rawGraph z.1) + 1 +
      bPowersRegion.plan.cost z.2.B + 1 +
      zPowersRegion.plan.cost z.2.Z + 1 +
      ceilLogWork (z.2.unit + 1) +
      wsPassAFee pre +
      incRegion.plan.cost incIn + 1 +
      bucketRegion.plan.cost bktIn +
      (wsPassB1Fee b1In + wsPassB2Fee b1Out + (exitStaticRegion.plan.cost exIn + 1)) := by
    simp only [wideStartupBodyHeaderRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, wsStep1Region, wsPassARegion, wsPassB1Region, wsPassB2Region,
      ceilLogRegion, wsSwap1, wsSwap2, wsSwap3, wsSwapIncBkt, wsPackFinal,
      VerifiedRegion.ofBound_cost, VerifiedRegion.action_cost, wsStep1, wsPassAFn, wsPassB2Fn]
    rfl
  rw [hcost]
  have hcol := collapseRegion_cost (rawGraph z.1)
  have hbp := bPowersRegion_cost z.2.B
  have hzp := zPowersRegion_cost z.2.Z
  have hinc := incRegion_cost incIn
  have hbkt := bucketRegion_cost bktIn
  have hex := exitStaticRegion_cost exIn
  have hk := collapseRun_fst_le (rawGraph z.1)
  have hrawLen : (rawGraph z.1).2.2.length = z.1.m := by simp [rawGraph]
  have hrawN : (rawGraph z.1).1 = z.1.n := rfl
  have hrawM : (rawGraph z.1).2.1 = z.1.m := rfl
  have hlog : (z.2.unit + 1).log2 ≤ z.2.unit + 1 :=
    Nat.le_of_lt ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr Nat.lt_two_pow_self)
  rw [hrawLen, hrawN, hrawM] at hcol
  rw [hrawN] at hk
  unfold wsStep1Fee ceilLogWork wsPassAFee wsPassB1Fee wsPassB2Fee
  dsimp only [pre, exIn, bktIn, incIn, b1In, b1Out, wsPassB1CleanFn, colRes, rawGraph] at hcol hbp hzp hex hbkt hinc hk ⊢
  omega

/-! ### Polymorphic `Wire` wrapper preserving `Store` and `xs` without copying -/

private noncomputable def wired {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

private theorem count_rows {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    Layout.count (A := List (A × B)) = 1 := rfl

private theorem take_left_range (s a b : ℕ) : (List.range' s (a + b)).take a = List.range' s a := by
  rw [← List.range'_append_1]
  exact List.take_left' (by simp)

private theorem drop_left_range (s a b : ℕ) :
    (List.range' s (a + b)).drop a = List.range' (s + a) b := by
  rw [← List.range'_append_1]
  exact List.drop_left' (by simp)

private theorem nodup_range1 (s n : ℕ) : (List.range' s n).Nodup := List.nodup_range'

local macro "lwires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Wire.zero, count_pair, count_nat, count_list, count_rows, List.range_eq_range',
      take_range'_min, List.drop_range', List.take_append, List.drop_append,
      List.length_range', take_left_range, drop_left_range, Nat.add_zero, Nat.zero_add,
      List.append_nil, List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

private noncomputable def wStartIn {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    VerifiedRegion (fun inp : Stage1Input Store =>
      (((inp.1, inp.2.1) : WsIn), (inp.2.2.1, inp.2.2.2))) :=
  let w := Wire.id (Stage1Input Store)
  let x := w.fst
  let seeds := w.snd.fst
  let st := w.snd.snd.fst
  let xs := w.snd.snd.snd
  wired ((x.pair seeds).pair (st.pair xs)) (by lwires)

private noncomputable def wStartOut {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    VerifiedRegion (fun p : WsBodyOut × (Store × List ℕ) =>
      ((p.1.1,
        (p.1.2.2.1, (p.2.2, p.1.2.1), p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2, p.2.1)) :
        LoopInput SolverCfg Store)) :=
  let w := Wire.id (WsBodyOut × (Store × List ℕ))
  let hdr := w.fst.fst
  let zero0 := w.fst.snd.fst
  let cur := w.fst.snd.snd.fst
  let trim := w.fst.snd.snd.snd.fst
  let benv := w.fst.snd.snd.snd.snd.fst
  let cfg := w.fst.snd.snd.snd.snd.snd
  let st := w.snd.fst
  let xs := w.snd.snd
  wired (hdr.pair (cur.pair ((xs.pair zero0).pair (trim.pair (benv.pair (cfg.pair st))))))
    (by lwires)

noncomputable def wideStartupRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store] :
    VerifiedRegion (wideStartupImpl (Store := Store)) :=
  ((wStartIn.thenDo (wideStartupBodyHeaderRegion.first (Store × List ℕ))).thenDo wStartOut).congr
    fun _ => rfl

theorem wideStartupRegion_cost {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    (inp : Stage1Input Store) :
    (wideStartupRegion (Store := Store)).plan.cost inp ≤
      420 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + inp.1.edges.length +
        inp.1.demands.length + inp.1.blocks.length + 1) *
        (inp.2.1.ell + inp.2.1.unit + inp.2.1.kappaBits + inp.2.1.widthBase + 1) ^ 1 := by
  have hc : (wideStartupRegion (Store := Store)).plan.cost inp =
      1 + wideStartupBodyHeaderRegion.plan.cost (inp.1, inp.2.1) + 1 := by
    simp only [wideStartupRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, wStartIn, wStartOut, wired, VerifiedRegion.action_cost]
  rw [hc]
  have h1 := wideStartupBodyHeaderRegion_cost (inp.1, inp.2.1)
  dsimp only at h1
  set A := inp.1.n + inp.1.m + inp.1.J + inp.1.K + inp.1.edges.length +
    inp.1.demands.length + inp.1.blocks.length + 1
  set L := inp.2.1.ell + inp.2.1.unit + inp.2.1.kappaBits + inp.2.1.widthBase + 1
  have hA : 1 ≤ A := by omega
  have hL : 1 ≤ L := by omega
  have h2 : 1 + (400 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + 1) + 2 * inp.2.1.unit + 10) + 1 ≤
      420 * A * L := by
    have h400 : 400 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + 1) + 12 ≤ 412 * A := by omega
    have h2u : 2 * inp.2.1.unit ≤ 2 * L := by omega
    nlinarith
  rw [pow_one]
  omega

/-! ## 3. Non-circular `inputMetric` upper bound (`wideStartup_metric_le_aux`) -/

private theorem foldr_max_le {words : List ℕ} {init M : ℕ}
    (hi : init ≤ M) (hm : ∀ a ∈ words, a ≤ M) : words.foldr max init ≤ M := by
  induction words with
  | nil => exact hi
  | cons a rest ih =>
    exact Nat.max_le.mpr ⟨hm a List.mem_cons_self, ih fun b hb => hm b (List.mem_cons_of_mem _ hb)⟩

private theorem metric_nat_le (n : ℕ) : inputMetric n ≤ n + 1 := by
  change ([n] : List ℕ).foldr max ([n] : List ℕ).length ≤ n + 1
  simp

private theorem metric_nat_ge (n : ℕ) : n ≤ inputMetric n :=
  le_inputMetric n (by change n ∈ ([n] : List ℕ); simp)

private theorem metric_pair_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  have hla := length_le_inputMetric a
  have hlb := length_le_inputMetric b
  change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).foldr max
    (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
  apply foldr_max_le
  · rw [List.length_append]; omega
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact (le_inputMetric a h).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric b h).trans (Nat.le_add_left _ _)

private theorem metric_fst_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (a : A) (b : B) :
    inputMetric a ≤ inputMetric (a, b) := by
  change (Code.encode (Value := ℕ) a).foldr max (Code.encode (Value := ℕ) a).length ≤ _
  apply foldr_max_le
  · have hlen := length_le_inputMetric (a, b)
    change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _ at hlen
    rw [List.length_append] at hlen; omega
  · intro w hw
    exact le_inputMetric (a, b) (by
      change w ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b
      exact List.mem_append_left _ hw)

private theorem metric_snd_le {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (a : A) (b : B) :
    inputMetric b ≤ inputMetric (a, b) := by
  change (Code.encode (Value := ℕ) b).foldr max (Code.encode (Value := ℕ) b).length ≤ _
  apply foldr_max_le
  · have hlen := length_le_inputMetric (a, b)
    change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _ at hlen
    rw [List.length_append] at hlen; omega
  · intro w hw
    exact le_inputMetric (a, b) (by
      change w ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b
      exact List.mem_append_right _ hw)

private theorem metric_list_le {A : Type} [Formalgo.Code A ℕ] (xs : List A) (M : ℕ)
    (h : ∀ a ∈ xs, inputMetric a ≤ M) :
    inputMetric xs ≤ (xs.length + 1) * (M + 1) := by
  change (xs.length :: xs.flatMap (Code.encode (Value := ℕ))).foldr max
    (xs.length :: xs.flatMap (Code.encode (Value := ℕ))).length ≤ _
  have hflen : (xs.flatMap (Code.encode (Value := ℕ))).length ≤ xs.length * M := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := (length_le_inputMetric a).trans (h a List.mem_cons_self)
      have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      nlinarith
  apply foldr_max_le
  · simp only [List.length_cons]; nlinarith
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · nlinarith
    · rw [List.mem_flatMap] at hw
      obtain ⟨a, ha, hwa⟩ := hw
      have := (le_inputMetric a hwa).trans (h a ha)
      nlinarith

private theorem metric_mem_le {A : Type} [Formalgo.Code A ℕ] {xs : List A} {a : A} (ha : a ∈ xs) :
    inputMetric a ≤ inputMetric xs := by
  change (Code.encode (Value := ℕ) a).foldr max (Code.encode (Value := ℕ) a).length ≤ _
  apply foldr_max_le
  · have hlen := length_le_inputMetric xs
    change (xs.length :: xs.flatMap (Code.encode (Value := ℕ))).length ≤ _ at hlen
    have hsub : (Code.encode (Value := ℕ) a).length ≤ (xs.flatMap (Code.encode (Value := ℕ))).length := by
      clear hlen
      induction xs with
      | nil => cases ha
      | cons b rest ih =>
        simp only [List.flatMap_cons, List.length_append]
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact Nat.le_add_right _ _
        · exact (ih hrest).trans (Nat.le_add_left _ _)
    simp only [List.length_cons] at hlen
    omega
  · intro w hw
    exact le_inputMetric xs (by
      change w ∈ xs.length :: xs.flatMap (Code.encode (Value := ℕ))
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, hw⟩))

private theorem metric_list_nat_le (xs : List ℕ) (M : ℕ) (h : ∀ a ∈ xs, a ≤ M) :
    inputMetric xs ≤ (xs.length + 1) * (M + 2) :=
  metric_list_le xs (M + 1) (fun a ha => (metric_nat_le a).trans (Nat.add_le_add_right (h a ha) 1))

private theorem metric_list_pair_nat_le (xs : List (ℕ × ℕ)) (M : ℕ)
    (h : ∀ p ∈ xs, p.1 ≤ M ∧ p.2 ≤ M) :
    inputMetric xs ≤ (xs.length + 1) * (2 * M + 3) :=
  metric_list_le xs (2 * M + 2) fun p hp => by
    have ⟨h1, h2⟩ := h p hp
    exact (metric_pair_le p.1 p.2).trans (by
      have := metric_nat_le p.1; have := metric_nat_le p.2; omega)

private theorem metric_list_triple_nat_le (xs : List (ℕ × ℕ × ℕ)) (M : ℕ)
    (h : ∀ p ∈ xs, p.1 ≤ M ∧ p.2.1 ≤ M ∧ p.2.2 ≤ M) :
    inputMetric xs ≤ (xs.length + 1) * (3 * M + 4) :=
  metric_list_le xs (3 * M + 3) fun p hp => by
    rcases p with ⟨a, b, c⟩
    have ⟨h1, h2, h3⟩ := h (a, b, c) hp
    dsimp only at h1 h2 h3
    have := metric_pair_le a (b, c)
    have := metric_pair_le b c
    have := metric_nat_le a; have := metric_nat_le b; have := metric_nat_le c
    omega

private theorem metric_map_range_nat_le (n M : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i ≤ M) :
    inputMetric ((List.range n).map f) ≤ (n + 1) * (M + 2) := by
  have h1 := metric_list_nat_le ((List.range n).map f) M (fun a ha => by
    rw [List.mem_map] at ha; obtain ⟨i, hi, rfl⟩ := ha
    exact h i (List.mem_range.mp hi))
  simpa using h1

private theorem metric_map_range_pair_le (n M : ℕ) (f : ℕ → ℕ × ℕ)
    (h : ∀ i < n, (f i).1 ≤ M ∧ (f i).2 ≤ M) :
    inputMetric ((List.range n).map f) ≤ (n + 1) * (2 * M + 3) := by
  have h1 := metric_list_pair_nat_le ((List.range n).map f) M (fun p hp => by
    rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
    exact h i (List.mem_range.mp hi))
  simpa using h1

private theorem metric_map_range_triple_le (n M : ℕ) (f : ℕ → ℕ × ℕ × ℕ)
    (h : ∀ i < n, (f i).1 ≤ M ∧ (f i).2.1 ≤ M ∧ (f i).2.2 ≤ M) :
    inputMetric ((List.range n).map f) ≤ (n + 1) * (3 * M + 4) := by
  have h1 := metric_list_triple_nat_le ((List.range n).map f) M (fun p hp => by
    rw [List.mem_map] at hp; obtain ⟨i, hi, rfl⟩ := hp
    exact h i (List.mem_range.mp hi))
  simpa using h1

private theorem mem_read_or_default {A : Type} [Inhabited A] (xs : List A) (i : ℕ) :
    Coordinates.read xs i ∈ xs ∨ Coordinates.read xs i = default := by
  unfold Coordinates.read
  cases h : xs[i]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

private theorem read_nat_le_of_mem {xs : List ℕ} {M : ℕ} (h : ∀ a ∈ xs, a ≤ M) (i : ℕ) :
    Coordinates.read xs i ≤ M := by
  rcases mem_read_or_default xs i with hm | hd
  · exact h _ hm
  · rw [hd]; exact Nat.zero_le _

private theorem read_parts_le_of_mem {xs : List Parts} {M : ℕ}
    (h : ∀ p ∈ xs, p.1 ≤ M ∧ p.2 ≤ M) (i : ℕ) :
    (Coordinates.read xs i).1 ≤ M ∧ (Coordinates.read xs i).2 ≤ M := by
  rcases mem_read_or_default xs i with hm | hd
  · exact h _ hm
  · rw [hd]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem mem_set_or {A : Type} (xs : List A) (i : ℕ) (v a : A) (h : a ∈ xs.set i v) :
    a ∈ xs ∨ a = v := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨j, hj, rfl⟩ := h
  by_cases hji : j = i
  · right; subst hji; simp [List.getElem_set_self]
  · left; rw [List.getElem_set_ne (Ne.symm hji)]
    exact List.getElem_mem (by simpa using hj)

private theorem parsedEdge_bound (e : ParsedEdge) (M : ℕ) (he : inputMetric e ≤ M) :
    e.1.1 ≤ M ∧ e.1.2 ≤ M ∧
    e.2.1.1.1 ≤ M ∧ e.2.1.1.2 ≤ M ∧
    e.2.1.2.1.1 ≤ M ∧ e.2.1.2.1.2 ≤ M ∧
    e.2.1.2.2.1 ≤ M ∧ e.2.1.2.2.2 ≤ M ∧
    e.2.2.1 ≤ M ∧ e.2.2.2 ≤ M := by
  have h1 := (metric_fst_le e.1 e.2).trans he
  have h2 := (metric_snd_le e.1 e.2).trans he
  have h21 := (metric_fst_le e.2.1 e.2.2).trans h2
  have h22 := (metric_snd_le e.2.1 e.2.2).trans h2
  have h211 := (metric_fst_le e.2.1.1 e.2.1.2).trans h21
  have h212 := (metric_snd_le e.2.1.1 e.2.1.2).trans h21
  have h2121 := (metric_fst_le e.2.1.2.1 e.2.1.2.2).trans h212
  have h2122 := (metric_snd_le e.2.1.2.1 e.2.1.2.2).trans h212
  exact ⟨(metric_nat_ge _).trans ((metric_fst_le _ _).trans h1),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h1),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h211),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h211),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h2121),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h2121),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h2122),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h2122),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h22),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h22)⟩

private theorem read_parsedEdge_bound (x : ParsedCore) (e : ℕ) :
    let r := Coordinates.read x.edges e
    let M := inputMetric x
    r.1.1 ≤ M ∧ r.1.2 ≤ M ∧
    r.2.1.1.1 ≤ M ∧ r.2.1.1.2 ≤ M ∧
    r.2.1.2.1.1 ≤ M ∧ r.2.1.2.1.2 ≤ M ∧
    r.2.1.2.2.1 ≤ M ∧ r.2.1.2.2.2 ≤ M ∧
    r.2.2.1 ≤ M ∧ r.2.2.2 ≤ M := by
  have hed : inputMetric x.edges ≤ inputMetric x := by
    have h2 := metric_snd_le x.1 x.2
    have h22 := metric_snd_le x.2.1 x.2.2
    have h222 := metric_snd_le x.2.2.1 x.2.2.2
    have h2221 := metric_fst_le x.2.2.2.1 x.2.2.2.2
    exact h2221.trans (h222.trans (h22.trans h2))
  rcases mem_read_or_default x.edges e with hm | hd
  · exact parsedEdge_bound _ _ ((metric_mem_le hm).trans hed)
  · rw [hd]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem parsedCore_scalar_bounds (x : ParsedCore) :
    let M := inputMetric x
    x.n ≤ M ∧ x.m ≤ M ∧ x.J ≤ M ∧ x.K ≤ M ∧ x.U ≤ M ∧ x.eps ≤ M ∧ x.delta ≤ M ∧
    x.Lnum ≤ M ∧ x.Lden ≤ M ∧ x.Rpub ≤ M ∧ x.arity ≤ M ∧ x.baseWork ≤ M ∧
    (∀ b ∈ x.blocks, b ≤ M) := by
  have h1 := metric_fst_le x.1 x.2
  have h2 := metric_snd_le x.1 x.2
  have h11 := (metric_fst_le x.1.1 x.1.2).trans h1
  have h12 := (metric_snd_le x.1.1 x.1.2).trans h1
  have h21 := (metric_fst_le x.2.1 x.2.2).trans h2
  have h22 := (metric_snd_le x.2.1 x.2.2).trans h2
  have h221 := (metric_fst_le x.2.2.1 x.2.2.2).trans h22
  have h222 := (metric_snd_le x.2.2.1 x.2.2.2).trans h22
  have hblk := (metric_snd_le x.2.2.2.2.1 x.2.2.2.2.2).trans
    ((metric_snd_le x.2.2.2.1 x.2.2.2.2).trans h222)
  refine ⟨(metric_nat_ge _).trans ((metric_fst_le _ _).trans h11),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans ((metric_snd_le _ _).trans h11)),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans ((metric_snd_le _ _).trans ((metric_snd_le _ _).trans h11))),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans ((metric_snd_le _ _).trans ((metric_snd_le _ _).trans h11))),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h12),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans ((metric_snd_le _ _).trans h12)),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans ((metric_snd_le _ _).trans h12)),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h21),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans h21),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans h221),
    (metric_nat_ge _).trans ((metric_fst_le _ _).trans ((metric_snd_le _ _).trans h221)),
    (metric_nat_ge _).trans ((metric_snd_le _ _).trans ((metric_snd_le _ _).trans h221)),
    fun b hb => (metric_nat_ge _).trans ((metric_mem_le hb).trans hblk)⟩

private theorem bucketBuild_bounds (env : BucketIn) :
    let out := bucketBuild env
    out.1.length = env.1 ∧ out.2.1.length = env.1 ∧ out.2.2.length = env.2.1 ∧
    (∀ c ∈ out.1, c ≤ env.2.1) ∧
    (∀ o ∈ out.2.1, o ≤ env.1 * env.2.1) ∧
    (∀ v ∈ out.2.2, v ≤ env.2.1) := by
  have hcnt : ∀ r ≤ env.2.1,
      let c := (List.range r).foldl (bucketCountStep env) (List.replicate env.1 0)
      c.length = env.1 ∧ ∀ a ∈ c, a ≤ r := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun a ha => by simp [List.mem_replicate] at ha; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set c := (List.range r).foldl (bucketCountStep env) (List.replicate env.1 0)
      unfold bucketCountStep; dsimp only
      split_ifs
      · refine ⟨by simp [hl], fun a ha => ?_⟩
        rcases mem_set_or _ _ _ _ ha with h1 | rfl
        · exact (hb a h1).trans (Nat.le_succ _)
        · have := read_nat_le_of_mem hb (Coordinates.read env.2.2 r); omega
      · exact ⟨hl, fun a ha => (hb a ha).trans (Nat.le_succ _)⟩
  obtain ⟨hcLen, hcB⟩ := hcnt env.2.1 le_rfl
  have hpref : ∀ r ≤ env.1,
      let p := (List.range r).foldl (bucketPrefixStep (bucketCounts env)) (0, List.replicate env.1 0)
      p.1 ≤ r * env.2.1 ∧ p.2.length = env.1 ∧ ∀ o ∈ p.2, o ≤ r * env.2.1 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, by simp, fun o ho => by simp [List.mem_replicate] at ho; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hs, hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set p := (List.range r).foldl (bucketPrefixStep (bucketCounts env)) (0, List.replicate env.1 0)
      unfold bucketPrefixStep; dsimp only
      have hcr : Coordinates.read (bucketCounts env) r ≤ env.2.1 := read_nat_le_of_mem hcB r
      have hstep : r * env.2.1 + env.2.1 = (r + 1) * env.2.1 := by ring
      refine ⟨by omega, by simp [hl], fun o ho => ?_⟩
      rcases mem_set_or _ _ _ _ ho with h1 | rfl
      · exact (hb o h1).trans (by omega)
      · exact hs.trans (by omega)
  obtain ⟨_, hoLen, hoB⟩ := hpref env.1 le_rfl
  set cur0 := (List.range env.1).map (Coordinates.read (bucketOffsets env.1 (bucketCounts env)))
  have hscat : ∀ r ≤ env.2.1,
      let s := (List.range r).foldl (bucketScatterStep env) (cur0, List.replicate env.2.1 0)
      s.2.length = env.2.1 ∧ ∀ v ∈ s.2, v ≤ r := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun v hv => by simp [List.mem_replicate] at hv; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s := (List.range r).foldl (bucketScatterStep env) (cur0, List.replicate env.2.1 0)
      have hstep : bucketScatterStep env s r =
          if Coordinates.read env.2.2 r < env.1 then
            (s.1.set (Coordinates.read env.2.2 r)
              (Coordinates.read s.1 (Coordinates.read env.2.2 r) + 1),
             s.2.set (Coordinates.read s.1 (Coordinates.read env.2.2 r)) r)
          else s := rfl
      rw [hstep]
      split_ifs
      · refine ⟨by simp [hl], fun v hv => ?_⟩
        rcases mem_set_or _ _ _ _ hv with h1 | rfl
        · exact (hb v h1).trans (Nat.le_succ _)
        · exact Nat.le_succ _
      · exact ⟨hl, fun v hv => (hb v hv).trans (Nat.le_succ _)⟩
  obtain ⟨hfLen, hfB⟩ := hscat env.2.1 le_rfl
  exact ⟨hcLen, hoLen, hfLen, hcB, hoB, hfB⟩

private theorem list_set_sum_le (l : List ℕ) (i : ℕ) :
    (l.set i (Coordinates.read l i + 1)).sum ≤ l.sum + 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero =>
      have hr : Coordinates.read (a :: rest) 0 = a := rfl
      rw [hr]; simp; omega
    | succ j =>
      have hr : Coordinates.read (a :: rest) (j + 1) = Coordinates.read rest j := rfl
      rw [hr, List.set_cons_succ, List.sum_cons, List.sum_cons]
      have := ih j; omega

private theorem incBuild_bounds (env : IncIn) :
    let out := incBuild env
    out.1.length = env.1 ∧ out.2.length ≤ 2 * env.2.1 ∧
    (∀ e ∈ out.1, e ≤ 2 * env.2.1) ∧
    (∀ e ∈ out.2, e ≤ env.2.1) := by
  have hcnt : ∀ r ≤ env.2.1,
      let c := (List.range r).foldl (incCountStep env) (List.replicate env.1 0)
      c.length = env.1 ∧ c.sum ≤ 2 * r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      obtain ⟨hl, hs⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set c := (List.range r).foldl (incCountStep env) (List.replicate env.1 0)
      unfold incCountStep; dsimp only
      set uv := Coordinates.read env.2.2 r
      set c1 := if uv.1 < env.1 then c.set uv.1 (Coordinates.read c uv.1 + 1) else c
      have hc1 : c1.length = env.1 ∧ c1.sum ≤ c.sum + 1 := by
        unfold c1; split_ifs
        · exact ⟨by simp [hl], list_set_sum_le c uv.1⟩
        · exact ⟨hl, by omega⟩
      split_ifs
      · exact ⟨by simp [hc1.1], (list_set_sum_le c1 uv.2).trans (by omega)⟩
      · exact ⟨hc1.1, by omega⟩
  obtain ⟨hcLen, hcSum⟩ := hcnt env.2.1 le_rfl
  set cnt := incCounts env
  have hcLen' : cnt.length = env.1 := hcLen
  have hpref : ∀ r ≤ env.1,
      let p := (List.range r).foldl (incPrefixStep cnt)
        (0, List.replicate env.1 0, List.replicate env.1 0)
      p.1 = (cnt.take r).sum ∧ p.2.2.length = env.1 ∧ ∀ e ∈ p.2.2, e ≤ (cnt.take r).sum := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, by simp, fun e he => by simp [List.mem_replicate] at he; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hp1, hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set p := (List.range r).foldl (incPrefixStep cnt)
        (0, List.replicate env.1 0, List.replicate env.1 0)
      unfold incPrefixStep; dsimp only
      have hr' : r < cnt.length := by rw [hcLen']; omega
      have htake : (cnt.take (r + 1)).sum = (cnt.take r).sum + Coordinates.read cnt r := by
        rw [List.take_succ, List.getElem?_eq_getElem hr', Option.toList_some, List.sum_append,
          List.sum_singleton]
        unfold Coordinates.read; rw [List.getElem?_eq_getElem hr']; rfl
      refine ⟨by rw [hp1, htake], by simp [hl], fun e he => ?_⟩
      rcases mem_set_or _ _ _ _ he with h1 | rfl
      · exact (hb e h1).trans (by omega)
      · rw [hp1, htake]
  obtain ⟨hpTot, hpLen, hpB⟩ := hpref env.1 le_rfl
  have htakeAll : cnt.take env.1 = cnt := List.take_of_length_le (by rw [hcLen'])
  rw [htakeAll] at hpTot hpB
  set pre := incPrefix env.1 cnt
  have hpTot' : pre.1 = cnt.sum := hpTot
  have hscat : ∀ r ≤ env.2.1,
      let s := (List.range r).foldl (incScatterStep env)
        (pre.2.1, List.replicate pre.1 0)
      s.2.length = pre.1 ∧ ∀ v ∈ s.2, v ≤ r := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun v hv => by simp [List.mem_replicate] at hv; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range r).foldl (incScatterStep env) (pre.2.1, List.replicate pre.1 0)
      unfold incScatterStep; dsimp only
      set uv := Coordinates.read env.2.2 r
      set st1 := if uv.1 < env.1 then
        let p1 := Coordinates.read st.1 uv.1
        (st.1.set uv.1 (p1 + 1), st.2.set p1 r) else st
      have hst1 : st1.2.length = pre.1 ∧ ∀ v ∈ st1.2, v ≤ r + 1 := by
        unfold st1; split_ifs
        · refine ⟨by simp [hl], fun v hv => ?_⟩
          rcases mem_set_or _ _ _ _ hv with h1 | rfl
          · exact (hb v h1).trans (by omega)
          · omega
        · exact ⟨hl, fun v hv => (hb v hv).trans (by omega)⟩
      split_ifs
      · refine ⟨by simp [hst1.1], fun v hv => ?_⟩
        rcases mem_set_or _ _ _ _ hv with h1 | rfl
        · exact hst1.2 v h1
        · omega
      · exact hst1
  obtain ⟨hfLen, hfB⟩ := hscat env.2.1 le_rfl
  refine ⟨hpLen, ?_, fun e he => (hpB e he).trans hcSum, hfB⟩
  change ((List.range env.2.1).foldl (incScatterStep env) (pre.2.1, List.replicate pre.1 0)).2.length ≤ 2 * env.2.1
  rw [hfLen, hpTot']
  exact hcSum

private theorem demandBuild_bounds_2 (env : DemandIn) (M S : ℕ)
    (hE : ∀ e < env.2.1, shiftedStartNum (Coordinates.read env.2.2.1 e) ≤ M)
    (hS : env.2.2.2.2 ≤ S) :
    let dem := demandBuild env
    dem.length = env.1 ∧ ∀ p ∈ dem, p.1 ≤ 2 * env.2.1 * (M * S) ∧ p.2 ≤ 2 * env.2.1 * (M * S) := by
  have hfold : ∀ r ≤ env.2.1,
      let acc := (List.range r).foldl (demandScatterStep env) (List.replicate env.1 (0, 0))
      acc.length = env.1 ∧ ∀ p ∈ acc, p.1 ≤ 2 * r * (M * S) ∧ p.2 ≤ 2 * r * (M * S) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun p hp => by
        simp [List.mem_replicate] at hp; rw [hp.2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (demandScatterStep env) (List.replicate env.1 (0, 0))
      unfold demandScatterStep; dsimp only
      set uv := Coordinates.read env.2.2.2.1 r
      set s0 := shiftedStartNum (Coordinates.read env.2.2.1 r) * env.2.2.2.2
      have hs0 : s0 ≤ M * S := Nat.mul_le_mul (hE r (by omega)) hS
      set acc1 := acc.set uv.2 (FixedGrid.add (Coordinates.read acc uv.2) (s0, 0))
      have hstep1 : 2 * r * (M * S) + M * S = (2 * r + 1) * (M * S) := by ring
      have hstep2 : (2 * r + 1) * (M * S) + M * S = 2 * (r + 1) * (M * S) := by ring
      have h1 : acc1.length = env.1 ∧ ∀ p ∈ acc1, p.1 ≤ (2 * r + 1) * (M * S) ∧ p.2 ≤ (2 * r + 1) * (M * S) := by
        refine ⟨by simp [acc1, hl], fun p hp => ?_⟩
        rcases mem_set_or _ _ _ _ hp with hm | rfl
        · have ⟨ha, hb'⟩ := hb p hm; omega
        · have ⟨ha, hb'⟩ := read_parts_le_of_mem hb uv.2
          unfold FixedGrid.add FixedGrid.normalize; dsimp only; omega
      refine ⟨by simp [h1.1], fun p hp => ?_⟩
      rcases mem_set_or _ _ _ _ hp with hm | rfl
      · have ⟨ha, hb'⟩ := h1.2 p hm; omega
      · have ⟨ha, hb'⟩ := read_parts_le_of_mem h1.2 uv.1
        unfold FixedGrid.sub FixedGrid.normalize; dsimp only; omega
  exact hfold env.2.1 le_rfl

private theorem loadRawBuild_bounds (x : ParsedCore) :
    let M := inputMetric x
    (loadRawBuild x).length = x.J ∧ ∀ v ∈ loadRawBuild x, v ≤ x.m * (M * (2 * M)) := by
  have hfold : ∀ r ≤ x.m,
      let acc := (List.range r).foldl (loadRawStep x) (List.replicate x.J 0)
      acc.length = x.J ∧ ∀ v ∈ acc, v ≤ r * (inputMetric x * (2 * inputMetric x)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun v hv => by simp [List.mem_replicate] at hv; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hl, hb⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (loadRawStep x) (List.replicate x.J 0)
      unfold loadRawStep; dsimp only
      have hre := read_parsedEdge_bound x r
      have hsh : shiftedStartNum (Coordinates.read x.edges r) ≤ 2 * inputMetric x := by
        unfold shiftedStartNum; omega
      have hprod : (Coordinates.read x.edges r).2.2.2 * shiftedStartNum (Coordinates.read x.edges r) ≤
          inputMetric x * (2 * inputMetric x) := Nat.mul_le_mul hre.2.2.2.2.2.2.2.2.2 hsh
      have hstep : r * (inputMetric x * (2 * inputMetric x)) + inputMetric x * (2 * inputMetric x) =
          (r + 1) * (inputMetric x * (2 * inputMetric x)) := by ring
      split_ifs
      · refine ⟨by simp [hl], fun v hv => ?_⟩
        rcases mem_set_or _ _ _ _ hv with h1 | rfl
        · exact (hb v h1).trans (by omega)
        · have := read_nat_le_of_mem hb (Coordinates.read x.edges r).2.2.1; omega
      · exact ⟨hl, fun v hv => (hb v hv).trans (by omega)⟩
  exact hfold x.m le_rfl

private theorem collapseRun_mem_le (g : ArcRowsWords.Input) :
    ∀ v ∈ (collapseRun g).2, v ≤ g.1 + 1 := by
  rw [collapseRun_eq]
  unfold collapseSpecFn
  split_ifs with h
  · dsimp only
    intro v hv
    rw [List.mem_ofFn] at hv
    obtain ⟨u, rfl⟩ := hv
    split_ifs
    · omega
    · have hidx := List.idxOf_le_length (a := u)
        (l := (List.finRange g.1).filter
          (fun w => decide ((Digraph.mk
            (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩)
            (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩)).root w ≠ w)))
      have hflen := List.length_filter_le
        (fun w : Fin g.1 => decide ((Digraph.mk
          (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩)
          (fun e : Fin g.2.1 => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩)).root w ≠ w))
        (List.finRange g.1)
      rw [List.length_finRange] at hflen
      omega
  · dsimp only
    intro v hv
    rw [List.mem_range] at hv
    omega

private theorem pow_mul_le_pow {M a b c : ℕ} (hM : 1 ≤ M) (hab : a + b ≤ c) :
    M ^ a * M ^ b ≤ M ^ c := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right hM hab

private theorem mul_pow_le_pow {M a b : ℕ} (hM : 1 ≤ M) (hab : a + 1 ≤ b) :
    M * M ^ a ≤ M ^ b := by
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right hM hab

private theorem mul_mul_pow_le_pow {M a b : ℕ} (hM : 1 ≤ M) (hab : a + 2 ≤ b) :
    M * M * M ^ a ≤ M ^ b := by
  rw [mul_assoc, mul_comm M (M ^ a), ← pow_succ, mul_comm M, ← pow_succ]
  exact Nat.pow_le_pow_right hM hab

private theorem const_mul_pow_le {M c1 c2 a b : ℕ} (hM : 1 ≤ M) (hc : c1 ≤ c2) (hab : a ≤ b) :
    c1 * M ^ a ≤ c2 * M ^ b :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hM hab)


private theorem mul_lin_le_sq {M c1 c2 a b : ℕ} (ha : a ≤ c1 * M) (hb : b ≤ c2 * M) :
    a * b ≤ (c1 * c2) * M ^ 2 := by
  calc a * b ≤ (c1 * M) * (c2 * M) := Nat.mul_le_mul ha hb
    _ = (c1 * c2) * M ^ 2 := by ring

private theorem mul_lin_pow_le {M c1 c2 k a b : ℕ} (hM : 1 ≤ M)
    (ha : a ≤ c1 * M) (hb : b ≤ c2 * M ^ k) :
    a * b ≤ (c1 * c2) * M ^ (k + 1) := by
  calc a * b ≤ (c1 * M) * (c2 * M ^ k) := Nat.mul_le_mul ha hb
    _ = (c1 * c2) * (M * M ^ k) := by ac_rfl
    _ ≤ (c1 * c2) * M ^ (k + 1) := Nat.mul_le_mul_left _ (mul_pow_le_pow hM le_rfl)

private theorem M_le_pow {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) : M ≤ M ^ k := by
  simpa using Nat.pow_le_pow_right hM hk


private theorem metric_prod_le {α β : Type} [Layout α] [Formalgo.Code α ℕ]
    [Layout β] [Formalgo.Code β ℕ] (p : α × β) :
    inputMetric p ≤ inputMetric p.1 + inputMetric p.2 :=
  metric_pair_le p.1 p.2

private theorem clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rcases n with _ | n
  · simp
  · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

private structure WsBounds (x : ParsedCore) (w : WideSeeds) (M : ℕ) where
  hM2 : 2 ≤ M
  hM1 : 1 ≤ M
  hxM : inputMetric x ≤ M
  hn : x.n ≤ M
  hm : x.m ≤ M
  hJ : x.J ≤ M
  hK : x.K ≤ M
  hU : x.U ≤ M
  heps : x.eps ≤ M
  hdel : x.delta ≤ M
  hLnum : x.Lnum ≤ M
  hLden : x.Lden ≤ M
  harity : x.arity ≤ M
  hblks : ∀ b ∈ x.blocks, b ≤ M
  hell : w.ell ≤ M
  hunit : w.unit ≤ M
  hkb : w.kappaBits ≤ M
  hwb : w.widthBase ≤ M
  hB : w.B ≤ M
  hZ : w.Z ≤ M
  hkp : w.kappaPow ≤ M
  hfl : w.floorScale ≤ M
  hhb : w.hierBudget ≤ M
  hhw : w.hierWidthPow ≤ M
  hhg : w.hierGameExp ≤ M
  hq : w.quality ≤ M
  hov : w.overlap ≤ M
  hreps : w.reps ≤ M
  hk : (collapseRun (rawGraph x)).1 ≤ M + 1
  hcolMem : ∀ v ∈ (collapseRun (rawGraph x)).2, v ≤ M + 1
  hjMem : ∀ p ∈ joinedEdgesOf x (collapseRun (rawGraph x)).2, p.1 ≤ M + 1 ∧ p.2 ≤ M + 1
  hjMet : inputMetric (joinedEdgesOf x (collapseRun (rawGraph x)).2) ≤ 12 * M ^ 2
  hshB : ∀ e, shiftedStartNum (Coordinates.read x.edges e) ≤ 2 * M
  hslB : ∀ e, shiftedSlackNum (Coordinates.read x.edges e) ≤ 2 * M
  hcapB : ∀ e, capRawNum (Coordinates.read x.edges e) ≤ 2 * M
  hgrpB : ∀ e, (Coordinates.read x.edges e).2.2.1 ≤ M
  hcoeffB : ∀ e, (Coordinates.read x.edges e).2.2.2 ≤ M
  hloB : ∀ e, (Coordinates.read x.edges e).2.1.1.1 ≤ M ∧ (Coordinates.read x.edges e).2.1.1.2 ≤ M
  hloadMem : ∀ v ∈ loadRawBuild x, v ≤ 2 * M ^ 3

private def mkWsBounds (x : ParsedCore) (w : WideSeeds) (M : ℕ)
    (hM2 : 2 ≤ M) (hxM : inputMetric x ≤ M) (hbase : w.baseScale ≤ M) : WsBounds x w M := by
  have hM1 : 1 ≤ M := by omega
  have hsc := parsedCore_scalar_bounds x
  have hn : x.n ≤ M := hsc.1.trans hxM
  have hm : x.m ≤ M := hsc.2.1.trans hxM
  have hsmall : w.smallSum ≤ M := by
    have : w.smallSum ≤ w.baseScale := by unfold WideSeeds.baseScale; omega
    omega
  have hk : (collapseRun (rawGraph x)).1 ≤ M + 1 :=
    (collapseRun_fst_le (rawGraph x)).trans (by change x.n + 1 ≤ M + 1; omega)
  have hcolMem : ∀ v ∈ (collapseRun (rawGraph x)).2, v ≤ M + 1 := fun v hv =>
    (collapseRun_mem_le (rawGraph x) v hv).trans (by change x.n + 1 ≤ M + 1; omega)
  have hjMem : ∀ p ∈ joinedEdgesOf x (collapseRun (rawGraph x)).2, p.1 ≤ M + 1 ∧ p.2 ≤ M + 1 := by
    intro p hp
    simp only [joinedEdgesOf, List.mem_map, List.mem_range] at hp
    obtain ⟨e, _, rfl⟩ := hp
    exact ⟨read_nat_le_of_mem hcolMem _, read_nat_le_of_mem hcolMem _⟩
  have hjMet : inputMetric (joinedEdgesOf x (collapseRun (rawGraph x)).2) ≤ 12 * M ^ 2 := by
    have h1 := metric_list_pair_nat_le _ (M + 1) hjMem
    have hlen : (joinedEdgesOf x (collapseRun (rawGraph x)).2).length = x.m := by
      simp [joinedEdgesOf]
    rw [hlen] at h1
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 6) (by omega) (by omega))
  have hloadMem : ∀ v ∈ loadRawBuild x, v ≤ 2 * M ^ 3 := fun v hv => by
    have h1 := (loadRawBuild_bounds x).2 v hv
    have h2 : inputMetric x * (2 * inputMetric x) ≤ 2 * M ^ 2 := by
      calc inputMetric x * (2 * inputMetric x)
          = 2 * (inputMetric x * inputMetric x) := by ring
        _ ≤ 2 * (M * M) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hxM hxM)
        _ = 2 * M ^ 2 := by ring
    calc v ≤ x.m * (inputMetric x * (2 * inputMetric x)) := h1
      _ ≤ M * (2 * M ^ 2) := Nat.mul_le_mul hm h2
      _ = 2 * M ^ 3 := by ring
  exact
    { hM2, hM1, hxM, hn, hm
      hJ := hsc.2.2.1.trans hxM
      hK := hsc.2.2.2.1.trans hxM
      hU := hsc.2.2.2.2.1.trans hxM
      heps := hsc.2.2.2.2.2.1.trans hxM
      hdel := hsc.2.2.2.2.2.2.1.trans hxM
      hLnum := hsc.2.2.2.2.2.2.2.1.trans hxM
      hLden := hsc.2.2.2.2.2.2.2.2.1.trans hxM
      harity := hsc.2.2.2.2.2.2.2.2.2.2.1.trans hxM
      hblks := fun b hb => (hsc.2.2.2.2.2.2.2.2.2.2.2.2 b hb).trans hxM
      hell := by unfold WideSeeds.smallSum at hsmall; omega
      hunit := by unfold WideSeeds.smallSum at hsmall; omega
      hkb := by unfold WideSeeds.smallSum at hsmall; omega
      hwb := by unfold WideSeeds.smallSum at hsmall; omega
      hB := by unfold WideSeeds.baseScale at hbase; omega
      hZ := by unfold WideSeeds.baseScale at hbase; omega
      hkp := by unfold WideSeeds.baseScale at hbase; omega
      hfl := by unfold WideSeeds.baseScale at hbase; omega
      hhb := by unfold WideSeeds.baseScale at hbase; omega
      hhw := by unfold WideSeeds.baseScale at hbase; omega
      hhg := by unfold WideSeeds.baseScale at hbase; omega
      hq := by unfold WideSeeds.baseScale at hbase; omega
      hov := by unfold WideSeeds.baseScale at hbase; omega
      hreps := by unfold WideSeeds.baseScale at hbase; omega
      hk, hcolMem, hjMem, hjMet
      hshB := fun e => by have := read_parsedEdge_bound x e; unfold shiftedStartNum; omega
      hslB := fun e => by have := read_parsedEdge_bound x e; unfold shiftedSlackNum; omega
      hcapB := fun e => by have := read_parsedEdge_bound x e; unfold capRawNum; omega
      hgrpB := fun e => (read_parsedEdge_bound x e).2.2.2.2.2.2.2.2.1.trans hxM
      hcoeffB := fun e => (read_parsedEdge_bound x e).2.2.2.2.2.2.2.2.2.trans hxM
      hloB := fun e => ⟨(read_parsedEdge_bound x e).2.2.1.trans hxM,
        (read_parsedEdge_bound x e).2.2.2.1.trans hxM⟩
      hloadMem }

private theorem ws_metric_cursor_le (x : ParsedCore) (w : WideSeeds) (M : ℕ)
    (B : WsBounds x w M) :
    inputMetric (wideStartupBody (x, w)).1 ≤ 2000 * M ^ 405 := by
  have hB260 : w.B ^ 260 ≤ M ^ 260 := Nat.pow_le_pow_left B.hB 260
  set edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  have hgb := bucketBuild_bounds (x.J, x.m, edgeGrps)
  dsimp only at hgb
  set k := (collapseRun (rawGraph x)).1
  have hk' : k ≤ M + 1 := B.hk
  have hhdr : inputMetric ((0 : ℕ), (0 : ℕ), 169 * w.ell) ≤ 200 * M := by
    have := metric_pair_le (0 : ℕ) ((0 : ℕ), 169 * w.ell)
    have := metric_pair_le (0 : ℕ) (169 * w.ell)
    have := metric_nat_le 0; have := metric_nat_le (169 * w.ell)
    have := B.hell; have := B.hM2; omega
  have hprimal : inputMetric (wideStartupBody (x, w)).1.2.1.1 ≤ 16 * M ^ 265 := by
    set prim := (List.range (2 * x.m + x.J)).map fun i =>
      if i < x.m then shiftedStartNum (Coordinates.read x.edges i) * x.U * w.B ^ 260
      else if i < 2 * x.m then shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * w.B ^ 260
      else Coordinates.read (loadRawBuild x) (i - 2 * x.m) * w.B ^ 260
    have hmem : ∀ a ∈ prim, a ≤ 2 * M ^ 263 := by
      intro a ha
      simp only [prim, List.mem_map, List.mem_range] at ha
      obtain ⟨i, _, rfl⟩ := ha
      split_ifs
      · calc shiftedStartNum (Coordinates.read x.edges i) * x.U * w.B ^ 260
            ≤ (2 * M) * M * M ^ 260 := Nat.mul_le_mul (Nat.mul_le_mul (B.hshB i) B.hU) hB260
          _ = 2 * (M * M * M ^ 260) := by ac_rfl
          _ ≤ 2 * M ^ 263 := Nat.mul_le_mul_left 2 (mul_mul_pow_le_pow B.hM1 (by omega))
      · calc shiftedSlackNum (Coordinates.read x.edges (i - x.m)) * x.U * w.B ^ 260
            ≤ (2 * M) * M * M ^ 260 := Nat.mul_le_mul (Nat.mul_le_mul (B.hslB _) B.hU) hB260
          _ = 2 * (M * M * M ^ 260) := by ac_rfl
          _ ≤ 2 * M ^ 263 := Nat.mul_le_mul_left 2 (mul_mul_pow_le_pow B.hM1 (by omega))
      · calc Coordinates.read (loadRawBuild x) (i - 2 * x.m) * w.B ^ 260
            ≤ (2 * M ^ 3) * M ^ 260 := Nat.mul_le_mul (read_nat_le_of_mem B.hloadMem _) hB260
          _ = 2 * (M ^ 3 * M ^ 260) := by ac_rfl
          _ ≤ 2 * M ^ 263 := Nat.mul_le_mul_left 2 (pow_mul_le_pow B.hM1 (by omega))
    have h1 := metric_list_nat_le prim (2 * M ^ 263) hmem
    have hlen : prim.length = 2 * x.m + x.J := by simp [prim]
    rw [hlen] at h1
    have hlenM : 2 * x.m + x.J + 1 ≤ 4 * M := by have := B.hm; have := B.hJ; have := B.hM2; omega
    have h2 : 2 * M ^ 263 + 2 ≤ 4 * M ^ 263 := by
      have : 1 ≤ M ^ 263 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric prim ≤ 16 * M ^ 265
    exact h1.trans ((mul_lin_pow_le (c1 := 4) (c2 := 4) B.hM1 hlenM h2).trans
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right B.hM1 (by omega))))
  have hprices : inputMetric (wideStartupBody (x, w)).1.2.1.2 ≤ 16 * M := by
    have h1 := metric_list_pair_nat_le (List.replicate (k + x.m + x.J) (0, 0)) 0
      (fun p hp => by simp [List.mem_replicate] at hp; rw [hp.2]; exact ⟨le_rfl, le_rfl⟩)
    simp only [List.length_replicate] at h1
    change inputMetric (List.replicate (k + x.m + x.J) (0, 0)) ≤ 16 * M
    have := B.hm; have := B.hJ; have := B.hM2; omega
  have htau : inputMetric (wideStartupBody (x, w)).1.2.2.1 ≤ 40 * M ^ 2 := by
    change inputMetric (x.Lden, 10 * x.Lnum * (1 + x.U)) ≤ 40 * M ^ 2
    have := metric_pair_le x.Lden (10 * x.Lnum * (1 + x.U))
    have := metric_nat_le x.Lden
    have := metric_nat_le (10 * x.Lnum * (1 + x.U))
    have hprod : 10 * x.Lnum * (1 + x.U) ≤ 20 * M ^ 2 := by
      have h1 : 10 * x.Lnum ≤ 10 * M := Nat.mul_le_mul_left 10 B.hLnum
      have h2 : 1 + x.U ≤ 2 * M := by have := B.hU; have := B.hM2; omega
      exact mul_lin_le_sq h1 h2
    have hMsq : M ≤ M ^ 2 := M_le_pow B.hM1 (by omega)
    have := B.hLden; have := B.hM2; omega
  have hcFlow : inputMetric (wideStartupBody (x, w)).1.2.2.2.1 ≤ 16 * M ^ 2 := by
    have h1 := metric_map_range_pair_le x.m (2 * M)
      (fun e => (x.U, shiftedStartNum (Coordinates.read x.edges e)))
      (fun e _ => ⟨by have := B.hU; omega, B.hshB e⟩)
    change inputMetric ((List.range x.m).map _) ≤ 16 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 8)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  have hcSlack : inputMetric (wideStartupBody (x, w)).1.2.2.2.2.1 ≤ 16 * M ^ 2 := by
    have h1 := metric_map_range_pair_le x.m (2 * M)
      (fun e => (x.U, shiftedSlackNum (Coordinates.read x.edges e)))
      (fun e _ => ⟨by have := B.hU; omega, B.hslB e⟩)
    change inputMetric ((List.range x.m).map _) ≤ 16 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 8)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  have hcLoad : inputMetric (wideStartupBody (x, w)).1.2.2.2.2.2 ≤ 32 * M ^ 4 := by
    have h1 := metric_map_range_pair_le x.J (2 * M ^ 3)
      (fun j => (Coordinates.read (bucketBuild (x.J, x.m, edgeGrps)).1 j * (x.U * x.U),
        Coordinates.read (loadRawBuild x) j))
      (fun j _ => by
        refine ⟨?_, read_nat_le_of_mem B.hloadMem j⟩
        have hc1 : Coordinates.read (bucketBuild (x.J, x.m, edgeGrps)).1 j ≤ x.m :=
          read_nat_le_of_mem hgb.2.2.2.1 j
        have hU2 : x.U * x.U ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul B.hU B.hU
        calc Coordinates.read (bucketBuild (x.J, x.m, edgeGrps)).1 j * (x.U * x.U)
            ≤ M * M ^ 2 := Nat.mul_le_mul (hc1.trans B.hm) hU2
          _ ≤ M ^ 3 := mul_pow_le_pow B.hM1 (by omega)
          _ ≤ 2 * M ^ 3 := by omega)
    have hJM : x.J + 1 ≤ 2 * M := by have := B.hJ; have := B.hM2; omega
    have h3 : 2 * (2 * M ^ 3) + 3 ≤ 8 * M ^ 3 := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric ((List.range x.J).map _) ≤ 32 * M ^ 4
    exact h1.trans ((mul_lin_pow_le (c1 := 2) (c2 := 8) B.hM1 hJM h3).trans
      (Nat.mul_le_mul_right _ (by omega)))
  set cur := (wideStartupBody (x, w)).1
  have := metric_prod_le cur
  have := metric_prod_le cur.2
  have := metric_prod_le cur.2.1
  have := metric_prod_le cur.2.2
  have := metric_prod_le cur.2.2.2
  have := metric_prod_le cur.2.2.2.2
  have : M ^ 265 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 4 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 2 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ≤ M ^ 405 := M_le_pow B.hM1 (by omega)
  have : inputMetric cur.1 ≤ 200 * M := hhdr
  change inputMetric cur ≤ 2000 * M ^ 405
  omega

private theorem ws_metric_trim_le (x : ParsedCore) (w : WideSeeds) (M : ℕ)
    (B : WsBounds x w M) :
    inputMetric (wideStartupBody (x, w)).2.1 ≤ 2000 * M ^ 405 := by
  have hB260 : w.B ^ 260 ≤ M ^ 260 := Nat.pow_le_pow_left B.hB 260
  set edgeGrps := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  have hgb := bucketBuild_bounds (x.J, x.m, edgeGrps)
  dsimp only at hgb
  have hdims : inputMetric (x.m, x.J) ≤ 4 * M := by
    have := metric_pair_le x.m x.J; have := metric_nat_le x.m; have := metric_nat_le x.J
    have := B.hm; have := B.hJ; have := B.hM2; omega
  have htc : inputMetric (wideStartupBody (x, w)).2.1.2.1 ≤ 8 * M ^ 264 := by
    have h1 := metric_map_range_nat_le x.m (M ^ 262)
      (fun e => (Coordinates.read x.edges e).2.2.2 * x.U * w.B ^ 260)
      (fun e _ => (Nat.mul_le_mul (Nat.mul_le_mul (B.hcoeffB e) B.hU) hB260).trans
        (mul_mul_pow_le_pow B.hM1 (by omega)))
    have h2 : M ^ 262 + 2 ≤ 4 * M ^ 262 := by
      have : 1 ≤ M ^ 262 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric ((List.range x.m).map _) ≤ 8 * M ^ 264
    exact h1.trans ((mul_lin_pow_le (c1 := 2) (c2 := 4) B.hM1
        (by have := B.hm; have := B.hM2; omega) h2).trans
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right B.hM1 (by omega))))
  have heg : inputMetric edgeGrps ≤ 6 * M ^ 2 := by
    have h1 := metric_list_nat_le edgeGrps M (fun g hg => by
      simp only [edgeGrps, List.mem_map, List.mem_range] at hg
      obtain ⟨e, _, rfl⟩ := hg; exact B.hgrpB e)
    have hlen : edgeGrps.length = x.m := by simp [edgeGrps]
    rw [hlen] at h1
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  have hsz : inputMetric (bucketBuild (x.J, x.m, edgeGrps)).1 ≤ 6 * M ^ 2 := by
    have h1 := metric_list_nat_le _ M (fun c hc => (hgb.2.2.2.1 c hc).trans B.hm)
    rw [hgb.1] at h1
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hJ; have := B.hM2; omega) (by have := B.hM2; omega))
  have hmb : inputMetric (bucketBuild (x.J, x.m, edgeGrps)).2.2 ≤ 6 * M ^ 2 := by
    have h1 := metric_list_nat_le _ M (fun c hc => (hgb.2.2.2.2.2 c hc).trans B.hm)
    rw [hgb.2.2.1] at h1
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  set tr := (wideStartupBody (x, w)).2.1
  have := metric_prod_le tr
  have := metric_prod_le tr.2
  have := metric_prod_le tr.2.2
  have := metric_prod_le tr.2.2.2
  have : M ^ 264 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 2 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ≤ M ^ 405 := M_le_pow B.hM1 (by omega)
  have : inputMetric tr.1 ≤ 4 * M := hdims
  have : inputMetric tr.2.2.1 ≤ 6 * M ^ 2 := heg
  have : inputMetric tr.2.2.2.1 ≤ 6 * M ^ 2 := hsz
  have : inputMetric tr.2.2.2.2 ≤ 6 * M ^ 2 := hmb
  change inputMetric tr ≤ 2000 * M ^ 405
  omega

private theorem metric_13_tuple_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 K : ℕ)
    (h1 : a1 ≤ K) (h2 : a2 ≤ K) (h3 : a3 ≤ K) (h4 : a4 ≤ K) (h5 : a5 ≤ K)
    (h6 : a6 ≤ K) (h7 : a7 ≤ K) (h8 : a8 ≤ K) (h9 : a9 ≤ K) (h10 : a10 ≤ K)
    (h11 : a11 ≤ K) (h12 : a12 ≤ K) (h13 : a13 ≤ K) :
    inputMetric (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13) ≤ 13 * (K + 1) := by
  have := metric_pair_le a1 (a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a2 (a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a3 (a4, a5, a6, a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a4 (a5, a6, a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a5 (a6, a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a6 (a7, a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a7 (a8, a9, a10, a11, a12, a13)
  have := metric_pair_le a8 (a9, a10, a11, a12, a13)
  have := metric_pair_le a9 (a10, a11, a12, a13)
  have := metric_pair_le a10 (a11, a12, a13)
  have := metric_pair_le a11 (a12, a13)
  have := metric_pair_le a12 a13
  have := metric_nat_le a1; have := metric_nat_le a2; have := metric_nat_le a3
  have := metric_nat_le a4; have := metric_nat_le a5; have := metric_nat_le a6
  have := metric_nat_le a7; have := metric_nat_le a8; have := metric_nat_le a9
  have := metric_nat_le a10; have := metric_nat_le a11; have := metric_nat_le a12
  have := metric_nat_le a13
  omega

private theorem ws_metric_benv_le (x : ParsedCore) (w : WideSeeds) (M : ℕ)
    (B : WsBounds x w M) :
    inputMetric (wideStartupBody (x, w)).2.2.1 ≤ 5000 * M ^ 405 := by
  have hBpow : ∀ p, w.B ^ p ≤ M ^ p := fun p => Nat.pow_le_pow_left B.hB p
  have hB120 : w.B ^ 120 ≤ M ^ 120 := hBpow 120
  have hB260 : w.B ^ 260 ≤ M ^ 260 := hBpow 260
  have hB272 : w.B ^ 272 ≤ M ^ 272 := hBpow 272
  set k := (collapseRun (rawGraph x)).1
  set jEdges := joinedEdgesOf x (collapseRun (rawGraph x)).2
  have hk' : k ≤ M + 1 := B.hk
  have hjMet' : inputMetric jEdges ≤ 12 * M ^ 2 := B.hjMet
  have hS_le : x.U * x.U * w.B ^ 260 ≤ M ^ 262 :=
    (Nat.mul_le_mul (Nat.mul_le_mul B.hU B.hU) hB260).trans (mul_mul_pow_le_pow B.hM1 (by omega))
  have hpair1 : inputMetric (w.ell, x.U * x.U * w.B ^ 260) ≤ 4 * M ^ 262 := by
    have := metric_pair_le w.ell (x.U * x.U * w.B ^ 260)
    have := metric_nat_le w.ell; have := metric_nat_le (x.U * x.U * w.B ^ 260)
    have : M ≤ M ^ 262 := M_le_pow B.hM1 (by omega)
    have := B.hell; have := B.hM2; omega
  set es := (wideStartupBody (x, w)).2.2.1.2.1
  have hes_graph : inputMetric es.1 ≤ 20 * M ^ 2 := by
    change inputMetric (k, x.m, jEdges) ≤ 20 * M ^ 2
    have := metric_pair_le k (x.m, jEdges)
    have := metric_pair_le x.m jEdges
    have := metric_nat_le k; have := metric_nat_le x.m
    have hMsq : M ≤ M ^ 2 := M_le_pow B.hM1 (by omega)
    have := B.hm; have := B.hM2; omega
  have hes_grp : inputMetric es.2.1 ≤ 6 * M ^ 2 := by
    have h1 := metric_map_range_nat_le x.m M (fun e => (Coordinates.read x.edges e).2.2.1)
      (fun e _ => B.hgrpB e)
    change inputMetric ((List.range x.m).map _) ≤ 6 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  have hes_coeff : inputMetric es.2.2.1 ≤ 6 * M ^ 2 := by
    have h1 := metric_map_range_nat_le x.m M (fun e => (Coordinates.read x.edges e).2.2.2)
      (fun e _ => B.hcoeffB e)
    change inputMetric ((List.range x.m).map _) ≤ 6 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
  have hes_cap : inputMetric es.2.2.2.1 ≤ 16 * M ^ 122 := by
    have h1 := metric_map_range_nat_le x.m (2 * M ^ 121)
      (fun e => capRawNum (Coordinates.read x.edges e) * w.B ^ 120)
      (fun e _ => calc capRawNum (Coordinates.read x.edges e) * w.B ^ 120
          ≤ (2 * M) * M ^ 120 := Nat.mul_le_mul (B.hcapB e) hB120
        _ = 2 * (M * M ^ 120) := by ac_rfl
        _ ≤ 2 * M ^ 121 := Nat.mul_le_mul_left 2 (mul_pow_le_pow B.hM1 (by omega)))
    have h2 : 2 * M ^ 121 + 2 ≤ 4 * M ^ 121 := by
      have : 1 ≤ M ^ 121 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric ((List.range x.m).map _) ≤ 16 * M ^ 122
    exact h1.trans ((mul_lin_pow_le (c1 := 2) (c2 := 4) B.hM1
        (by have := B.hm; have := B.hM2; omega) h2).trans
      (Nat.mul_le_mul_right _ (by omega)))
  have hes_lo : inputMetric es.2.2.2.2.1 ≤ 16 * M ^ 122 := by
    have h1 := metric_map_range_pair_le x.m (M ^ 121)
      (fun e => FixedGrid.scale (w.B ^ 120) (Coordinates.read x.edges e).2.1.1)
      (fun e _ => by
        unfold FixedGrid.scale
        have ⟨h1, h2⟩ := B.hloB e
        exact ⟨(Nat.mul_le_mul hB120 h1).trans (by rw [mul_comm]; exact mul_pow_le_pow B.hM1 (by omega)),
          (Nat.mul_le_mul hB120 h2).trans (by rw [mul_comm]; exact mul_pow_le_pow B.hM1 (by omega))⟩)
    have h2 : 2 * M ^ 121 + 3 ≤ 6 * M ^ 121 := by
      have : 1 ≤ M ^ 121 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric ((List.range x.m).map _) ≤ 16 * M ^ 122
    exact h1.trans ((mul_lin_pow_le (c1 := 2) (c2 := 6) B.hM1
        (by have := B.hm; have := B.hM2; omega) h2).trans
      (Nat.mul_le_mul_right _ (by omega)))
  have hes_dem : inputMetric es.2.2.2.2.2.1 ≤ 32 * M ^ 123 := by
    have hd := demandBuild_bounds_2 (k, x.m, x.edges, jEdges, w.B ^ 120) (2 * M) (M ^ 120)
      (fun e _ => B.hshB e) hB120
    dsimp only at hd
    have h1 := metric_list_pair_nat_le (demandBuild (k, x.m, x.edges, jEdges, w.B ^ 120)) (4 * M ^ 122)
      (fun p hp => by
        have ⟨hpa, hpb⟩ := hd.2 p hp
        have hmul : 2 * x.m * (2 * M * M ^ 120) ≤ 4 * M ^ 122 := by
          calc 2 * x.m * (2 * M * M ^ 120) ≤ 2 * M * (2 * M * M ^ 120) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 B.hm)
            _ = 4 * (M * M * M ^ 120) := by ring
            _ ≤ 4 * M ^ 122 := Nat.mul_le_mul_left 4 (mul_mul_pow_le_pow B.hM1 (by omega))
        exact ⟨hpa.trans hmul, hpb.trans hmul⟩)
    rw [hd.1] at h1
    have h2 : 2 * (4 * M ^ 122) + 3 ≤ 12 * M ^ 122 := by
      have : 1 ≤ M ^ 122 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric (demandBuild (k, x.m, x.edges, jEdges, w.B ^ 120)) ≤ 32 * M ^ 123
    exact h1.trans ((mul_lin_pow_le (c1 := 2) (c2 := 12) B.hM1
        (by have := B.hM2; omega) h2).trans
      (Nat.mul_le_mul_right _ (by omega)))
  set blkKeys := (List.range x.J).map (Coordinates.read x.blocks)
  have hbb := bucketBuild_bounds (x.K, x.J, blkKeys)
  dsimp only at hbb
  have hes_dir : inputMetric es.2.2.2.2.2.2.1 ≤ 16 * M ^ 3 := by
    have h1 := metric_map_range_pair_le x.K (M ^ 2)
      (fun b => (Coordinates.read (bucketBuild (x.K, x.J, blkKeys)).2.1 b,
        Coordinates.read (bucketBuild (x.K, x.J, blkKeys)).1 b))
      (fun b _ => by
        have h1' : Coordinates.read (bucketBuild (x.K, x.J, blkKeys)).2.1 b ≤ x.K * x.J :=
          read_nat_le_of_mem hbb.2.2.2.2.1 b
        have h2' : Coordinates.read (bucketBuild (x.K, x.J, blkKeys)).1 b ≤ x.J :=
          read_nat_le_of_mem hbb.2.2.2.1 b
        exact ⟨h1'.trans ((Nat.mul_le_mul B.hK B.hJ).trans (by rw [sq])),
          h2'.trans (B.hJ.trans (M_le_pow B.hM1 (by omega)))⟩)
    have h2 : 2 * M ^ 2 + 3 ≤ 8 * M ^ 2 := by
      have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ B.hM1; omega
    change inputMetric ((List.range x.K).map _) ≤ 16 * M ^ 3
    exact h1.trans (mul_lin_pow_le (c1 := 2) (c2 := 8) B.hM1
      (by have := B.hK; have := B.hM2; omega) h2)
  have hes_mem : inputMetric es.2.2.2.2.2.2.2.1 ≤ 6 * M ^ 2 := by
    have h1 := metric_list_nat_le (bucketBuild (x.K, x.J, blkKeys)).2.2 M
      (fun v hv => (hbb.2.2.2.2.2 v hv).trans B.hJ)
    rw [hbb.2.2.1] at h1
    change inputMetric (bucketBuild (x.K, x.J, blkKeys)).2.2 ≤ 6 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
      (by have := B.hJ; have := B.hM2; omega) (by have := B.hM2; omega))
  have hes_col : inputMetric es.2.2.2.2.2.2.2.2.1 ≤ 8 * M ^ 2 := by
    have h1 := metric_list_nat_le (List.range k) (M + 1)
      (fun v hv => by rw [List.mem_range] at hv; omega)
    simp only [List.length_range] at h1
    change inputMetric (List.range k) ≤ 8 * M ^ 2
    exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 4)
      (by have := B.hM2; omega) (by have := B.hM2; omega))
  have hes_zeros : inputMetric es.2.2.2.2.2.2.2.2.2 ≤ 8 * M := by
    have h1 := metric_list_pair_nat_le (List.replicate x.J (0, 0)) 0
      (fun p hp => by simp [List.mem_replicate] at hp; rw [hp.2]; exact ⟨le_rfl, le_rfl⟩)
    simp only [List.length_replicate] at h1
    change inputMetric (List.replicate x.J (0, 0)) ≤ 8 * M
    have := B.hJ; have := B.hM2; omega
  have hes_tot : inputMetric es ≤ 200 * M ^ 123 := by
    have := metric_prod_le es
    have := metric_prod_le es.2
    have := metric_prod_le es.2.2
    have := metric_prod_le es.2.2.2
    have := metric_prod_le es.2.2.2.2
    have := metric_prod_le es.2.2.2.2.2
    have := metric_prod_le es.2.2.2.2.2.2
    have := metric_prod_le es.2.2.2.2.2.2.2
    have := metric_prod_le es.2.2.2.2.2.2.2.2
    have : M ^ 122 ≤ M ^ 123 := Nat.pow_le_pow_right B.hM1 (by omega)
    have : M ^ 3 ≤ M ^ 123 := Nat.pow_le_pow_right B.hM1 (by omega)
    have : M ^ 2 ≤ M ^ 123 := Nat.pow_le_pow_right B.hM1 (by omega)
    have : M ≤ M ^ 123 := M_le_pow B.hM1 (by omega)
    omega
  have hpar_tot : inputMetric (wideStartupBody (x, w)).2.2.1.2.2 ≤ 4000 * M ^ 272 := by
    change inputMetric (exitParamsFromBP x w (bPowers w.B)) ≤ 4000 * M ^ 272
    rw [exitParamsFromBP_eq]
    have hM1_272 : M ≤ M ^ 272 := M_le_pow B.hM1 (by omega)
    have h1_272 : 1 ≤ M ^ 272 := Nat.one_le_pow _ _ B.hM1
    have hμ_le : x.U * w.B ^ 120 ≤ M ^ 121 :=
      (Nat.mul_le_mul B.hU hB120).trans (mul_pow_le_pow B.hM1 (by omega))
    refine (metric_13_tuple_le _ _ _ _ _ _ _ _ _ _ _ _ _ (300 * M ^ 272)
      (hμ_le.trans ((Nat.pow_le_pow_right B.hM1 (j := 272) (by omega)).trans (by omega)))
      (B.hU.trans (hM1_272.trans (by omega)))
      (by have := B.hkb; have := B.hell; have := B.hM2; omega)
      (calc 2 * w.kappaPow * w.B ^ 161 ≤ 2 * M * M ^ 161 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 B.hkp) (hBpow 161)
        _ = 2 * (M * M ^ 161) := by ac_rfl
        _ ≤ 300 * M ^ 272 := Nat.mul_le_mul (by omega) (mul_pow_le_pow B.hM1 (by omega)))
      (by have := B.hwb; have := B.hell; have := B.hM2; omega)
      (calc 4 * (x.U * w.B ^ 120) * w.B ^ 100 ≤ 4 * M ^ 121 * M ^ 100 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hμ_le) (hBpow 100)
        _ = 4 * (M ^ 121 * M ^ 100) := by ac_rfl
        _ ≤ 300 * M ^ 272 := Nat.mul_le_mul (by omega) (pow_mul_le_pow B.hM1 (by omega)))
      (calc 2 * w.B ^ 272 ≤ 2 * M ^ 272 := Nat.mul_le_mul_left 2 hB272
        _ ≤ 300 * M ^ 272 := by omega)
      ((hBpow 100).trans ((Nat.pow_le_pow_right B.hM1 (j := 272) (by omega)).trans (by omega)))
      (B.hU.trans (hM1_272.trans (by omega)))
      (B.heps.trans (hM1_272.trans (by omega)))
      (B.hdel.trans (hM1_272.trans (by omega)))
      (calc x.U * w.B ^ 101 ≤ M * M ^ 101 := Nat.mul_le_mul B.hU (hBpow 101)
        _ ≤ M ^ 272 := mul_pow_le_pow B.hM1 (by omega)
        _ ≤ 300 * M ^ 272 := by omega)
      (calc 2 * (x.U * w.B ^ 120) * w.B ^ 20 ≤ 2 * M ^ 121 * M ^ 20 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hμ_le) (hBpow 20)
        _ = 2 * (M ^ 121 * M ^ 20) := by ac_rfl
        _ ≤ 300 * M ^ 272 := Nat.mul_le_mul (by omega) (pow_mul_le_pow B.hM1 (by omega)))).trans (by omega)
  set be := (wideStartupBody (x, w)).2.2.1
  have := metric_prod_le be
  have := metric_prod_le be.2
  have : M ^ 272 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 262 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 123 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : inputMetric be.1 ≤ 4 * M ^ 262 := hpair1
  have : inputMetric be.2.1 ≤ 200 * M ^ 123 := hes_tot
  change inputMetric be ≤ 5000 * M ^ 405
  omega

private theorem ws_metric_cfg_le (x : ParsedCore) (w : WideSeeds) (M : ℕ)
    (B : WsBounds x w M) :
    inputMetric (wideStartupBody (x, w)).2.2.2 ≤ 2 ^ 54 * M ^ 405 := by
  have hBpow : ∀ p, w.B ^ p ≤ M ^ p := fun p => Nat.pow_le_pow_left B.hB p
  have hZpow : ∀ p, w.Z ^ p ≤ M ^ p := fun p => Nat.pow_le_pow_left B.hZ p
  set k := (collapseRun (rawGraph x)).1
  set jEdges := joinedEdgesOf x (collapseRun (rawGraph x)).2
  have hk' : k ≤ M + 1 := B.hk
  have hjMet' : inputMetric jEdges ≤ 12 * M ^ 2 := B.hjMet
  set cfg := (wideStartupBody (x, w)).2.2.2
  have h4a : inputMetric cfg.1 ≤ 100 * M ^ 35 := by
    have hB35 : w.B ^ 35 ≤ M ^ 35 := hBpow 35
    have hB25 : w.B ^ 25 ≤ M ^ 35 := (hBpow 25).trans (Nat.pow_le_pow_right B.hM1 (by omega))
    have hB10 : w.B ^ 10 ≤ M ^ 35 := (hBpow 10).trans (Nat.pow_le_pow_right B.hM1 (by omega))
    have hbud : w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)) ≤ 10 * M ^ 2 := by
      have h1 : 1 + (k + x.m) + 2 * (x.m + x.m) ≤ 10 * M := by
        have := B.hm; have := B.hM2; omega
      exact mul_lin_le_sq (c1 := 1) (c2 := 10) (by simpa using B.hhb) h1
    have hc1 : inputMetric cfg.1.1 ≤ 30 * M ^ 35 := by
      change inputMetric ((w.B ^ 35, w.hierGameExp, w.ell, w.B ^ 25, w.hierWidthPow),
        w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m))) ≤ 30 * M ^ 35
      have := metric_pair_le (w.B ^ 35, w.hierGameExp, w.ell, w.B ^ 25, w.hierWidthPow)
        (w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)))
      have := metric_pair_le (w.B ^ 35) (w.hierGameExp, w.ell, w.B ^ 25, w.hierWidthPow)
      have := metric_pair_le w.hierGameExp (w.ell, w.B ^ 25, w.hierWidthPow)
      have := metric_pair_le w.ell (w.B ^ 25, w.hierWidthPow)
      have := metric_pair_le (w.B ^ 25) w.hierWidthPow
      have := metric_nat_le (w.B ^ 35); have := metric_nat_le w.hierGameExp
      have := metric_nat_le w.ell; have := metric_nat_le (w.B ^ 25)
      have := metric_nat_le w.hierWidthPow
      have := metric_nat_le (w.hierBudget * (1 + (k + x.m) + 2 * (x.m + x.m)))
      have : M ^ 2 ≤ M ^ 35 := Nat.pow_le_pow_right B.hM1 (by omega)
      have : M ≤ M ^ 35 := M_le_pow B.hM1 (by omega)
      have := B.hhg; have := B.hell; have := B.hhw; have := B.hM2
      omega
    have hc2 : inputMetric cfg.1.2.1 ≤ 20 * M ^ 2 := by
      change inputMetric (k, x.m, jEdges) ≤ 20 * M ^ 2
      have := metric_pair_le k (x.m, jEdges)
      have := metric_pair_le x.m jEdges
      have := metric_nat_le k; have := metric_nat_le x.m
      have : M ≤ M ^ 2 := M_le_pow B.hM1 (by omega)
      have := B.hm; have := B.hM2; omega
    have hc3 : inputMetric cfg.1.2.2 ≤ 4 * M ^ 35 := by
      change inputMetric (w.B ^ 25, w.B ^ 10) ≤ 4 * M ^ 35
      have := metric_pair_le (w.B ^ 25) (w.B ^ 10)
      have := metric_nat_le (w.B ^ 25); have := metric_nat_le (w.B ^ 10)
      have : 1 ≤ M ^ 35 := Nat.one_le_pow _ _ B.hM1
      omega
    have := metric_prod_le cfg.1
    have := metric_prod_le cfg.1.2
    have : M ^ 2 ≤ M ^ 35 := Nat.pow_le_pow_right B.hM1 (by omega)
    omega
  have h4b : inputMetric cfg.2.1 ≤ 30 * M := by
    change inputMetric ((w.B, x.m, x.J, x.K), (w.quality, w.overlap, x.arity),
      (x.Lnum, x.Lden), (x.eps, x.U), w.floorScale) ≤ 30 * M
    have := metric_pair_le (w.B, x.m, x.J, x.K)
      ((w.quality, w.overlap, x.arity), (x.Lnum, x.Lden), (x.eps, x.U), w.floorScale)
    have := metric_pair_le w.B (x.m, x.J, x.K)
    have := metric_pair_le x.m (x.J, x.K)
    have := metric_pair_le x.J x.K
    have := metric_pair_le (w.quality, w.overlap, x.arity)
      ((x.Lnum, x.Lden), (x.eps, x.U), w.floorScale)
    have := metric_pair_le w.quality (w.overlap, x.arity)
    have := metric_pair_le w.overlap x.arity
    have := metric_pair_le (x.Lnum, x.Lden) ((x.eps, x.U), w.floorScale)
    have := metric_pair_le x.Lnum x.Lden
    have := metric_pair_le (x.eps, x.U) w.floorScale
    have := metric_pair_le x.eps x.U
    have := metric_nat_le w.B; have := metric_nat_le x.m; have := metric_nat_le x.J
    have := metric_nat_le x.K; have := metric_nat_le w.quality; have := metric_nat_le w.overlap
    have := metric_nat_le x.arity; have := metric_nat_le x.Lnum; have := metric_nat_le x.Lden
    have := metric_nat_le x.eps; have := metric_nat_le x.U; have := metric_nat_le w.floorScale
    have := B.hB; have := B.hm; have := B.hJ; have := B.hK; have := B.hq; have := B.hov
    have := B.harity; have := B.hLnum; have := B.hLden; have := B.heps; have := B.hU
    have := B.hfl; have := B.hM2
    omega
  have h4c : inputMetric cfg.2.2.1 ≤ 200 * M ^ 4 := by
    set ss := cfg.2.2.1
    have hdims : inputMetric ss.1 ≤ 10 * M := by
      change inputMetric (k, x.m, x.J, x.K) ≤ 10 * M
      have := metric_pair_le k (x.m, x.J, x.K)
      have := metric_pair_le x.m (x.J, x.K)
      have := metric_pair_le x.J x.K
      have := metric_nat_le k; have := metric_nat_le x.m
      have := metric_nat_le x.J; have := metric_nat_le x.K
      have := B.hm; have := B.hJ; have := B.hK; have := B.hM2; omega
    have hends : inputMetric ss.2.1 ≤ 20 * M ^ 2 := by
      have h1 := metric_map_range_triple_le x.m (M + 1)
        (fun e => let uv := Coordinates.read jEdges e; (uv.1, uv.2, (Coordinates.read x.edges e).2.2.1))
        (fun e _ => by
          have ⟨hu, hv⟩ := read_parts_le_of_mem B.hjMem e
          exact ⟨hu, hv, (B.hgrpB e).trans (Nat.le_succ _)⟩)
      change inputMetric ((List.range x.m).map _) ≤ 20 * M ^ 2
      exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 10)
        (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
    have hbl : inputMetric ss.2.2.1 ≤ 6 * M ^ 2 := by
      have h1 := metric_map_range_nat_le x.J M (fun j => Coordinates.read x.blocks j)
        (fun j _ => read_nat_le_of_mem B.hblks j)
      change inputMetric ((List.range x.J).map _) ≤ 6 * M ^ 2
      exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 3)
        (by have := B.hJ; have := B.hM2; omega) (by have := B.hM2; omega))
    have hincM : inputMetric ss.2.2.2.1 ≤ 30 * M ^ 2 := by
      have hi := incBuild_bounds (k, x.m, jEdges)
      dsimp only at hi
      have hi1 : inputMetric (incBuild (k, x.m, jEdges)).1 ≤ 12 * M ^ 2 := by
        have h1 := metric_list_nat_le _ (2 * M)
          (fun e he => (hi.2.2.1 e he).trans (by have := B.hm; omega))
        rw [hi.1] at h1
        exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 6)
          (by have := B.hM2; omega) (by have := B.hM2; omega))
      have hi2 : inputMetric (incBuild (k, x.m, jEdges)).2 ≤ 12 * M ^ 2 := by
        have h1 := metric_list_nat_le _ M (fun e he => (hi.2.2.2 e he).trans B.hm)
        have hlen : (incBuild (k, x.m, jEdges)).2.length ≤ 2 * M :=
          hi.2.1.trans (by have := B.hm; omega)
        exact h1.trans ((mul_lin_le_sq (c1 := 3) (c2 := 3)
          (by have := B.hM2; omega) (by have := B.hM2; omega)).trans
            (Nat.mul_le_mul_right _ (by omega)))
      have := metric_prod_le (incBuild (k, x.m, jEdges))
      change inputMetric (incBuild (k, x.m, jEdges)) ≤ 30 * M ^ 2
      omega
    have hcoeffM : inputMetric ss.2.2.2.2.2.1 ≤ 12 * M ^ 2 := by
      have h1 := metric_map_range_pair_le x.m M
        (fun e => ((Coordinates.read x.edges e).2.2.2, 0))
        (fun e _ => ⟨B.hcoeffB e, Nat.zero_le _⟩)
      change inputMetric ((List.range x.m).map _) ≤ 12 * M ^ 2
      exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 6)
        (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
    have hdemM : inputMetric ss.2.2.2.2.2.2.1 ≤ 30 * M ^ 3 := by
      have hd := demandBuild_bounds_2 (k, x.m, x.edges, jEdges, 1) (2 * M) 1
        (fun e _ => B.hshB e) le_rfl
      dsimp only at hd
      have h1 := metric_list_pair_nat_le (demandBuild (k, x.m, x.edges, jEdges, 1)) (4 * M ^ 2)
        (fun p hp => by
          have ⟨ha, hb⟩ := hd.2 p hp
          have hmul : 2 * x.m * (2 * M * 1) ≤ 4 * M ^ 2 := by
            have := mul_lin_le_sq (M := M) (c1 := 2) (c2 := 2) (a := 2 * x.m) (b := 2 * M * 1)
              (by have := B.hm; omega) (by omega)
            simpa using this
          exact ⟨ha.trans hmul, hb.trans hmul⟩)
      rw [hd.1] at h1
      have h2 : 2 * (4 * M ^ 2) + 3 ≤ 15 * M ^ 2 := by
        have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ B.hM1; omega
      change inputMetric (demandBuild (k, x.m, x.edges, jEdges, 1)) ≤ 30 * M ^ 3
      exact h1.trans (mul_lin_pow_le (c1 := 2) (c2 := 15) B.hM1 (by have := B.hM2; omega) h2)
    have hcapM : inputMetric ss.2.2.2.2.2.2.2 ≤ 16 * M ^ 2 := by
      have h1 := metric_map_range_pair_le x.m (2 * M)
        (fun e => (capRawNum (Coordinates.read x.edges e), 0))
        (fun e _ => ⟨B.hcapB e, Nat.zero_le _⟩)
      change inputMetric ((List.range x.m).map _) ≤ 16 * M ^ 2
      exact h1.trans (mul_lin_le_sq (c1 := 2) (c2 := 8)
        (by have := B.hm; have := B.hM2; omega) (by have := B.hM2; omega))
    have := metric_prod_le ss
    have := metric_prod_le ss.2
    have := metric_prod_le ss.2.2
    have := metric_prod_le ss.2.2.2
    have := metric_prod_le ss.2.2.2.2
    have := metric_prod_le ss.2.2.2.2.2
    have := metric_prod_le ss.2.2.2.2.2.2
    have hUmet : inputMetric ss.2.2.2.2.1 ≤ M + 1 :=
      (metric_nat_le x.U).trans (Nat.add_le_add_right B.hU 1)
    have : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right B.hM1 (by omega)
    have : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right B.hM1 (by omega)
    have : M ≤ M ^ 4 := M_le_pow B.hM1 (by omega)
    have := B.hM2
    omega
  have h4d : inputMetric cfg.2.2.2.1 ≤ 24 * M ^ 2 := by
    change inputMetric ((k, x.m, x.J), jEdges) ≤ 24 * M ^ 2
    have := metric_pair_le (k, x.m, x.J) jEdges
    have := metric_pair_le k (x.m, x.J)
    have := metric_pair_le x.m x.J
    have := metric_nat_le k; have := metric_nat_le x.m; have := metric_nat_le x.J
    have : M ≤ M ^ 2 := M_le_pow B.hM1 (by omega)
    have := B.hm; have := B.hJ; have := B.hM2; omega
  have h4e : inputMetric cfg.2.2.2.2 ≤ 2 ^ 53 * M ^ 388 := by
    have hclog : Nat.clog 2 (w.unit + 1) ≤ w.unit + 1 := clog2_le_self (w.unit + 1)
    have hZ2 : w.Z ^ 2 ≤ M ^ 388 := (hZpow 2).trans (Nat.pow_le_pow_right B.hM1 (by omega))
    have hZ4 : w.Z ^ 4 ≤ M ^ 388 := (hZpow 4).trans (Nat.pow_le_pow_right B.hM1 (by omega))
    have hZ7 : w.Z ^ 7 ≤ M ^ 388 := (hZpow 7).trans (Nat.pow_le_pow_right B.hM1 (by omega))
    have hZ388 : w.Z ^ 388 ≤ M ^ 388 := hZpow 388
    have hM_388 : M ≤ M ^ 388 := M_le_pow B.hM1 (by omega)
    have h1_388 : 1 ≤ M ^ 388 := Nat.one_le_pow _ _ B.hM1
    have hss : inputMetric cfg.2.2.2.2.1 ≤ (2 ^ 52 + 200) * M ^ 388 := by
      change inputMetric ((w.unit, w.Z, 4 * w.unit),
        (w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388),
        (w.Z, w.Z), 64 * w.Z ^ 2) ≤ (2 ^ 52 + 200) * M ^ 388
      have := metric_pair_le (w.unit, w.Z, 4 * w.unit)
        ((w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388), (w.Z, w.Z), 64 * w.Z ^ 2)
      have := metric_pair_le w.unit (w.Z, 4 * w.unit)
      have := metric_pair_le w.Z (4 * w.unit)
      have := metric_pair_le (w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388)
        ((w.Z, w.Z), 64 * w.Z ^ 2)
      have := metric_pair_le w.unit (Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388)
      have := metric_pair_le (Nat.clog 2 (w.unit + 1) + 6) (2 ^ 52 * w.Z ^ 388)
      have := metric_pair_le (w.Z, w.Z) (64 * w.Z ^ 2)
      have := metric_pair_le w.Z w.Z
      have := metric_nat_le w.unit; have := metric_nat_le w.Z
      have := metric_nat_le (4 * w.unit)
      have := metric_nat_le (Nat.clog 2 (w.unit + 1) + 6)
      have := metric_nat_le (2 ^ 52 * w.Z ^ 388)
      have := metric_nat_le (64 * w.Z ^ 2)
      have hcl_le : Nat.clog 2 (w.unit + 1) + 6 ≤ 8 * M := by
        have := B.hunit; have := B.hM2; omega
      have hbig : 2 ^ 52 * w.Z ^ 388 ≤ 2 ^ 52 * M ^ 388 := Nat.mul_le_mul_left _ hZ388
      have := B.hunit; have := B.hZ
      omega
    have hrs : inputMetric cfg.2.2.2.2.2.1 ≤ 100 * M ^ 388 := by
      change inputMetric ((w.Z, w.Z), (w.Z ^ 7, w.Z, w.Z),
        (4 * w.unit, w.Z ^ 4, 4 * w.unit)) ≤ 100 * M ^ 388
      have := metric_pair_le (w.Z, w.Z) ((w.Z ^ 7, w.Z, w.Z), (4 * w.unit, w.Z ^ 4, 4 * w.unit))
      have := metric_pair_le w.Z w.Z
      have := metric_pair_le (w.Z ^ 7, w.Z, w.Z) (4 * w.unit, w.Z ^ 4, 4 * w.unit)
      have := metric_pair_le (w.Z ^ 7) (w.Z, w.Z)
      have := metric_pair_le (4 * w.unit) (w.Z ^ 4, 4 * w.unit)
      have := metric_pair_le (w.Z ^ 4) (4 * w.unit)
      have := metric_nat_le w.Z; have := metric_nat_le (w.Z ^ 7)
      have := metric_nat_le (4 * w.unit); have := metric_nat_le (w.Z ^ 4)
      have := B.hZ; have := B.hunit
      omega
    have hfs : inputMetric cfg.2.2.2.2.2.2.1 ≤ 100 * M ^ 388 := by
      change inputMetric ((w.unit, w.Z, 4 * w.unit), w.Z ^ 2) ≤ 100 * M ^ 388
      have := metric_pair_le (w.unit, w.Z, 4 * w.unit) (w.Z ^ 2)
      have := metric_pair_le w.unit (w.Z, 4 * w.unit)
      have := metric_pair_le w.Z (4 * w.unit)
      have := metric_nat_le w.unit; have := metric_nat_le w.Z
      have := metric_nat_le (4 * w.unit); have := metric_nat_le (w.Z ^ 2)
      have := B.hunit; have := B.hZ
      omega
    have hrp : inputMetric cfg.2.2.2.2.2.2.2 ≤ M + 1 :=
      (metric_nat_le w.reps).trans (Nat.add_le_add_right B.hreps 1)
    have := metric_prod_le cfg.2.2.2.2
    have := metric_prod_le cfg.2.2.2.2.2
    have := metric_prod_le cfg.2.2.2.2.2.2
    omega
  have := metric_prod_le cfg
  have := metric_prod_le cfg.2
  have := metric_prod_le cfg.2.2
  have := metric_prod_le cfg.2.2.2
  have : M ^ 388 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 35 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 4 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ^ 2 ≤ M ^ 405 := Nat.pow_le_pow_right B.hM1 (by omega)
  have : M ≤ M ^ 405 := M_le_pow B.hM1 (by omega)
  change inputMetric cfg ≤ 2 ^ 54 * M ^ 405
  omega

theorem wideStartup_metric_le_aux {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    ∃ C e : ℕ, ∀ inp : Stage1Input Store,
      let x := inp.1
      let w := inp.2.1
      let s := inp.2.2.1
      let xs := inp.2.2.2
      inputMetric (wideStartupImpl inp).2 ≤
        C * (inputMetric (x, s, xs) + w.baseScale) ^ e := by
  refine ⟨2 ^ 55, 405, fun inp => ?_⟩
  set x := inp.1
  set w := inp.2.1
  set s := inp.2.2.1
  set xs := inp.2.2.2
  set M := inputMetric (x, s, xs) + w.baseScale
  have hM2 : 2 ≤ M := by
    have : 2 ≤ w.baseScale := by unfold WideSeeds.baseScale WideSeeds.smallSum; omega
    omega
  have hM1 : 1 ≤ M := by omega
  have hxM : inputMetric x ≤ M :=
    (metric_fst_le x (s, xs)).trans (Nat.le_add_right _ _)
  have hsM : inputMetric s ≤ M :=
    ((metric_fst_le s xs).trans (metric_snd_le x (s, xs))).trans (Nat.le_add_right _ _)
  have hxsM : inputMetric xs ≤ M :=
    ((metric_snd_le s xs).trans (metric_snd_le x (s, xs))).trans (Nat.le_add_right _ _)
  have hbase : w.baseScale ≤ M := Nat.le_add_left _ _
  have B := mkWsBounds x w M hM2 hxM hbase
  set body := wideStartupBody (x, w)
  have htop : inputMetric (wideStartupImpl inp).2 ≤
      inputMetric body.1 + (inputMetric xs + 1) + inputMetric body.2.1 +
      inputMetric body.2.2.1 + inputMetric body.2.2.2 + inputMetric s := by
    have h1 := metric_pair_le body.1 ((xs, 0), body.2.1, body.2.2.1, body.2.2.2, s)
    have h2 := metric_pair_le (xs, 0) (body.2.1, body.2.2.1, body.2.2.2, s)
    have h3 := metric_pair_le xs (0 : ℕ)
    have h4 := metric_pair_le body.2.1 (body.2.2.1, body.2.2.2, s)
    have h5 := metric_pair_le body.2.2.1 (body.2.2.2, s)
    have h6 := metric_pair_le body.2.2.2 s
    have h0 : inputMetric (0 : ℕ) ≤ 1 := metric_nat_le 0
    change inputMetric (body.1, (xs, 0), body.2.1, body.2.2.1, body.2.2.2, s) ≤ _
    omega
  have hc1 : inputMetric body.1 ≤ 2000 * M ^ 405 := ws_metric_cursor_le x w M B
  have hc2 : inputMetric body.2.1 ≤ 2000 * M ^ 405 := ws_metric_trim_le x w M B
  have hc3 : inputMetric body.2.2.1 ≤ 5000 * M ^ 405 := ws_metric_benv_le x w M B
  have hc4 : inputMetric body.2.2.2 ≤ 2 ^ 54 * M ^ 405 := ws_metric_cfg_le x w M B
  have : M ≤ M ^ 405 := M_le_pow hM1 (by omega)
  have : 1 ≤ M ^ 405 := Nat.one_le_pow _ _ hM1
  change inputMetric (wideStartupImpl inp).2 ≤ 2 ^ 55 * M ^ 405
  omega

end BlockFlow.Word.Program.StartupImpl.WideStartup
