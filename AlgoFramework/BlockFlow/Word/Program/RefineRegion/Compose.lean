import BlockFlow.Word.Program.RefineRegion.Primitives
import BlockFlow.Word.Program.RefineRegion.CopyFullCtx
import BlockFlow.Word.Program.Startup
import MachineKit.VerifiedRegionWork

/-!
# WP6 helper: compositional region for `compiledRefine`

Composes all six frozen sub-regions for `compiledRefine E setupBuild`:
1. Range guard (`rangeGuardRegion`) and split numerators (`splitNumeratorsRegion`);
2. Quantized hierarchy (`Native.Hierarchy.Prepare.call.region`);
3. Per-call parameters (`Params.params_region`);
4. Setup preparation (`setupPrepRegion`) and setup builder (`Setup.setup_region E`);
5. Compiled resident trial (`Trial.trialRegion` with `copyFullCtxRegion`, `liftProv`, `resReg`);
6. Rounded readout (`StageRegion.readout_region`).

All large-tuple routing uses `Wire` + `lwires` (O(1) compile time, zero heap copies except the
necessary `copyStore`, `setupStaticCopy`, `cutWordsCopy`, and `readoutStaticCopy`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.Compose

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open Engine.FixedGrid.Storage (Mutable)
open Engine.FlagRetry.Glue
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.ExtraCfg
open BlockFlow.Word.Program.RefineRegion.Primitives
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx

section Helpers

/-- Wire helper over abstract layouts. -/
private noncomputable def wired {A B : Type} [Layout A] [Layout B] [Formalgo.Code A ℕ]
    {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

private noncomputable def addNatRegion : VerifiedRegion (fun p : ℕ × ℕ => p.1 + p.2) :=
  verified_action(fun p : ℕ × ℕ => p.1 + p.2)

private noncomputable def cutLenRegion :
    VerifiedRegion (fun c : Setup.CutWords => (c, c.1.length)) :=
  verified_action(fun c : Setup.CutWords => (c, c.1.length))

private noncomputable def mkParamsInRegion :
    VerifiedRegion (fun z : ParamsStatic × ℕ × ℕ =>
      ((z.1.1, z.2, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2) : Params.Input)) :=
  verified_action(fun z : ParamsStatic × ℕ × ℕ =>
    ((z.1.1, z.2, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2) : Params.Input))

private noncomputable def trialScalarsRegion :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
      ((2 * z.1.1, z.1.2.1 * 2 * z.1.2.2), z.2.1 + z.2.2)) :=
  verified_action(fun z : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
    ((2 * z.1.1, z.1.2.1 * 2 * z.1.2.2), z.2.1 + z.2.2))

private noncomputable def primalSliceLenRegion :
    VerifiedRegion (fun z : ℕ × ℕ => ((0 : ℕ), 2 * z.1 + z.2)) :=
  verified_action(fun z : ℕ × ℕ => ((0 : ℕ), 2 * z.1 + z.2))

private noncomputable def oneConstRegion : VerifiedRegion (fun _ : ℕ => (1 : ℕ)) :=
  verified_action(fun _ : ℕ => (1 : ℕ))

/-- Identical copy of `Program.rangeGuardOK` (to avoid import cycles with `RefineRegion.lean`). -/
def rangeGuardOK' (S B25 B10 : ℕ) (primal : List ℕ) : Bool :=
  primal.all fun v => decide (S ≤ B25 * v ∧ v ≤ B10 * S)

/-- Identical copy of `Program.splitNumerators`. -/
def splitNumerators' (m S B25 : ℕ) (primal : List ℕ) : List ℕ :=
  (List.range (2 * m)).map fun i => B25 * Coordinates.read primal i / S

/-- Identical copy of `Program.mkParamsInput`. -/
def mkParamsInput' (cfg : SolverCfg) (cutsLen left : ℕ) : Params.Input :=
  let ps := cfg.paramsStatic
  (ps.1, (cutsLen, left), ps.2.1, ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2)

/-- Identical copy of `Program.mkSetupWords`. -/
def mkSetupWords' {Store : Type} (s : LoopState SolverCfg Store) (cuts : Setup.CutWords)
    (y : Params.Output) : Setup.Words :=
  let cfg := s.2.2.2.2.1
  let n := cfg.setupStatic.1.1
  let m := cfg.setupStatic.1.2.1
  let J := cfg.setupStatic.1.2.2.1
  let S := s.2.2.2.1.1.2
  let primal := s.1.2.1.1
  let prices := s.1.2.1.2
  let pt : Setup.PointWords :=
    (S,
     ((List.range m).map (Coordinates.read primal),
      (List.range m).map (fun i => Coordinates.read primal (m + i)),
      (List.range J).map (fun j => Coordinates.read primal (2 * m + j))),
     ((List.range n).map (Coordinates.read prices),
      (List.range m).map (fun i => Coordinates.read prices (n + i)),
      (List.range J).map (fun j => Coordinates.read prices (n + m + j))))
  let st : Setup.StageWords :=
    (s.1.2.2.1, s.1.2.2.2.1 ++ s.1.2.2.2.2.1 ++ s.1.2.2.2.2.2)
  let tauRatio : Ratio := ((s.1.2.2.1.1, 0), s.1.2.2.1.2)
  let ss := cfg.stepScales
  let ctxSc : BlockStep.CtxScalars :=
    (ss.1, ss.2.1, ss.2.2.1, (y.h, y.alpha, tauRatio), (y.radius, y.omega, y.rho))
  let rs := cfg.resScales
  let resW : Setup.ResWords :=
    ((y.n, rs.1.1, rs.1.2), (rs.2.1.1, rs.2.1.2.1, y.n * rs.2.1.2.2), rs.2.2)
  let fs := cfg.fineScales
  let fineW : Setup.FineWords := (fs.1, ((1, 0), 4 * y.n), fs.2)
  let scales : Setup.ScaleWords :=
    (y.n, ctxSc, (ss.2.2.2, y.mu), (y.stepH, y.stepAlpha), y.head, fineW)
  (cfg.setupStatic, pt, st, cuts, scales, resW)

/-- Identical copy of `Program.extractPrimalWords`. -/
def extractPrimalWords' (m J : ℕ) (y : Mutable) : List Parts :=
  (List.range (2 * m + J)).map fun i => FixedGrid.Storage.read y.1.1 i

/-- Identical copy of `Program.extractPriceWords`. -/
def extractPriceWords' (L J : ℕ) (y : Mutable) : List Parts :=
  (List.range (L + J)).map fun i => FixedGrid.normalize (FixedGrid.Storage.read y.1.2.1 i).1

/-- Identical copy of `Program.compiledRefine` (definitionally equal to it). -/
def compiledRefine' {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store)) :
    StageRegion.RefineCall SolverCfg Store :=
  fun s =>
    let cfg := s.2.2.2.2.1
    let S := s.2.2.2.1.1.2
    let m := cfg.setupStatic.1.2.1
    let J := cfg.setupStatic.1.2.2.1
    let xs := s.2.1.1
    let i := s.2.1.2
    if rangeGuardOK' S cfg.B25 cfg.B10 s.1.2.1.1 then
      let hIn : Native.Hierarchy.Prepare.Input :=
        (cfg.hierControls, cfg.hierGraph, splitNumerators' m S cfg.B25 s.1.2.1.1, xs, i)
      let hOut := Native.Hierarchy.Prepare.invoke hIn
      let cuts := hOut.1.2.1
      let j := hOut.1.2.2
      if hOut.1.1 = 1 then
        let pOut := Params.params (mkParamsInput' cfg cuts.1.length s.1.1.2.2)
        let sWords := mkSetupWords' s cuts pOut
        let head := (setupBuild (s.2.2.2.2.2, sWords)).2
        let attempts := 2 * cfg.reps
        let width := head.width
        let tOut := Engine.FlagRetry.reservedOutput
          (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
          ((head, attempts, width), (i + j, xs))
        let store' := head.ctx.1.1
        let nextOffset := i + j + attempts * width
        match Engine.FlagRetry.observeFlag tOut.1 with
        | none =>
          (0, (s.1, (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
        | some y =>
          let rIn : StageRegion.ReadoutInput :=
            (cfg.readoutStatic, s.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
              extractPrimalWords' m J y, extractPriceWords' cuts.1.length J y)
          let nextPt := StageRegion.Readout.output rIn
          (1, ((s.1.1, nextPt, s.1.2.2), (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
      else
        (0, (s.1, (xs, i + j), s.2.2.1, s.2.2.2.1, cfg, s.2.2.2.2.2))
    else
      (0, s)

end Helpers

section Composed

variable {Store : Type}
  [Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [Layout.MetricBound Store]

private abbrev LS := LoopState SolverCfg Store

/-- Step 1: evaluate `rangeGuardOK` and attach its 0/1 flag to `s : LoopState SolverCfg Store`. -/
private noncomputable def guardStepRegion :
    VerifiedRegion (fun s : LS (Store := Store) =>
      ((if rangeGuardOK' s.2.2.2.1.1.2 s.2.2.2.2.1.B25 s.2.2.2.2.1.B10 s.1.2.1.1 then 1 else 0), s)) :=
  let w1 : Wire (fun s : LS (Store := Store) =>
      (((s.2.2.2.1.1.2, s.2.2.2.2.1.B25, s.2.2.2.2.1.B10), s.1.2.1.1),
       (s.1.1, s.1.2.1.2, s.1.2.2, s.2))) :=
    let w := Wire.id (LS (Store := Store))
    let S := w.snd.snd.snd.fst.fst.snd
    let B25 := w.snd.snd.snd.snd.fst.fst.snd.snd.fst
    let B10 := w.snd.snd.snd.snd.fst.fst.snd.snd.snd
    let primal := w.fst.snd.fst.fst
    ((S.pair (B25.pair B10)).pair primal).pair
      (w.fst.fst.pair (w.fst.snd.fst.snd.pair (w.fst.snd.snd.pair w.snd)))
  let w2 : Wire (fun z : (((ℕ × ℕ × ℕ) × List ℕ) × ℕ) ×
      ((ℕ × ℕ × ℕ) × List Parts × BlockStageWords ×
        ((List ℕ × ℕ) × TrimStatic × BoundaryEnv × SolverCfg × Store)) =>
      ((z.1.2, (((z.2.1, (z.1.1.2, z.2.2.1), z.2.2.2.1), z.2.2.2.2) : LS (Store := Store))))) :=
    let w := Wire.id _
    let flag := w.fst.snd
    let primal := w.fst.fst.snd
    let r := w.snd
    flag.pair ((r.fst.pair ((primal.pair r.snd.fst).pair r.snd.snd.fst)).pair r.snd.snd.snd)
  (((wired w1 (by unfold w1; lwires)).thenDo (rangeGuardRegion.first _)).thenDo
    (wired w2 (by unfold w2; lwires))).congr (fun s => by
      unfold rangeGuardOK'
      rfl)

private theorem guardStepRegion_cost (s : LS (Store := Store)) :
    (guardStepRegion (Store := Store)).plan.cost s = s.1.2.1.1.length + 5 := by
  simp only [guardStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, wired, VerifiedRegion.action_cost, rangeGuardRegion_cost]
  omega

/-- Helper: hierarchy call input assembled from `s : LoopState SolverCfg Store`. -/
def hierInputOf (s : LS (Store := Store)) : Prepare.Input :=
  let cfg := s.2.2.2.2.1
  let S := s.2.2.2.1.1.2
  let m := cfg.setupStatic.1.2.1
  (cfg.hierControls, cfg.hierGraph, splitNumerators' m S cfg.B25 s.1.2.1.1, s.2.1.1, s.2.1.2)

/-- Step 2: compute `splitNumerators` and run `Native.Hierarchy.Prepare.call.region`,
returning `(hFlag, (cuts, j), s)`. -/
private noncomputable def prepareStepRegion :
    VerifiedRegion (fun s : LS (Store := Store) =>
      let hOut := Prepare.invoke (hierInputOf s)
      (hOut.1.1, (hOut.1.2.1, hOut.1.2.2), s)) :=
  -- Move ((m, S, B25), primal) to front for `splitNumeratorsRegion`
  let w1 : Wire (fun s : LS (Store := Store) =>
      (((s.2.2.2.2.1.setupStatic.1.2.1, s.2.2.2.1.1.2, s.2.2.2.2.1.B25), s.1.2.1.1),
       (s.1.1, s.1.2.1.2, s.1.2.2, s.2))) :=
    let w := Wire.id (LS (Store := Store))
    let m := w.snd.snd.snd.snd.fst.snd.snd.fst.fst.snd.fst
    let S := w.snd.snd.snd.fst.fst.snd
    let B25 := w.snd.snd.snd.snd.fst.fst.snd.snd.fst
    let primal := w.fst.snd.fst.fst
    ((m.pair (S.pair B25)).pair primal).pair
      (w.fst.fst.pair (w.fst.snd.fst.snd.pair (w.fst.snd.snd.pair w.snd)))
  let s1 := (wired w1 (by unfold w1; lwires)).thenDo (splitNumeratorsRegion.first _)
  -- Assemble `hIn = (hierControls, hierGraph, nums, xs, i)` at front, keeping remaining fields
  let w2 : Wire (fun z : (((ℕ × ℕ × ℕ) × List ℕ) × List ℕ) ×
      ((ℕ × ℕ × ℕ) × List Parts × BlockStageWords ×
        ((List ℕ × ℕ) × TrimStatic × BoundaryEnv × SolverCfg × Store)) =>
      let cfg := z.2.2.2.2.2.2.2.1
      (((cfg.1.1, cfg.1.2.1, z.1.2, z.2.2.2.2.1.1, z.2.2.2.2.1.2) : Prepare.Input),
       (((z.2.1, (z.1.1.2, z.2.2.1), z.2.2.2.1), z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
         (cfg.1.2.2, cfg.2), z.2.2.2.2.2.2.2.2)))) :=
    let w := Wire.id _
    let primal := w.fst.fst.snd
    let nums := w.fst.snd
    let r := w.snd
    let hdr := r.fst
    let prices := r.snd.fst
    let stage := r.snd.snd.fst
    let xs := r.snd.snd.snd.fst.fst
    let idx := r.snd.snd.snd.fst.snd
    let trim := r.snd.snd.snd.snd.fst
    let benv := r.snd.snd.snd.snd.snd.fst
    let cfg := r.snd.snd.snd.snd.snd.snd.fst
    let store := r.snd.snd.snd.snd.snd.snd.snd
    let hIn := cfg.fst.fst.pair (cfg.fst.snd.fst.pair (nums.pair (xs.pair idx)))
    let rest := (hdr.pair ((primal.pair prices).pair stage)).pair
      (trim.pair (benv.pair ((cfg.fst.snd.snd.pair cfg.snd).pair store)))
    hIn.pair rest
  let s2 := (s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo (Prepare.call.region.first _)
  -- Reassemble `(hFlag, (cuts, j), s)` (dropping `nums` cleanly via `Wire`)
  let w3 : Wire (fun z : ((ℕ × Setup.CutWords × ℕ) × Prepare.Input) ×
      (BlockCursorWords × TrimStatic × BoundaryEnv ×
        ((ℕ × ℕ) × ParamsStatic × Setup.StaticWords × ReadoutStatic ×
          (StepScaleWords × ResScaleWords × FineScaleWords × ℕ)) × Store) =>
      let hIn := z.1.2
      let cfg : SolverCfg := ((hIn.1, hIn.2.1, z.2.2.2.2.1.1), z.2.2.2.2.1.2)
      let st : LS (Store := Store) :=
        (z.2.1, (hIn.2.2.2.1, hIn.2.2.2.2), z.2.2.1, z.2.2.2.1, cfg, z.2.2.2.2.2)
      (z.1.1.1, (z.1.1.2.1, z.1.1.2.2), st)) :=
    let w := Wire.id _
    let hFlag := w.fst.fst.fst
    let cuts := w.fst.fst.snd.fst
    let j := w.fst.fst.snd.snd
    let hIn := w.fst.snd
    let r := w.snd
    let cfg := (hIn.fst.pair (hIn.snd.fst.pair r.snd.snd.snd.fst.fst)).pair
      r.snd.snd.snd.fst.snd
    let st := r.fst.pair ((hIn.snd.snd.snd.fst.pair hIn.snd.snd.snd.snd).pair
      (r.snd.fst.pair (r.snd.snd.fst.pair (cfg.pair r.snd.snd.snd.snd))))
    hFlag.pair ((cuts.pair j).pair st)
  (s2.thenDo (wired w3 (by unfold w3; lwires))).congr (fun _ => rfl)

private theorem prepareStepRegion_cost (s : LS (Store := Store)) :
    (prepareStepRegion (Store := Store)).plan.cost s =
      6 * s.2.2.2.2.1.setupStatic.1.2.1 +
      Prepare.call.region.plan.cost (hierInputOf s) + 7 := by
  simp only [prepareStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, wired, VerifiedRegion.action_cost, splitNumeratorsRegion_cost]
  change 1 + (6 * s.2.2.2.2.1.setupStatic.1.2.1 + 4) + 1 +
      Prepare.call.region.plan.cost (hierInputOf s) + 1 = _
  omega

/-- Helper: `hFlag ≠ 1` fallback branch: advance tape offset by `j` and return `(0, s')`. -/
private noncomputable def hierFailRegion :
    VerifiedRegion (fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) =>
      (((0 : ℕ),
       (z.2.2.1, (z.2.2.2.1.1, z.2.2.2.1.2 + z.2.1.2), z.2.2.2.2.1, z.2.2.2.2.2.1,
         z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2)) : Refined SolverCfg Store)) :=
  let w1 : Wire (fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) =>
      ((z.2.2.2.1.2, z.2.1.2), (z.2.2.1, z.2.2.2.1.1, z.2.2.2.2))) :=
    let w := Wire.id _
    let s := w.snd.snd
    (s.snd.fst.snd.pair w.snd.fst.snd).pair (s.fst.pair (s.snd.fst.fst.pair s.snd.snd))
  let w2 : Wire (fun z : ℕ ×
      (BlockCursorWords × List ℕ × TrimStatic × BoundaryEnv × SolverCfg × Store) =>
      (((0 : ℕ), (z.2.1, (z.2.2.1, z.1), z.2.2.2)) : Refined SolverCfg Store)) :=
    let w := Wire.id _
    (Wire.zero _).pair (w.snd.fst.pair ((w.snd.snd.fst.pair w.fst).pair w.snd.snd.snd))
  (((wired w1 (by unfold w1; lwires)).thenDo (addNatRegion.first _)).thenDo
    (wired w2 (by unfold w2; lwires))).congr (fun _ => rfl)

/-- Helper: `Readout` branch when `tFlag = 1`.
Input: `(tFlag, y, nextOffset, xs, cuts, pOut, s_without_xs_store, store')` where `s_without_xs_store`
is `(s.1, s.2.2.1, s.2.2.2.1, cfg)`. -/
private abbrev PostTrialState (Store : Type) :=
  ℕ × Mutable × (ℕ × List ℕ) × Setup.CutWords × Params.Output ×
  (BlockCursorWords × TrimStatic × BoundaryEnv × SolverCfg) × Store

private def postTrialYesFn (z : PostTrialState Store) : Refined SolverCfg Store :=
  let y := z.2.1
  let nextOffset := z.2.2.1.1
  let xs := z.2.2.1.2
  let cuts := z.2.2.2.1
  let pOut := z.2.2.2.2.1
  let cur := z.2.2.2.2.2.1.1
  let trim := z.2.2.2.2.2.1.2.1
  let benv := z.2.2.2.2.2.1.2.2.1
  let cfg := z.2.2.2.2.2.1.2.2.2
  let store' := z.2.2.2.2.2.2
  let m := cfg.setupStatic.1.2.1
  let J := cfg.setupStatic.1.2.2.1
  let S := benv.1.2
  let rIn : StageRegion.ReadoutInput :=
    (cfg.readoutStatic, cur.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
      extractPrimalWords' m J y, extractPriceWords' cuts.1.length J y)
  let nextPt := StageRegion.Readout.output rIn
  (1, ((cur.1, nextPt, cur.2.2), (xs, nextOffset), trim, benv, cfg, store'))

private def postTrialNoFn (z : PostTrialState Store) : Refined SolverCfg Store :=
  let nextOffset := z.2.2.1.1
  let xs := z.2.2.1.2
  let cur := z.2.2.2.2.2.1.1
  let trim := z.2.2.2.2.2.1.2.1
  let benv := z.2.2.2.2.2.1.2.2.1
  let cfg := z.2.2.2.2.2.1.2.2.2
  let store' := z.2.2.2.2.2.2
  (0, (cur, (xs, nextOffset), trim, benv, cfg, store'))

private noncomputable def postTrialNoRegion :
    VerifiedRegion (postTrialNoFn (Store := Store)) :=
  let w : Wire (postTrialNoFn (Store := Store)) :=
    let id := Wire.id (PostTrialState Store)
    let nextOffset := id.snd.snd.fst.fst
    let xs := id.snd.snd.fst.snd
    let box := id.snd.snd.snd.snd.snd.fst
    let cur := box.fst
    let trim := box.snd.fst
    let benv := box.snd.snd.fst
    let cfg := box.snd.snd.snd
    let store' := id.snd.snd.snd.snd.snd.snd
    (Wire.zero _).pair
      (cur.pair ((xs.pair nextOffset).pair (trim.pair (benv.pair (cfg.pair store')))))
  wired w (by unfold w; lwires)

private noncomputable def postTrialYesRegion
    (readoutReg : VerifiedRegion StageRegion.Readout.output) :
    VerifiedRegion (postTrialYesFn (Store := Store)) :=
  -- Step A: copy `cfg.readoutStatic`, compute `(0, 2*m + J)`, compute `cuts.1.length`,
  -- extract primal words and price words.
  -- First copy `readoutStatic`:
  let w1 : Wire (fun z : PostTrialState Store =>
      (z.2.2.2.2.2.1.2.2.2.2.2.2.1,
       (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1.1,
        z.2.2.2.2.2.1.2.1, z.2.2.2.2.2.1.2.2.1,
        (z.2.2.2.2.2.1.2.2.2.1, z.2.2.2.2.2.1.2.2.2.2.1, z.2.2.2.2.2.1.2.2.2.2.2.1,
          z.2.2.2.2.2.1.2.2.2.2.2.2.2), z.2.2.2.2.2.2))) :=
    let w := Wire.id (PostTrialState Store)
    let y := w.snd.fst
    let tape := w.snd.snd.fst
    let cuts := w.snd.snd.snd.fst
    let pOut := w.snd.snd.snd.snd.fst
    let box := w.snd.snd.snd.snd.snd.fst
    let cur := box.fst
    let trim := box.snd.fst
    let benv := box.snd.snd.fst
    let cfg := box.snd.snd.snd
    let store' := w.snd.snd.snd.snd.snd.snd
    let rs := cfg.snd.snd.snd.fst
    let cfgRest := cfg.fst.pair (cfg.snd.fst.pair (cfg.snd.snd.fst.pair cfg.snd.snd.snd.snd))
    rs.pair (y.pair (tape.pair (cuts.pair (pOut.pair (cur.pair (trim.pair (benv.pair
      (cfgRest.pair store'))))))))
  let s1 := (wired w1 (by unfold w1; lwires)).thenDo (readoutStaticCopy.first _)
  -- Step B: compute `(cuts, cuts.1.length)` and `(0, 2*m + J)` via `parRegion`
  let w2 : Wire (fun z : (ReadoutStatic × ReadoutStatic) ×
      (Mutable × (ℕ × List ℕ) × Setup.CutWords × Params.Output × BlockCursorWords ×
        TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic ×
          Setup.StaticWords × (StepScaleWords × ResScaleWords × FineScaleWords × ℕ)) ×
        Store) =>
      ((z.2.2.2.1, (z.2.2.2.2.2.2.2.2.1.2.2.1.1.2.1, z.2.2.2.2.2.2.2.2.1.2.2.1.1.2.2.1)),
       (z.1, z.2.1, z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
        z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) :=
    let w := Wire.id _
    let r := w.snd
    let cuts := r.snd.snd.fst
    let cfgRest := r.snd.snd.snd.snd.snd.snd.snd.fst
    let m := cfgRest.snd.snd.fst.fst.snd.fst
    let J := cfgRest.snd.snd.fst.fst.snd.snd.fst
    (cuts.pair (m.pair J)).pair
      (w.fst.pair (r.fst.pair (r.snd.fst.pair (r.snd.snd.snd.fst.pair
        (r.snd.snd.snd.snd.fst.pair (r.snd.snd.snd.snd.snd.fst.pair
          (r.snd.snd.snd.snd.snd.snd.fst.pair r.snd.snd.snd.snd.snd.snd.snd)))))))
  let s2 := (s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo
    ((parRegion cutLenRegion primalSliceLenRegion).first _)
  -- Step C: extract primal words and price words in parallel from `y.1.1` and `y.1.2.1`
  let w3 : Wire (fun z : ((Setup.CutWords × ℕ) × (ℕ × ℕ)) ×
      ((ReadoutStatic × ReadoutStatic) × Mutable × (ℕ × List ℕ) × Params.Output ×
        BlockCursorWords × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic ×
          Setup.StaticWords × (StepScaleWords × ResScaleWords × FineScaleWords × ℕ)) ×
        Store) =>
      let y := z.2.2.1
      let cfgRest := z.2.2.2.2.2.2.2.2.1
      let J := cfgRest.2.2.1.1.2.2.1
      (((z.1.2, y.1.1), ((z.1.1.2, J), y.1.2.1)),
       (z.1.1.1, z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
        z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))) :=
    let w := Wire.id _
    let cuts := w.fst.fst.fst
    let L := w.fst.fst.snd
    let pSlice := w.fst.snd
    let r := w.snd
    let y := r.snd.fst
    let cfgRest := r.snd.snd.snd.snd.snd.snd.snd.fst
    let J := cfgRest.snd.snd.fst.fst.snd.snd.fst
    ((pSlice.pair y.fst.fst).pair ((L.pair J).pair y.fst.snd.fst)).pair
      (cuts.pair (r.fst.pair (r.snd.snd.fst.pair (r.snd.snd.snd.fst.pair
        (r.snd.snd.snd.snd.fst.pair (r.snd.snd.snd.snd.snd.fst.pair
          (r.snd.snd.snd.snd.snd.snd.fst.pair r.snd.snd.snd.snd.snd.snd.snd)))))))
  let s3 := (s2.thenDo (wired w3 (by unfold w3; lwires))).thenDo
    ((parRegion slicePartsRegion extractPriceWordsRegion).first _)
  -- Step D: assemble `ReadoutInput` at front and run `readoutReg`
  let w4 : Wire (fun z :
      ((((ℕ × ℕ) × List Parts) × List Parts) × (((ℕ × ℕ) × List (Parts × Parts × ℕ)) × List Parts)) ×
      (Setup.CutWords × (ReadoutStatic × ReadoutStatic) × (ℕ × List ℕ) × Params.Output ×
        BlockCursorWords × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic ×
          Setup.StaticWords × (StepScaleWords × ResScaleWords × FineScaleWords × ℕ)) ×
        Store) =>
      let cuts := z.2.1
      let rs1 := z.2.2.1.1
      let rs2 := z.2.2.1.2
      let tape := z.2.2.2.1
      let pOut := z.2.2.2.2.1
      let cur := z.2.2.2.2.2.1
      let trim := z.2.2.2.2.2.2.1
      let benv := z.2.2.2.2.2.2.2.1
      let cfgRest := z.2.2.2.2.2.2.2.2.1
      let store' := z.2.2.2.2.2.2.2.2.2
      let S := benv.1.2
      let rIn : StageRegion.ReadoutInput :=
        (rs2, cur.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH), z.1.1.2, z.1.2.2)
      let cfg : SolverCfg := (cfgRest.1, cfgRest.2.1, cfgRest.2.2.1, rs1, cfgRest.2.2.2)
      (rIn, (cur.1, cur.2.2, (tape.2, tape.1), trim, benv, cfg, store'))) :=
    let w := Wire.id _
    let primalW := w.fst.fst.snd
    let priceW := w.fst.snd.snd
    let r := w.snd
    let cuts := r.fst
    let rs1 := r.snd.fst.fst
    let rs2 := r.snd.fst.snd
    let nextOff := r.snd.snd.fst.fst
    let xs := r.snd.snd.fst.snd
    let pOut := r.snd.snd.snd.fst
    let cur := r.snd.snd.snd.snd.fst
    let trim := r.snd.snd.snd.snd.snd.fst
    let benv := r.snd.snd.snd.snd.snd.snd.fst
    let cfgRest := r.snd.snd.snd.snd.snd.snd.snd.fst
    let store' := r.snd.snd.snd.snd.snd.snd.snd.snd
    let S := benv.fst.snd
    let pN := pOut.fst
    let pStepH := pOut.snd.snd.snd.snd.snd.fst
    let pStepAlpha := pOut.snd.snd.snd.snd.snd.snd
    let rIn := rs2.pair (cur.snd.fst.pair (cuts.pair ((S.pair (pN.pair (pStepAlpha.pair pStepH))).pair
      (primalW.pair priceW))))
    let cfg := cfgRest.fst.pair (cfgRest.snd.fst.pair (cfgRest.snd.snd.fst.pair
      (rs1.pair cfgRest.snd.snd.snd)))
    rIn.pair (cur.fst.pair (cur.snd.snd.pair ((xs.pair nextOff).pair (trim.pair (benv.pair
      (cfg.pair store'))))))
  let s4 := (s3.thenDo (wired w4 (by unfold w4; lwires))).thenDo (readoutReg.first _)
  -- Step E: attach flag `1` and reassemble `Refined SolverCfg Store`
  let w5 : Wire (fun z : StageRegion.PointWords ×
      ((ℕ × ℕ × ℕ) × BlockStageWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv ×
        SolverCfg × Store) =>
      ((0 : ℕ), (((z.2.1, z.1, z.2.2.1), z.2.2.2) : LS (Store := Store)))) :=
    let w := Wire.id _
    let nextPt := w.fst
    let r := w.snd
    (Wire.zero _).pair ((r.fst.pair (nextPt.pair r.snd.fst)).pair r.snd.snd)
  ((s4.thenDo (wired w5 (by unfold w5; lwires))).thenDo (oneConstRegion.first _)).congr (fun z => by
    unfold postTrialYesFn extractPrimalWords' extractPriceWords'
    simp only [Nat.zero_add]
    rfl)

private theorem postTrialYesRegion_cost
    (readoutReg : VerifiedRegion StageRegion.Readout.output)
    (z : PostTrialState Store) :
    (postTrialYesRegion readoutReg).plan.cost z ≤
      readoutStaticCopy.plan.cost z.2.2.2.2.2.1.2.2.2.readoutStatic +
      (3 * (2 * z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1 +
        z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1) + 4) +
      (3 * (z.2.2.2.1.1.length + z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1) + 4) +
      readoutReg.plan.cost
        (z.2.2.2.2.2.1.2.2.2.readoutStatic, z.2.2.2.2.2.1.1.2.1, z.2.2.2.1,
          (z.2.2.2.2.2.1.2.2.1.1.2, z.2.2.2.2.1.n, z.2.2.2.2.1.stepAlpha, z.2.2.2.2.1.stepH),
          extractPrimalWords' z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1
            z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1 z.2.1,
          extractPriceWords' z.2.2.2.1.1.length
            z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1 z.2.1) + 25 := by
  have h1 :
      slicePartsRegion.plan.cost
        ((0, 2 * z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1 + z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1),
          z.2.1.1.1) =
        3 * (2 * z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1 +
          z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1) + 4 := rfl
  have h2 := extractPriceWordsRegion_cost
    ((z.2.2.2.1.1.length, z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1), z.2.1.1.2.1)
  have hpr : (List.range (2 * z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1 +
      z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1)).map
      (fun i => Coordinates.read z.2.1.1.1 (0 + i)) =
      extractPrimalWords' z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.1
        z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1 z.2.1 := by
    unfold extractPrimalWords'
    simp only [Nat.zero_add]
  have hprc : (List.range (z.2.2.2.1.1.length + z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1)).map
      (fun i => FixedGrid.normalize (FixedGrid.Storage.read z.2.1.1.2.1 i).1) =
      extractPriceWords' z.2.2.2.1.1.length
        z.2.2.2.2.2.1.2.2.2.setupStatic.1.2.2.1 z.2.1 := rfl
  simp only [postTrialYesRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, parRegion_cost, wired, VerifiedRegion.action_cost,
    cutLenRegion, primalSliceLenRegion, oneConstRegion]
  dsimp only [SolverCfg.readoutStatic, SolverCfg.setupStatic, Params.Output.n,
    Params.Output.stepAlpha, Params.Output.stepH] at h1 h2 hpr hprc ⊢
  rw [hpr, hprc]
  change 1 + readoutStaticCopy.plan.cost z.2.2.2.2.2.1.2.2.2.2.2.2.1 + 1 +
      (1 + (1 + 1 + 1)) + 1 +
      (slicePartsRegion.plan.cost _ + (1 + extractPriceWordsRegion.plan.cost _ + 1)) +
      1 + readoutReg.plan.cost _ + 1 + 1 ≤ _
  omega

/-- Step 3 (`hFlag = 1` branch): `Params` → `setupPrepRegion` → `setupReg` → `copyStore` →
`Trial.trialRegion` → branch on `tFlag = 1` (`Readout` vs fallback). -/
private noncomputable def hierYesRegion (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (setupReg : VerifiedRegion setupBuild)
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
    (resReg : VerifiedRegion
      (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
    (paramsReg : VerifiedRegion (fun x : Params.Input => (x, Params.params x)))
    (readoutReg : VerifiedRegion StageRegion.Readout.output) :
    VerifiedRegion (fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) =>
      let cuts := z.2.1.1
      let j := z.2.1.2
      let s := z.2.2
      let cfg := s.2.2.2.2.1
      let S := s.2.2.2.1.1.2
      let m := cfg.setupStatic.1.2.1
      let J := cfg.setupStatic.1.2.2.1
      let xs := s.2.1.1
      let i := s.2.1.2
      let pOut := Params.params (mkParamsInput' cfg cuts.1.length s.1.1.2.2)
      let sWords := mkSetupWords' s cuts pOut
      let head := (setupBuild (s.2.2.2.2.2, sWords)).2
      let attempts := 2 * cfg.reps
      let width := head.width
      let tOut := Engine.FlagRetry.reservedOutput
        (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
        ((head, attempts, width), (i + j, xs))
      let store' := head.ctx.1.1
      let nextOffset := i + j + attempts * width
      match Engine.FlagRetry.observeFlag tOut.1 with
      | none => (0, (s.1, (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
      | some y =>
        let rIn : StageRegion.ReadoutInput :=
          (cfg.readoutStatic, s.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
            extractPrimalWords' m J y, extractPriceWords' cuts.1.length J y)
        let nextPt := StageRegion.Readout.output rIn
        (1, ((s.1.1, nextPt, s.1.2.2), (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))) :=
  -- 3a: compute `cuts.1.length` and `pOut := Params.params pIn`
  let w1 : Wire (fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) =>
      (z.2.1.1, (z.2.1.2, z.2.2))) :=
    let w := Wire.id _
    w.snd.fst.fst.pair (w.snd.fst.snd.pair w.snd.snd)
  let s1 := (wired w1 (by unfold w1; lwires)).thenDo (cutLenRegion.first _)
  let w2 : Wire (fun z : (Setup.CutWords × ℕ) × (ℕ × LS (Store := Store)) =>
      ((z.2.2.2.2.2.2.1.paramsStatic, (z.1.2, z.2.2.1.1.2.2)), (z.1.1, z.2))) :=
    let w := Wire.id _
    let cuts := w.fst.fst
    let cutsLen := w.fst.snd
    let s := w.snd.snd
    let ps := s.snd.snd.snd.snd.fst.snd.fst
    let left := s.fst.fst.snd.snd
    (ps.pair (cutsLen.pair left)).pair (cuts.pair w.snd)
  let s2 := ((s1.thenDo (wired w2 (by unfold w2; lwires))).thenDo (mkParamsInRegion.first _)).thenDo
    (paramsReg.first _)
  -- 3b: assemble `SetupPrepIn` and run `setupPrepRegion`
  let w3 : Wire (fun z : (Params.Input × Params.Output) ×
      (Setup.CutWords × ℕ × LS (Store := Store)) =>
      let cuts := z.2.1
      let j := z.2.2.1
      let s := z.2.2.2
      let cfg := s.2.2.2.2.1
      let prepIn : SetupPrepIn :=
        (cfg.setupStatic, s.1.2.1, s.1.2.2, cuts, s.2.2.2.1.1.2, z.1.2,
          cfg.stepScales, cfg.resScales, cfg.fineScales)
      (prepIn, (j, s.1.1, s.2.1, s.2.2.1, s.2.2.2.1,
        (cfg.1, cfg.2.1, cfg.2.2.2.1, cfg.2.2.2.2.2.2.2), s.2.2.2.2.2))) :=
    let w := Wire.id _
    let pOut := w.fst.snd
    let cuts := w.snd.fst
    let j := w.snd.snd.fst
    let s := w.snd.snd.snd
    let cfg := s.snd.snd.snd.snd.fst
    let setupSt := cfg.snd.snd.fst
    let pt := s.fst.snd.fst
    let stage := s.fst.snd.snd
    let S := s.snd.snd.snd.fst.fst.snd
    let stepSc := cfg.snd.snd.snd.snd.fst
    let resSc := cfg.snd.snd.snd.snd.snd.fst
    let fineSc := cfg.snd.snd.snd.snd.snd.snd.fst
    let reps := cfg.snd.snd.snd.snd.snd.snd.snd
    let prepIn := setupSt.pair (pt.pair (stage.pair (cuts.pair (S.pair
      (pOut.pair (stepSc.pair (resSc.pair fineSc)))))))
    let cfgTail := cfg.fst.pair (cfg.snd.fst.pair (cfg.snd.snd.snd.fst.pair reps))
    prepIn.pair (j.pair (s.fst.fst.pair (s.snd.fst.pair (s.snd.snd.fst.pair
      (s.snd.snd.snd.fst.pair (cfgTail.pair s.snd.snd.snd.snd.snd))))))
  let s3 := (s2.thenDo (wired w3 (by unfold w3; lwires))).thenDo (setupPrepRegion.first _)
  -- 3c: run `setupReg` on `(store, sWords)`
  let w4 : Wire (fun z : (SetupPrepIn × Setup.Words) ×
      (ℕ × (ℕ × ℕ × ℕ) × (List ℕ × ℕ) × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic × ReadoutStatic × ℕ) ×
        Store) =>
      ((z.2.2.2.2.2.2.2, z.1.2), (z.1.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1,
        z.2.2.2.2.2.1, z.2.2.2.2.2.2.1))) :=
    let w := Wire.id _
    let prepIn := w.fst.fst
    let sWords := w.fst.snd
    let r := w.snd
    let store := r.snd.snd.snd.snd.snd.snd
    (store.pair sWords).pair
      (prepIn.pair (r.fst.pair (r.snd.fst.pair (r.snd.snd.fst.pair
        (r.snd.snd.snd.fst.pair (r.snd.snd.snd.snd.fst.pair r.snd.snd.snd.snd.snd.fst))))))
  let s4 := (s3.thenDo (wired w4 (by unfold w4; lwires))).thenDo (setupReg.first _)
  -- 3d: copy `store' := head.ctx.1.1` via `copyStore` (dropping `sWords'` cleanly)
  let w5 : Wire (fun z : (Setup.Words × Trial.Head (Setup.FullCtx Store)) ×
      (SetupPrepIn × ℕ × (ℕ × ℕ × ℕ) × (List ℕ × ℕ) × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic × ReadoutStatic × ℕ)) =>
      (z.1.2.1.1.1, ((z.1.2.1.1.2, z.1.2.1.2, z.1.2.2), z.2))) :=
    let w := Wire.id _
    let head := w.fst.snd
    let store' := head.fst.fst.fst
    let headRest := head.fst.fst.snd.pair (head.fst.snd.pair head.snd)
    store'.pair (headRest.pair w.snd)
  let s5 := (s4.thenDo (wired w5 (by unfold w5; lwires))).thenDo (copyStore.first _)
  -- 3e: compute `((attempts, width), i + j)` and run `Trial.trialRegion`
  let w6 : Wire (fun z : (Store × Store) ×
      ((BlockStep.BlockData × Setup.ResWords × Trial.HeadCopy.Rest) ×
        SetupPrepIn × ℕ × (ℕ × ℕ × ℕ) × (List ℕ × ℕ) × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic × ReadoutStatic × ℕ)) =>
      let headRest := z.2.1
      let reps := z.2.2.2.2.2.2.2.2.2.2.2
      let draws := headRest.2.2.2.2.2.2.2.1
      let bits := headRest.2.2.2.2.2.2.2.2
      let i := z.2.2.2.2.2.1.2
      let j := z.2.2.2.1
      (((reps, draws, bits), (i, j)), z)) :=
    let w := Wire.id _
    let headRest := w.snd.fst
    let r := w.snd.snd
    let reps := r.snd.snd.snd.snd.snd.snd.snd.snd.snd
    let draws := headRest.snd.snd.snd.snd.snd.snd.snd.fst
    let bits := headRest.snd.snd.snd.snd.snd.snd.snd.snd
    let i := r.snd.snd.snd.fst.snd
    let j := r.snd.fst
    ((reps.pair (draws.pair bits)).pair (i.pair j)).pair w
  let s6 := (s5.thenDo (wired w6 (by unfold w6; lwires))).thenDo (trialScalarsRegion.first _)
  let w7 : Wire (fun z : ((ℕ × ℕ) × ℕ) ×
      ((Store × Store) ×
        (BlockStep.BlockData × Setup.ResWords × Trial.HeadCopy.Rest) ×
        SetupPrepIn × ℕ × (ℕ × ℕ × ℕ) × (List ℕ × ℕ) × TrimStatic × BoundaryEnv ×
        ((Prepare.Controls × ArcRowsWords.Input × (ℕ × ℕ)) × ParamsStatic × ReadoutStatic × ℕ)) =>
      let store1 := z.2.1.1
      let store2 := z.2.1.2
      let hr := z.2.2.1
      let head : Trial.Head (Setup.FullCtx Store) := (((store1, hr.1), hr.2.1), hr.2.2)
      let prepIn := z.2.2.2.1
      let hdr := z.2.2.2.2.2.1
      let xs := z.2.2.2.2.2.2.1.1
      let trim := z.2.2.2.2.2.2.2.1
      let benv := z.2.2.2.2.2.2.2.2.1
      let cfgTail := z.2.2.2.2.2.2.2.2.2
      let cfg : SolverCfg :=
        (cfgTail.1, cfgTail.2.1, prepIn.1, cfgTail.2.2.1,
          (prepIn.2.2.2.2.2.2.1, prepIn.2.2.2.2.2.2.2.1, prepIn.2.2.2.2.2.2.2.2, cfgTail.2.2.2))
      let cur : BlockCursorWords := (hdr, prepIn.2.1, prepIn.2.2.1)
      (((head, z.1.1.1, z.1.1.2), (z.1.2, xs)),
       (prepIn.2.2.2.1, prepIn.2.2.2.2.2.1, (cur, trim, benv, cfg), store2))) :=
    let w := Wire.id _
    let attempts := w.fst.fst.fst
    let width := w.fst.fst.snd
    let off := w.fst.snd
    let store1 := w.snd.fst.fst
    let store2 := w.snd.fst.snd
    let hr := w.snd.snd.fst
    let r := w.snd.snd.snd
    let prepIn := r.fst
    let hdr := r.snd.snd.fst
    let xs := r.snd.snd.snd.fst.fst
    let trim := r.snd.snd.snd.snd.fst
    let benv := r.snd.snd.snd.snd.snd.fst
    let cfgTail := r.snd.snd.snd.snd.snd.snd
    let head := ((store1.pair hr.fst).pair hr.snd.fst).pair hr.snd.snd
    let cfg := cfgTail.fst.pair (cfgTail.snd.fst.pair (prepIn.fst.pair
      (cfgTail.snd.snd.fst.pair (prepIn.snd.snd.snd.snd.snd.snd.fst.pair
        (prepIn.snd.snd.snd.snd.snd.snd.snd.fst.pair
          (prepIn.snd.snd.snd.snd.snd.snd.snd.snd.pair cfgTail.snd.snd.snd))))))
    let cur := hdr.pair (prepIn.snd.fst.pair prepIn.snd.snd.fst)
    ((head.pair (attempts.pair width)).pair (off.pair xs)).pair
      (prepIn.snd.snd.snd.fst.pair (prepIn.snd.snd.snd.snd.snd.fst.pair
        ((cur.pair (trim.pair (benv.pair cfg))).pair store2)))
  let trialReg := Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg
  let s7 := (s6.thenDo (wired w7 (by unfold w7; lwires))).thenDo (trialReg.first _)
  -- 3f: move `tFlag` to front (`PostTrialState`) and branch on `tFlag = 1`
  let w8 : Wire (fun z : ((Mutable × ℕ) × (ℕ × List ℕ)) ×
      (Setup.CutWords × Params.Output ×
        (BlockCursorWords × TrimStatic × BoundaryEnv × SolverCfg) × Store) =>
      ((z.1.1.2, z.1.1.1, z.1.2, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) :
        PostTrialState Store)) :=
    let w := Wire.id _
    let y := w.fst.fst.fst
    let tFlag := w.fst.fst.snd
    let tape := w.fst.snd
    let r := w.snd
    tFlag.pair (y.pair (tape.pair r))
  let tProbe : CheckedProbe (fun z : PostTrialState Store => z.1 = 1) :=
    compile_checked_probe(fun z : PostTrialState Store => z.1 = 1)
  let s8 := (s7.thenDo (wired w8 (by unfold w8; lwires))).thenDo
    (VerifiedRegion.branch (fun z : PostTrialState Store => z.1 = 1) tProbe
      (postTrialYesRegion readoutReg) postTrialNoRegion)
  s8.congr (fun z => by
    dsimp only [postTrialYesFn, postTrialNoFn, Engine.FlagRetry.observeFlag,
      Engine.FlagRetry.reservedOutput, Engine.FlagRetry.cutInput,
      setupPrepFn, mkSetupWords', mkParamsInput', Trial.Head.width, Trial.Head.ctx,
      Trial.Head.draws, Trial.Head.bits, SolverCfg.setupStatic, SolverCfg.readoutStatic,
      SolverCfg.paramsStatic, SolverCfg.stepScales, SolverCfg.resScales,
      SolverCfg.fineScales, SolverCfg.reps]
    split_ifs <;> rfl)

/-- Complete compiled `VerifiedRegion` for `compiledRefine E setupBuild`. -/
noncomputable def compiledRefineRegion (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (setupReg : VerifiedRegion setupBuild)
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
    (resReg : VerifiedRegion
      (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
    (paramsReg : VerifiedRegion (fun x : Params.Input => (x, Params.params x)))
    (readoutReg : VerifiedRegion StageRegion.Readout.output) :
    VerifiedRegion (compiledRefine' E setupBuild) :=
  let hProbe : CheckedProbe (fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) => z.1 = 1) :=
    compile_checked_probe(fun z : ℕ × (Setup.CutWords × ℕ) × LS (Store := Store) => z.1 = 1)
  let guardYes : VerifiedRegion (fun z : ℕ × LS (Store := Store) =>
      let s := z.2
      let cfg := s.2.2.2.2.1
      let S := s.2.2.2.1.1.2
      let m := cfg.setupStatic.1.2.1
      let J := cfg.setupStatic.1.2.2.1
      let xs := s.2.1.1
      let i := s.2.1.2
      let hIn : Prepare.Input :=
        (cfg.hierControls, cfg.hierGraph, splitNumerators' m S cfg.B25 s.1.2.1.1, xs, i)
      let hOut := Prepare.invoke hIn
      let cuts := hOut.1.2.1
      let j := hOut.1.2.2
      if hOut.1.1 = 1 then
        let pOut := Params.params (mkParamsInput' cfg cuts.1.length s.1.1.2.2)
        let sWords := mkSetupWords' s cuts pOut
        let head := (setupBuild (s.2.2.2.2.2, sWords)).2
        let attempts := 2 * cfg.reps
        let width := head.width
        let tOut := Engine.FlagRetry.reservedOutput
          (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
          ((head, attempts, width), (i + j, xs))
        let store' := head.ctx.1.1
        let nextOffset := i + j + attempts * width
        match Engine.FlagRetry.observeFlag tOut.1 with
        | none => (0, (s.1, (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
        | some y =>
          let rIn : StageRegion.ReadoutInput :=
            (cfg.readoutStatic, s.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
              extractPrimalWords' m J y, extractPriceWords' cuts.1.length J y)
          let nextPt := StageRegion.Readout.output rIn
          (1, ((s.1.1, nextPt, s.1.2.2), (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
      else
        (0, (s.1, (xs, i + j), s.2.2.1, s.2.2.2.1, cfg, s.2.2.2.2.2))) :=
    let wDrop : Wire (fun z : ℕ × LS (Store := Store) => z.2) := (Wire.id _).snd
    ((wired wDrop (by unfold wDrop; lwires)).thenDo
      (prepareStepRegion.thenDo
        (VerifiedRegion.branch (fun z => z.1 = 1) hProbe
          (hierYesRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg)
          hierFailRegion))).congr (fun _ => rfl)
  let guardNo : VerifiedRegion (fun z : ℕ × LS (Store := Store) =>
      ((0 : ℕ), z.2)) :=
    let w : Wire (fun z : ℕ × LS (Store := Store) => ((0 : ℕ), z.2)) :=
      (Wire.zero _).pair (Wire.id _).snd
    wired w (by unfold w; lwires)
  let gProbe : CheckedProbe (fun z : ℕ × LS (Store := Store) => z.1 = 1) :=
    compile_checked_probe(fun z : ℕ × LS (Store := Store) => z.1 = 1)
  (guardStepRegion.thenDo
    (VerifiedRegion.branch (fun z : ℕ × LS (Store := Store) => z.1 = 1) gProbe
      guardYes guardNo)).congr (fun s => by
    unfold compiledRefine'
    dsimp only
    by_cases hg : rangeGuardOK' s.2.2.2.1.1.2 s.2.2.2.2.1.B25 s.2.2.2.2.1.B10 s.1.2.1.1 = true
    · simp only [hg, ite_true]
    · simp only [hg, Bool.false_eq_true, ite_false, show (0 : ℕ) ≠ 1 by decide])

/-- Exact cost decomposition of `compiledRefineRegion` on any call passing the range guard and
hierarchy flag (`rangeGuardOK = true` and `hOut.1.1 = 1`). -/
theorem compiledRefineRegion_cost_good (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (setupReg : VerifiedRegion setupBuild)
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
    (resReg : VerifiedRegion
      (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
    (paramsReg : VerifiedRegion (fun x : Params.Input => (x, Params.params x)))
    (readoutReg : VerifiedRegion StageRegion.Readout.output)
    (s : LS (Store := Store))
    (hguard : rangeGuardOK' s.2.2.2.1.1.2 s.2.2.2.2.1.B25 s.2.2.2.2.1.B10 s.1.2.1.1 = true)
    (hflag : (Prepare.invoke (hierInputOf s)).1.1 = 1) :
    let cfg := s.2.2.2.2.1
    let S := s.2.2.2.1.1.2
    let m := cfg.setupStatic.1.2.1
    let J := cfg.setupStatic.1.2.2.1
    let xs := s.2.1.1
    let i := s.2.1.2
    let hIn := hierInputOf s
    let hOut := Prepare.invoke hIn
    let cuts := hOut.1.2.1
    let j := hOut.1.2.2
    let pIn := mkParamsInput' cfg cuts.1.length s.1.1.2.2
    let pOut := Params.params pIn
    let prepIn : SetupPrepIn :=
      (cfg.setupStatic, s.1.2.1, s.1.2.2, cuts, S, pOut,
        cfg.stepScales, cfg.resScales, cfg.fineScales)
    let sWords := mkSetupWords' s cuts pOut
    let head := (setupBuild (s.2.2.2.2.2, sWords)).2
    let tOut := Engine.FlagRetry.reservedOutput
      (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
      ((head, 2 * cfg.reps, head.width), (i + j, xs))
    (compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost s ≤
      s.1.2.1.1.length + 6 * m +
      Prepare.call.region.plan.cost hIn +
      paramsReg.plan.cost pIn +
      setupPrepRegion.plan.cost prepIn +
      setupReg.plan.cost (s.2.2.2.2.2, sWords) +
      copyStore.plan.cost head.ctx.1.1 +
      (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
        ((head, 2 * cfg.reps, head.width), (i + j, xs)) +
      (if tOut.1.2 = 1 then
        readoutStaticCopy.plan.cost cfg.readoutStatic +
        (3 * (2 * m + J) + 4) +
        (3 * (cuts.1.length + J) + 4) +
        readoutReg.plan.cost
          (cfg.readoutStatic, s.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
            extractPrimalWords' m J tOut.1.1, extractPriceWords' cuts.1.length J tOut.1.1)
       else 0) + 100 := by
  intro cfg S m J xs i hIn hOut cuts j pIn pOut prepIn sWords head tOut
  have hguard_cost := guardStepRegion_cost s
  have hprep_cost := prepareStepRegion_cost s
  have hPrepEq : setupPrepFn prepIn = sWords := rfl
  have hBranch :
      (if tOut.1.2 = 1 then
        (postTrialYesRegion readoutReg).plan.cost
          (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut, (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1)
       else
        (postTrialNoRegion (Store := Store)).plan.cost
          (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut, (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1)) ≤
      (if tOut.1.2 = 1 then
        readoutStaticCopy.plan.cost cfg.readoutStatic +
        (3 * (2 * m + J) + 4) +
        (3 * (cuts.1.length + J) + 4) +
        readoutReg.plan.cost
          (cfg.readoutStatic, s.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
            extractPrimalWords' m J tOut.1.1, extractPriceWords' cuts.1.length J tOut.1.1) + 25
       else 1) := by
    split_ifs with ht
    · exact postTrialYesRegion_cost readoutReg _
    · rfl
  have hHierYes :
      (hierYesRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost
        (1, (cuts, j), s) =
      1 + 1 + 1 + 1 + paramsReg.plan.cost pIn + 1 + setupPrepRegion.plan.cost prepIn +
        1 + setupReg.plan.cost (s.2.2.2.2.2, sWords) + 1 + copyStore.plan.cost head.ctx.1.1 +
        1 + 1 + 1 +
        (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
          ((head, 2 * cfg.reps, head.width), (i + j, xs)) + 1 +
        (1 + (if tOut.1.2 = 1 then
          (postTrialYesRegion readoutReg).plan.cost
            (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut,
              (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1)
         else
          (postTrialNoRegion (Store := Store)).plan.cost
            (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut,
              (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1))) := by
    unfold hierYesRegion
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.branch_cost, wired, VerifiedRegion.action_cost, cutLenRegion,
      mkParamsInRegion, trialScalarsRegion]
    rfl
  have hTop :
      (compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost s =
      (guardStepRegion (Store := Store)).plan.cost s +
      (1 + (1 + ((prepareStepRegion (Store := Store)).plan.cost s +
        (1 + (hierYesRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost
          (1, (cuts, j), s))))) := by
    unfold compiledRefineRegion
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost,
      hguard, ite_true, wired, VerifiedRegion.action_cost, hflag]
    rfl
  rw [hTop, hguard_cost, hprep_cost, hHierYes]
  change s.1.2.1.1.length + 5 + (1 + (1 + (6 * m + Prepare.call.region.plan.cost hIn + 7 +
    (1 + (1 + 1 + 1 + 1 + paramsReg.plan.cost pIn + 1 + setupPrepRegion.plan.cost prepIn +
      1 + setupReg.plan.cost (s.2.2.2.2.2, sWords) + 1 + copyStore.plan.cost head.ctx.1.1 +
      1 + 1 + 1 +
      (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
        ((head, 2 * cfg.reps, head.width), (i + j, xs)) + 1 +
      (1 + (if tOut.1.2 = 1 then
        (postTrialYesRegion readoutReg).plan.cost
          (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut,
            (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1)
       else
        (postTrialNoRegion (Store := Store)).plan.cost
          (tOut.1.2, tOut.1.1, tOut.2, cuts, pOut,
            (s.1, s.2.2.1, s.2.2.2.1, cfg), head.ctx.1.1)))))))) ≤ _
  split_ifs at hBranch ⊢ <;> omega

end Composed

end BlockFlow.Word.Program.RefineRegion.Compose
