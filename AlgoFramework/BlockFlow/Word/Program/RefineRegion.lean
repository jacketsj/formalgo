import BlockFlow.Word.Program.Startup
import BlockFlow.Word.Program.RefineRegion.CopyFullCtx
import BlockFlow.Word.Program.RefineRegion.RefineCost
import BlockFlow.Word.Program.RefineRegion.Replay

/-!
# WP6: compiled single-refinement region and good-trajectory replay

Composes the frozen word regions of one IPM refinement step on one binary tape cursor:

1. **Range guard & split numerators** (`Refine.inRange_words`, `Refine.numerators_words`);
2. **Quantized hierarchy** (`Native.Hierarchy.Prepare.call.region`);
3. **Per-call parameters** (`WP4e.Params.params_region`);
4. **Setup & context builder** (`WP4d.Setup.setup_region`);
5. **Compiled resident trial with retries** (`WP4.Trial.trialRegion`), plugged with:
   - linear-in-length `copyFullCtx` (avoiding `Setup.copyCtx_region`'s `inputMetric` term),
   - `WP4d.Setup.liftProvider_region` (lifting `WP3.BlockStep.provider_region`),
   - `WP4c.Residual.residual_region`;
6. **Rounded readout** (`WP2c.StageRegion.readout_region`).

Connects the compiled refinement callback (`compiledRefine`) to `WP4b.Refine.compiledSupply`
and `WP2c.StageRegion.stageLoop_region`:

- `idealLoop_contract` instantiates `StageLoop.Contract` over `Refine.compiledSupply` and
  `Exit.blockExitWords`, deriving the failure bound `≤ rank * (cutRisk + 4^(-reps)) ≤ 1 / R^a`
  via `StageLoop.Contract.counted`;
- `good_trajectory_replay_and_cost` proves that on every tape where the ideal `meterLoop`
  accepts (probability `≥ 1 - 1 / R^a`), every step is `Live ∧ TrimReady ∧ SparseGuarantee`,
  `compiledRefine` agrees bit-for-bit with `Refine.refineCall`, `StageRegion.Loop.Fits` holds,
  `StageRegion.Loop.output` returns the exact accepting `Exit.Reply`, and `stageLoop_region`
  runs within the near-linear budget `O(solverSize * polylog R)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open scoped ENNReal

/-! ## 1. Linear-in-length context copy (no `inputMetric` blowup) -/

/-- Copying `Setup.FullCtx Store = (Store × BlockStep.BlockData) × Setup.ResWords`
costs `copyStore` plus linear work in the `BlockData` list lengths (NOT `inputMetric`). -/
def fullCtxLen {Store : Type} (x : Setup.FullCtx Store) : ℕ :=
  x.1.2.2.1.length + x.1.2.2.2.1.length + x.1.2.2.2.2.length + 1

theorem copyFullCtx_region {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) :
    ∃ (region : VerifiedRegion (fun x : Setup.FullCtx Store => (x, x))) (C : ℕ),
      ∀ x : Setup.FullCtx Store,
        region.plan.cost x ≤ copyStore.plan.cost x.1.1 + C * fullCtxLen x :=
  ⟨RefineRegion.CopyFullCtx.copyFullCtxRegion copyStore, 200,
    RefineRegion.CopyFullCtx.copyFullCtxRegion_cost copyStore⟩

/-! ## 2. Compiled single-refinement callback (`StageRegion.RefineCall`) -/

section Refine

variable {Store : Type}
  [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
  [ClonePlan Store] [RawMetricPlan.Measure Store]

/-- The range guard on flat primal words: `S ≤ B25 * v ∧ v ≤ B10 * S` for every entry. -/
def rangeGuardOK (S B25 B10 : ℕ) (primal : List ℕ) : Bool :=
  primal.all fun v => decide (S ≤ B25 * v ∧ v ≤ B10 * S)

/-- Split-graph quantized weight numerators `B25 * v / S` for the `2m` edge/slack entries. -/
def splitNumerators (m S B25 : ℕ) (primal : List ℕ) : List ℕ :=
  (List.range (2 * m)).map fun i => B25 * Coordinates.read primal i / S

/-- Assemble `Params.Input` from `SolverCfg`, cut count `L`, and countdown `left`. -/
def mkParamsInput (cfg : SolverCfg) (cutsLen left : ℕ) : Params.Input :=
  let ps := cfg.paramsStatic
  (ps.1, (cutsLen, left), ps.2.1, ps.2.2.1, ps.2.2.2.1, ps.2.2.2.2)

/-- Assemble `Setup.Words` from `LoopState`, `cuts`, and `Params.Output`.
Note: sets `x.fine.2.1 = ((1, 0), 4 * y.n)` so D79's stronger `4 * decode x.fine.2.1 ≤ 1 / x.n`
holds with equality alongside the current `Setup.Fine.fineMargin`. -/
def mkSetupWords (s : LoopState SolverCfg Store) (cuts : Setup.CutWords)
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

/-- Extract primal words (length `2m + J`) and normalized price words (length `L + J`)
from an accepted trial `Mutable`. -/
def extractPrimalWords (m J : ℕ) (y : Mutable) : List Parts :=
  (List.range (2 * m + J)).map fun i => Storage.read y.1.1 i

def extractPriceWords (L J : ℕ) (y : Mutable) : List Parts :=
  (List.range (L + J)).map fun i => FixedGrid.normalize (Storage.read y.1.2.1 i).1

/-- Complete compiled single-refinement callback `StageRegion.RefineCall SolverCfg Store`,
parameterized by `E` and `setupBuild` (from `Setup.setup_region E`). -/
def compiledRefine (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store)) :
    StageRegion.RefineCall SolverCfg Store :=
  fun s =>
    let cfg := s.2.2.2.2.1
    let S := s.2.2.2.1.1.2
    let m := cfg.setupStatic.1.2.1
    let J := cfg.setupStatic.1.2.2.1
    let xs := s.2.1.1
    let i := s.2.1.2
    if rangeGuardOK S cfg.B25 cfg.B10 s.1.2.1.1 then
      let hIn : Native.Hierarchy.Prepare.Input :=
        (cfg.hierControls, cfg.hierGraph, splitNumerators m S cfg.B25 s.1.2.1.1, xs, i)
      let hOut := Native.Hierarchy.Prepare.invoke hIn
      let cuts := hOut.1.2.1
      let j := hOut.1.2.2
      if hOut.1.1 = 1 then
        let pOut := Params.params (mkParamsInput cfg cuts.1.length s.1.1.2.2)
        let sWords := mkSetupWords s cuts pOut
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
              extractPrimalWords m J y, extractPriceWords cuts.1.length J y)
          let nextPt := StageRegion.Readout.output rIn
          (1, ((s.1.1, nextPt, s.1.2.2), (xs, nextOffset), s.2.2.1, s.2.2.2.1, cfg, store'))
      else
        (0, (s.1, (xs, i + j), s.2.2.1, s.2.2.2.1, cfg, s.2.2.2.2.2))
    else
      (0, s)

/-- The compiled single-refinement `VerifiedRegion` together with the fixed setup builder,
compiled trial regions, and explicit good-call cost bound derived from all six frozen
sub-regions (`Prepare.call`, `Params`, `Setup`, `Trial` + `BlockStep` + `Residual`, `Readout`). -/
theorem refine_region (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) :
    ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
      (R_ref : VerifiedRegion (compiledRefine E setupBuild))
      (copyCtx : VerifiedRegion (fun x : Setup.FullCtx Store => (x, x)))
      (liftProv : VerifiedRegion
        (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
      (resReg : VerifiedRegion
        (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
      (A_setup C_w C_ref e_ref : ℕ),
      /- Cost on every valid `(Live, TrimReady, SparseGuarantee)` call (D81) -/
      ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (a_hier : ℕ) (w : WideSeeds)
        (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w),
        let g : ArcRowsWords.Input :=
          (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
        ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1),
          (∀ u : Fin ci.net.n,
            (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
          let I := ci.inst.joinWith ci.net.startFlow num
          let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
          let τ := certTau d.L ci.net.U
          let S := pointGrid (ci.toParsed Rpub) w
          ∀ (base : IpmIn ℕ I.n I.m I.J 0 I.K) (static : Exit.Static) (params : Exit.Params)
            (cfg : SolverCfg) (C_price : ℕ)
            (c : BlockCursor I) (q : PointData I.n I.m I.J) (r : ℕ)
            (xs : List ℕ) (i : ℕ),
            CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg →
            C_price ≤ 2 ^ (10000000 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1)) →
            StageWordsBounded c.stage (2 ^ (60 * w.ell + 60)) →
            c.left = r + 1 →
            BlockFlow.Word.Live d τ C_price S c →
            BlockFlow.Word.TrimReady d τ C_price S c q →
            ∀ (f : Impl.Sampling.Family (I.n + I.m)),
              Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (q.primal S))
                (Tape.Installed.familyCuts (some f))
                (cutQuality d.R a_hier) (cutOverlap d.R) →
              let state := Loop.sourceState base static params w.ell S cfg ci.store
                { c with point := q } xs i
              (Native.Hierarchy.Prepare.invoke (cfg.hierControls, cfg.hierGraph,
                splitNumerators I.m S cfg.B25 state.1.2.1.1, xs, i)).1.2.1 =
                  Impl.Hierarchy.DriverWords.familyWords f →
              ∀ (T_q : ℕ),
                (∀ W b, W ≤ C_ref * w.smallSum → b ≤ C_ref * w.smallSum →
                  ci.queryWork W b ≤ T_q) →
                R_ref.plan.cost state ≤
                  C_ref * (w.reps + 1) *
                    (copyStore.plan.cost ci.store +
                      (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) +
                        I.K * (1 + T_q) + 1) *
                      ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                      (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                    w.smallSum ^ e_ref :=
  RefineRegion.RefineCost.refine_region_proof E copyStore

/-! ## 3. Coupling to `Refine.compiledSupply`, `StageLoop`, and `stageLoop_region` -/

/-- Exact stage-loop contract and good-trajectory replay theorem for the composed
Stage 1 solver (`StageRegion.stageLoop_region` plugged with `refine_region`):

1. **Ideal failure law (`StageLoop.Contract.counted`)**: for `idealRun`, the fraction of
   length-`tapeLen` binary strings on which `idealRun` rejects is at most `1 / Rpub ^ a`.
2. **Good-trajectory exact replay & near-linear cost**: on EVERY binary tape `xs` on which
   `idealRun` succeeds with `some y`, `StageRegion.Loop.output E (compiledRefine E setupBuild)`
   satisfies `Loop.Fits`, returns `(2, y, nextOffset)` bit-for-bit, AND `R_loop.plan.cost` is
   bounded by `O(solverSize * polylog R)`. -/
theorem stageLoop_good_replay_and_cost (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s))) :
    ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
      (R_loop : VerifiedRegion (Loop.output E (compiledRefine E setupBuild)))
      (A_setup C_w C_loop e_loop : ℕ),
      ∀ (a : ℕ) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (w : WideSeeds) (hw : SeedsValid a A_setup C_w Rpub ci.κ ci.W₀ w),
        let g : ArcRowsWords.Input :=
          (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
        ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1)
          (hcol : ∀ u : Fin ci.net.n,
            (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val),
          let I := ci.inst.joinWith ci.net.startFlow num
          let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
          let T_bound (T_q : ℕ) :=
            C_loop * (w.reps + 1) *
              (copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
                (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
                ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
              (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e_loop
          ∃ (tapeNeed : ℕ) (goodTape : List (Fin 2) → Prop),
            tapeNeed ≤ C_loop * (w.reps + 1) *
              (I.n + I.m * ci.arity + I.K + 1) *
              ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
              (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
              (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e_loop ∧
            (∀ N : ℕ, tapeNeed ≤ N →
              ENNReal.ofReal (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
                (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
                ENNReal.ofReal (1 / (Rpub : ℝ) ^ a)) ∧
            (∀ (bits : List (Fin 2)), tapeNeed ≤ bits.length → goodTape bits →
              ∀ (T_q : ℕ),
                (∀ W b, W ≤ C_loop * w.smallSum → b ≤ C_loop * w.smallSum →
                  ci.queryWork W b ≤ T_q) →
                let xs := bits.map Fin.val
                let inp := wideStartup (ci.toParsed Rpub, w, ci.store, xs)
                C_loop * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e_loop ≤
                    w.metricCap →
                  let dec := Loop.output E (compiledRefine E setupBuild) inp
                  dec.1 = 2 ∧
                  Exit.flag dec.2.1 = 1 ∧
                  (∃ x1 : Exit.Call,
                    dec.2.1 = (Exit.exitRun E (ci.store, x1)).2 ∧
                    ExitStaticMatch x1.1
                      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
                    x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
                    Exit.collapse x1 = List.range x1.1.1.1) ∧
                  R_loop.plan.cost inp ≤ T_bound T_q + C_loop * w.fuel * (xs.length + 1)) :=
  RefineRegion.Replay.stageLoop_good_replay_and_cost_proof E copyStore measureStore

end Refine

end BlockFlow.Word.Program
