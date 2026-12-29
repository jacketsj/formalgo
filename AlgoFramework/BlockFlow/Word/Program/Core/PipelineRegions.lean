import BlockFlow.Word.Program.RefineRegion
import BlockFlow.Word.Program.Core.StageRegions
import BlockFlow.Word.Program.Core.ExitMagnitude
import BlockFlow.Word.Program.Core.SeedPoly
import BlockFlow.Word.Program.Core.WideBank
import MachineKit.Wide.Simulator
import Engine.ClonePlan
import Engine.FlagRetryAdapter.Wire

/-!
# WP6 Core helper: small-word & wide-VM compiled regions for the two-stage pipeline

Provides all compiled `VerifiedRegion`s and unconditional small-word cost bounds needed by
`Core/Pipeline.lean` to prove `coreWitnessPost` (D82) and `coreWitness`:

1. `simulate_length`: `MachineKit.Wide.simulate` unconditionally preserves bank length.
2. `copyListNatRegion`, `wireFst`, `wirePackStage1`, `wirePackStage2`: polymorphic & list
   routing combinators.
3. `wideStage1Region`, `wideStage2Region`: inner wide-word Stage 1 and Stage 2 regions
   wrapping `P.frontRegion` + `R1`/`R2`.
4. `StageCfg`, `scheduleRegion`, `stage1SimRegion`, `stage2SimRegion`, `runRawPostRegion`:
   small-word two-stage orchestrator with `m = 0` shortcut, inter-stage length/flag guard,
   final flag normalization, and `postRegion` composition.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CorePipelineRegions

open Engine Engine.Wide Engine.FixedGrid
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word BlockFlow.Word.Program BlockFlow.Word.Exit.Pass
open BlockFlow.Word.Program.CoreExitMag
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.CoreWideBank

private theorem tbl_cost (tbl : List ℕ) (x : ℕ) :
    (BlockFlow.MaxFlow.Public.Write.tableRegion tbl).plan.cost x = 2 * tbl.length + 3 :=
  BlockFlow.MaxFlow.Public.Write.table_cost tbl x

/-! ## 1. Unconditional bank-length preservation of `MachineKit.Wide.simulate` -/

private theorem vm_step_bank_length (a : VM.Arithmetic) (x : VM.State) :
    (VM.step a x).2.length = x.2.length :=
  Bank.write_length _

private theorem countdown_bank_length (a : VM.Arithmetic) (k : ℕ) (x : VM.State) :
    (Countdown.run VM.flag (VM.step a) k x).2.length = x.2.length := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run]
    split_ifs
    · rw [ih, vm_step_bank_length]
    · rfl

theorem simulate_length (x : VM.State) : (simulate x).length = x.2.length :=
  countdown_bank_length VM.binaryArithmetic (VM.fuel x) x

/-! ## 2. List cloning, rejection output, and polymorphic `Wire` combinators -/

private theorem copyListNat_bound (x : List ℕ) :
    (ClonePlan.plan (List ℕ)).cost x ≤ ClonePlan.work x := le_rfl

noncomputable def copyListNatRegion : VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  verified_bounded(ClonePlan.plan (List ℕ), ClonePlan.work (A := List ℕ), copyListNat_bound)

theorem copyListNat_cost (xs : List ℕ) :
    copyListNatRegion.plan.cost xs = 7 * xs.length + 4 :=
  ClonePlan.work_list xs

noncomputable def dup4ListNatRegion :
    VerifiedRegion (fun xs : List ℕ => ((xs, xs), (xs, xs))) :=
  (((copyListNatRegion.thenDo (copyListNatRegion.first (List ℕ))).thenDo
    (verified_moving_action (fun z : (List ℕ × List ℕ) × List ℕ => (z.2, z.1)))).thenDo
    (copyListNatRegion.first (List ℕ × List ℕ))).congr (fun _ => rfl)

theorem dup4ListNat_cost (xs : List ℕ) :
    dup4ListNatRegion.plan.cost xs = 21 * xs.length + 13 := by
  dsimp only [dup4ListNatRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    copyListNat_cost]
  change (7 * xs.length + 4) + (7 * xs.length + 4) + 1 + (7 * xs.length + 4) = _
  omega

/-- Constant rejection output `(0, 1, [], [])` from any `ℕ` input (`≤ 14` steps). -/
noncomputable def rejectFromNatRegion :
    VerifiedRegion (fun _ : ℕ => ((0 : ℕ), (1 : ℕ), ([] : List Parts), ([] : List Parts))) :=
  let r0 : VerifiedRegion (fun _ : ℕ => (0 : ℕ)) := verified_moving_action (fun _ : ℕ => (0 : ℕ))
  let r1 : VerifiedRegion (fun z : ℕ × List Parts => ((0 : ℕ), z.2)) :=
    verified_moving_action (fun z : ℕ × List Parts => ((0 : ℕ), z.2))
  let r2 : VerifiedRegion (fun z : (ℕ × List Parts) × List Parts =>
      ((0 : ℕ), (1 : ℕ), z.2, z.1.2)) :=
    verified_moving_action (fun z : (ℕ × List Parts) × List Parts =>
      ((0 : ℕ), (1 : ℕ), z.2, z.1.2))
  ((((r0.thenDo zeroRegion).thenDo r1).thenDo (zeroRegion.first (List Parts))).thenDo r2).congr
    (fun _ => rfl)

theorem rejectFromNat_cost (k : ℕ) : rejectFromNatRegion.plan.cost k ≤ 14 := by
  dsimp only [rejectFromNatRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + BlockFlow.Word.Exit.Pass.zeroWork 0 + 1 + BlockFlow.Word.Exit.Pass.zeroWork 0 + 1 ≤ 14
  unfold BlockFlow.Word.Exit.Pass.zeroWork
  omega

/-- Normalize `WordSpec.Output`: keep when `y.1 = 1`, else replace with `(0, 1, [], [])`. -/
def normOutput (y : Output) : Output :=
  if y.1 = 1 then y else (0, 1, [], [])

private noncomputable def normFlagProbe : CheckedProbe (fun y : Output => y.1 = 1) :=
  compile_checked_probe(fun y : Output => y.1 = 1)

noncomputable def normOutputRegion : VerifiedRegion normOutput :=
  let rKeep : VerifiedRegion (fun y : Output => y) := verified_moving_action (fun y : Output => y)
  let rRej : VerifiedRegion (fun _ : Output => ((0 : ℕ), (1 : ℕ), ([] : List Parts), ([] : List Parts))) :=
    ((verified_moving_action (fun _ : Output => (0 : ℕ))).thenDo rejectFromNatRegion).congr
      (fun _ => rfl)
  (VerifiedRegion.branch (fun y : Output => y.1 = 1) normFlagProbe rKeep rRej).congr (fun _ => rfl)

theorem normOutput_cost_le (y : Output) : normOutputRegion.plan.cost y ≤ 18 := by
  dsimp only [normOutputRegion]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  split_ifs
  · change 1 + 1 ≤ 18; omega
  · simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
    have h := rejectFromNat_cost 0
    change 1 + (1 + rejectFromNatRegion.plan.cost 0) ≤ 18
    omega

/-- Polymorphic first projection `A × B → A` (cost 1). -/
noncomputable def wireFst {A B : Type} [Layout A] [Layout B] [Code A ℕ] [Code B ℕ] :
    VerifiedRegion (Prod.fst : A × B → A) :=
  VerifiedRegion.action Prod.fst
    ((Engine.FlagRetry.Glue.Wire.fst
      (Engine.FlagRetry.Glue.Wire.id (A := A × B))).region (by
      simp only [Engine.FlagRetry.Glue.Wire.fst, Engine.FlagRetry.Glue.Wire.id]
      exact (List.nodup_range).sublist (List.take_sublist _ _))).code

theorem wireFst_cost {A B : Type} [Layout A] [Layout B] [Code A ℕ] [Code B ℕ] (x : A × B) :
    (wireFst (A := A) (B := B)).plan.cost x = 1 := rfl

private theorem count_wideSeeds : Layout.count (A := WideSeeds) = 0 := rfl

private theorem nodup_take_drop_append {n k : ℕ} (hk : k ≤ n) :
    ((List.range n).take k ++ (List.range n).drop k).Nodup := by
  rw [List.take_append_drop]; exact List.nodup_range

/-- Polymorphic repacking `(ParsedCore × Store) × (WideSeeds × List ℕ) → Stage1Input Store`
(cost 1). Since `WideSeeds` has `0` arrays, the array order is `List.range` unchanged! -/
noncomputable def wirePackStage1 {Store : Type} [Layout Store] [Code Store ℕ] :
    VerifiedRegion (fun z : (ParsedCore × Store) × (WideSeeds × List ℕ) =>
      ((z.1.1, z.2.1, z.1.2, z.2.2) : Stage1Input Store)) :=
  let wId := Engine.FlagRetry.Glue.Wire.id (A := (ParsedCore × Store) × (WideSeeds × List ℕ))
  let wP := wId.fst.fst
  let wS := wId.fst.snd
  let wW := wId.snd.fst
  let wX := wId.snd.snd
  let wOut := wP.pair (wW.pair (wS.pair wX))
  VerifiedRegion.action (fun z : (ParsedCore × Store) × (WideSeeds × List ℕ) =>
      ((z.1.1, z.2.1, z.1.2, z.2.2) : Stage1Input Store))
    (wOut.region (by
      dsimp only [wOut, wP, wS, wW, wX, wId,
        Engine.FlagRetry.Glue.Wire.pair, Engine.FlagRetry.Glue.Wire.fst,
        Engine.FlagRetry.Glue.Wire.snd, Engine.FlagRetry.Glue.Wire.id]
      rw [count_wideSeeds, List.take_zero, List.drop_zero, List.nil_append]
      rw [← List.append_assoc, List.take_append_drop, List.take_append_drop]
      exact List.nodup_range)).code

theorem wirePackStage1_cost {Store : Type} [Layout Store] [Code Store ℕ]
    (z : (ParsedCore × Store) × (WideSeeds × List ℕ)) :
    (wirePackStage1 (Store := Store)).plan.cost z = 1 := rfl

/-- Polymorphic repacking `(ParsedCore × Store) × (WideSeeds × List Parts × List Parts) → Stage2Input Store`
(cost 1). -/
noncomputable def wirePackStage2 {Store : Type} [Layout Store] [Code Store ℕ] :
    VerifiedRegion (fun z : (ParsedCore × Store) × (WideSeeds × List Parts × List Parts) =>
      ((z.1.1, z.2.1, z.1.2, z.2.2.1, z.2.2.2) : Stage2Input Store)) :=
  let wId := Engine.FlagRetry.Glue.Wire.id
    (A := (ParsedCore × Store) × (WideSeeds × List Parts × List Parts))
  let wP := wId.fst.fst
  let wS := wId.fst.snd
  let wW := wId.snd.fst
  let wFL := wId.snd.snd.fst
  let wPR := wId.snd.snd.snd
  let wOut := wP.pair (wW.pair (wS.pair (wFL.pair wPR)))
  VerifiedRegion.action (fun z : (ParsedCore × Store) × (WideSeeds × List Parts × List Parts) =>
      ((z.1.1, z.2.1, z.1.2, z.2.2.1, z.2.2.2) : Stage2Input Store))
    (wOut.region (by
      dsimp only [wOut, wP, wS, wW, wFL, wPR, wId,
        Engine.FlagRetry.Glue.Wire.pair, Engine.FlagRetry.Glue.Wire.fst,
        Engine.FlagRetry.Glue.Wire.snd, Engine.FlagRetry.Glue.Wire.id]
      rw [count_wideSeeds, List.take_zero, List.drop_zero, List.nil_append]
      rw [List.take_append_drop, ← List.append_assoc, List.take_append_drop,
        List.take_append_drop]
      exact List.nodup_range)).code

theorem wirePackStage2_cost {Store : Type} [Layout Store] [Code Store ℕ]
    (z : (ParsedCore × Store) × (WideSeeds × List Parts × List Parts)) :
    (wirePackStage2 (Store := Store)).plan.cost z = 1 := rfl

/-! ## 3. Full wide Stage 1 and Stage 2 `VerifiedRegion`s -/

section WideInner

variable {Store : Type}
  [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]

def wideStage1Fn (front : List ℕ × ℕ → ParsedCore × Store)
    (f1 : Stage1Input Store → Stage1Output) (z : WideStage1Raw) : Stage1Output :=
  let ps := front (z.2.1, z.2.2.length)
  f1 (ps.1, z.1, ps.2, z.2.2)

noncomputable def wideStage1Region {front : List ℕ × ℕ → ParsedCore × Store}
    (frontRegion : VerifiedRegion front)
    {f1 : Stage1Input Store → Stage1Output} (R1 : VerifiedRegion f1) :
    VerifiedRegion (wideStage1Fn front f1) :=
  let rPrep : VerifiedRegion (fun z : WideStage1Raw =>
      ((z.2.1, z.2.2.length), (z.1, z.2.2))) :=
    verified_moving_action (fun z : WideStage1Raw => ((z.2.1, z.2.2.length), (z.1, z.2.2)))
  (((rPrep.thenDo (frontRegion.first (WideSeeds × List ℕ))).thenDo
    (wirePackStage1 (Store := Store))).thenDo R1).congr (fun _ => rfl)

theorem wideStage1Region_cost {front : List ℕ × ℕ → ParsedCore × Store}
    (frontRegion : VerifiedRegion front)
    {f1 : Stage1Input Store → Stage1Output} (R1 : VerifiedRegion f1) (z : WideStage1Raw) :
    (wideStage1Region frontRegion R1).plan.cost z =
      1 + frontRegion.plan.cost (z.2.1, z.2.2.length) + 1 +
        R1.plan.cost ((front (z.2.1, z.2.2.length)).1, z.1,
          (front (z.2.1, z.2.2.length)).2, z.2.2) := by
  dsimp only [wideStage1Region]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, wirePackStage1_cost]
  rfl

def wideStage2Fn (front : List ℕ × ℕ → ParsedCore × Store)
    (f2 : Stage2Input Store → Stage2Output) (z : WideStage2Raw) : Stage2Output :=
  let ps := front (z.2.1, z.2.2.1)
  f2 (ps.1, z.1, ps.2, z.2.2.2.1, z.2.2.2.2)

noncomputable def wideStage2Region {front : List ℕ × ℕ → ParsedCore × Store}
    (frontRegion : VerifiedRegion front)
    {f2 : Stage2Input Store → Stage2Output} (R2 : VerifiedRegion f2) :
    VerifiedRegion (wideStage2Fn front f2) :=
  let rPrep : VerifiedRegion (fun z : WideStage2Raw =>
      ((z.2.1, z.2.2.1), (z.1, z.2.2.2.1, z.2.2.2.2))) :=
    verified_moving_action (fun z : WideStage2Raw =>
      ((z.2.1, z.2.2.1), (z.1, z.2.2.2.1, z.2.2.2.2)))
  (((rPrep.thenDo (frontRegion.first (WideSeeds × List Parts × List Parts))).thenDo
    (wirePackStage2 (Store := Store))).thenDo R2).congr (fun _ => rfl)

theorem wideStage2Region_cost {front : List ℕ × ℕ → ParsedCore × Store}
    (frontRegion : VerifiedRegion front)
    {f2 : Stage2Input Store → Stage2Output} (R2 : VerifiedRegion f2) (z : WideStage2Raw) :
    (wideStage2Region frontRegion R2).plan.cost z =
      1 + frontRegion.plan.cost (z.2.1, z.2.2.1) + 1 +
        R2.plan.cost ((front (z.2.1, z.2.2.1)).1, z.1,
          (front (z.2.1, z.2.2.1)).2, z.2.2.2.1, z.2.2.2.2) := by
  dsimp only [wideStage2Region]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, wirePackStage2_cost]
  rfl

end WideInner

/-! ## 4. Fixed schedule configuration and `O(1)` schedule region -/

structure StageCfg where
  a : ℕ
  A_setup : ℕ
  C_w : ℕ
  C_κ : ℕ
  C_W₀ : ℕ
  D_cap : ℕ
  d_cap : ℕ
  e_cap : ℕ
  C_L1 : ℕ
  d_L1 : ℕ
  C_T1 : ℕ
  d_T1 : ℕ
  C_L2 : ℕ
  d_L2 : ℕ
  C_T2 : ℕ
  d_T2 : ℕ
  p1 : Prog
  p2 : Prog

namespace StageCfg
variable (cfg : StageCfg)

def L1 (ell : ℕ) : ℕ := cfg.C_L1 * (ell + 1) ^ cfg.d_L1
def T1 (rawLen xsLen ell : ℕ) : ℕ := cfg.C_T1 * (rawLen + xsLen + 1) * (ell + 1) ^ cfg.d_T1
def L2 (ell : ℕ) : ℕ := cfg.C_L2 * (ell + 1) ^ cfg.d_L2
def T2 (rawLen xsLen ell : ℕ) : ℕ := cfg.C_T2 * (rawLen + xsLen + 1) * (ell + 1) ^ cfg.d_T2

def schedule (z : ℕ × ℕ × ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × ℕ :=
  let rawLen := z.1; let xsLen := z.2.1; let Rpub := z.2.2.1; let ell := z.2.2.2
  ((cfg.L1 ell, cfg.T1 rawLen xsLen ell),
   (cfg.L2 ell, cfg.T2 rawLen xsLen ell),
   outCap Rpub)

def pkt (ell : ℕ) : SeedPacket :=
  seedPacket cfg.a cfg.A_setup cfg.C_w cfg.C_κ cfg.C_W₀ cfg.D_cap cfg.d_cap cfg.e_cap ell

end StageCfg

noncomputable def scheduleRegion (cfg : StageCfg) : VerifiedRegion cfg.schedule :=
  let tbl : List ℕ := [cfg.C_L1, cfg.C_T1, cfg.C_L2, cfg.C_T2]
  -- Compute `(ell+1)^d_L1, (ell+1)^d_T1, (ell+1)^d_L2, (ell+1)^d_T2, (2*Rpub+2)^700`
  let s1 := (verified_moving_action (fun z : ℕ × ℕ × ℕ × ℕ => (z.2.2.2 + 1, z))).thenDo
    ((powNatRegion cfg.d_L1).first (ℕ × ℕ × ℕ × ℕ))
  let s2 := (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ) => (z.2.2.2.2 + 1, z))).thenDo
    ((powNatRegion cfg.d_T1).first (ℕ × (ℕ × ℕ × ℕ × ℕ)))
  let s3 := (verified_moving_action (fun z : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      (z.2.2.2.2.2 + 1, (z.1, z.2.1), z.2.2))).thenDo
    ((powNatRegion cfg.d_L2).first ((ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  let s4 := (verified_moving_action (fun z : ℕ × (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (z.2.2.2.2.2 + 1, (z.1, z.2.1.1, z.2.1.2), z.2.2))).thenDo
    ((powNatRegion cfg.d_T2).first ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)))
  let s5 := (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (2 * z.2.2.2.2.1 + 2, (z.1, z.2.1), (z.2.2.1, z.2.2.2.1)))).thenDo
    ((powNatRegion 700).first ((ℕ × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
  let s6 := (verified_moving_action (fun z : ℕ × (ℕ × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) =>
      ((0 : ℕ), z))).thenDo
    ((BlockFlow.MaxFlow.Public.Write.tableRegion tbl).first (ℕ × (ℕ × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
  let s7 := verified_moving_action (fun z : List ℕ × (ℕ × (ℕ × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) =>
    let cs := z.1
    let cOut := z.2.1
    let pT2 := z.2.2.1.1
    let pL2 := z.2.2.1.2.1
    let pT1 := z.2.2.1.2.2.1
    let pL1 := z.2.2.1.2.2.2
    let rawLen := z.2.2.2.1
    let xsLen := z.2.2.2.2
    let cL1 := Coordinates.read cs 0
    let cT1 := Coordinates.read cs 1
    let cL2 := Coordinates.read cs 2
    let cT2 := Coordinates.read cs 3
    ((cL1 * pL1, cT1 * (rawLen + xsLen + 1) * pT1),
     (cL2 * pL2, cT2 * (rawLen + xsLen + 1) * pT2),
     cOut))
  ((((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).thenDo s6).thenDo s7).congr (fun _ => by
    simp only [StageCfg.schedule, StageCfg.L1, StageCfg.T1, StageCfg.L2, StageCfg.T2, outCap,
      tbl, Coordinates.read, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])

theorem scheduleRegion_cost_le (cfg : StageCfg) (z : ℕ × ℕ × ℕ × ℕ) :
    (scheduleRegion cfg).plan.cost z ≤
      2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 1500 := by
  dsimp only [scheduleRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    tbl_cost]
  have h1 := powNatRegion_cost_le cfg.d_L1 (z.2.2.2 + 1)
  have h2 := powNatRegion_cost_le cfg.d_T1 (z.2.2.2 + 1)
  have h3 := powNatRegion_cost_le cfg.d_L2 (z.2.2.2 + 1)
  have h4 := powNatRegion_cost_le cfg.d_T2 (z.2.2.2 + 1)
  have h5 := powNatRegion_cost_le 700 (2 * z.2.2.1 + 2)
  change 1 + (powNatRegion cfg.d_L1).plan.cost (z.2.2.2 + 1) +
    (1 + (powNatRegion cfg.d_T1).plan.cost (z.2.2.2 + 1)) +
    (1 + (powNatRegion cfg.d_L2).plan.cost (z.2.2.2 + 1)) +
    (1 + (powNatRegion cfg.d_T2).plan.cost (z.2.2.2 + 1)) +
    (1 + (powNatRegion 700).plan.cost (2 * z.2.2.1 + 2)) +
    (1 + (2 * 4 + 3)) + 1 ≤ _
  omega

/-! ## 5. Stage 1 and Stage 2 wide-VM simulator regions -/

abbrev Stage1SimIn := (ℕ × ℕ × ℕ) × SeedPacket × List ℕ × List ℕ

noncomputable def stage1SimFn (cfg : StageCfg) (x : Stage1SimIn) : Stage1Output :=
  let L1 := x.1.1; let T1 := x.1.2.1; let cOut := x.1.2.2
  let pkt := x.2.1; let raw := x.2.2.1; let xs := x.2.2.2
  let payload := stage1Payload (pkt.1, raw, xs)
  let bank := writeSeedBank ((L1, T1), pkt.2, payload)
  let st := VM.frame T1 0 0 L1 T1 (VM.table (MachineKit.Portable.flat cfg.p1)) bank
  readStage1 (L1, payload.length, cOut, simulate st)

theorem stage1Sim_eq (cfg : StageCfg) (x : Stage1SimIn) :
    let L1 := x.1.1; let T1 := x.1.2.1; let cOut := x.1.2.2
    let pkt := x.2.1; let raw := x.2.2.1; let xs := x.2.2.2
    stage1SimFn cfg x =
      readStage1 (L1, (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xs)).length, cOut,
        simulate (VM.frame T1 0 0 L1 T1 (VM.table (MachineKit.Portable.flat cfg.p1))
          (seed L1 T1 (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xs))))) := by
  dsimp only [stage1SimFn]
  have hbank : writeSeedBank ((x.1.1, x.1.2.1), x.2.1.2, stage1Payload (x.2.1.1, x.2.2.1, x.2.2.2)) =
      seed x.1.1 x.1.2.1 (Code.encode (Value := ℕ) (materializeSeeds x.2.1, x.2.2.1, x.2.2.2)) := by
    rw [writeSeedBank_exact]
    exact congrArg (seed x.1.1 x.1.2.1) (installPowExps_stage1 x.2.1 x.2.2.1 x.2.2.2)
  have hlen : (stage1Payload (x.2.1.1, x.2.2.1, x.2.2.2)).length =
      (Code.encode (Value := ℕ) (materializeSeeds x.2.1, x.2.2.1, x.2.2.2)).length := by
    rw [← installPowExps_stage1 x.2.1 x.2.2.1 x.2.2.2, installPowExps_length]
  rw [hbank, hlen]

noncomputable def stage1SimRegion (cfg : StageCfg) : VerifiedRegion (stage1SimFn cfg) :=
  let progTbl := VM.table (MachineKit.Portable.flat cfg.p1)
  let s1 := (verified_moving_action (fun x : Stage1SimIn =>
      (((x.2.1.1, x.2.2.1, x.2.2.2) : WideStage1Raw), (x.1, x.2.1.2)))).thenDo
    (stage1PayloadRegion.first ((ℕ × ℕ × ℕ) × PowExps))
  let s2 := (verified_moving_action (fun z : List ℕ × ((ℕ × ℕ × ℕ) × PowExps) =>
      ((((z.2.1.1, z.2.1.2.1), z.2.2, z.1) : SeedBankInput),
        (z.2.1.1, z.2.1.2.1, z.1.length, z.2.1.2.2)))).thenDo
    (writeSeedBankRegion.first (ℕ × ℕ × ℕ × ℕ))
  let s3 := (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      ((0 : ℕ), z))).thenDo
    ((BlockFlow.MaxFlow.Public.Write.tableRegion progTbl).first (List ℕ × (ℕ × ℕ × ℕ × ℕ)))
  let s4 := (verified_moving_action (fun z : List ℕ × (List ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
      let tbl := z.1; let bank := z.2.1
      let L1 := z.2.2.1; let T1 := z.2.2.2.1; let pLen := z.2.2.2.2.1; let cOut := z.2.2.2.2.2
      (VM.frame T1 0 0 L1 T1 tbl bank, (L1, pLen, cOut)))).thenDo
    (MachineKit.Wide.machine.first (ℕ × ℕ × ℕ))
  let s5 := (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      ((z.2.1, z.2.2.1, z.2.2.2, z.1) : BlockFlow.MaxFlow.Public.Read.Input))).thenDo
    readStage1Region
  ((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).congr (fun _ => rfl)

theorem stage1Sim_cost_le (cfg : StageCfg)
    (hVM : ∀ st : VM.State, (VM.region VM.binaryArithmetic).plan.cost st ≤
      VM.fuel st * (300 * (VM.width st.1 + 1) ^ 2 + 10 * VM.width st.1 + 30) + 1)
    (x : Stage1SimIn) :
    let L1 := x.1.1; let T1 := x.1.2.1
    let tblLen := (VM.table (MachineKit.Portable.flat cfg.p1)).length
    (stage1SimRegion cfg).plan.cost x ≤
      10000 * (L1 + 1) ^ 2 * (T1 + 1) + 3 * (x.2.2.1.length + x.2.2.2.length) +
        2 * tblLen + 100 := by
  dsimp only [stage1SimRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    tbl_cost]
  set L1 := x.1.1
  set T1 := x.1.2.1
  set cOut := x.1.2.2
  set pkt := x.2.1
  set raw := x.2.2.1
  set xs := x.2.2.2
  set payload := stage1Payload (pkt.1, raw, xs)
  set bank := writeSeedBank ((L1, T1), pkt.2, payload)
  set tbl := VM.table (MachineKit.Portable.flat cfg.p1)
  set st := VM.frame T1 0 0 L1 T1 tbl bank
  have hp := stage1Payload_cost_le (pkt.1, raw, xs)
  dsimp only at hp
  have hw := writeSeedBank_cost_le ((L1, T1), pkt.2, payload)
  have hvm : MachineKit.Wide.machine.plan.cost st ≤
      T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) + 2 := by
    have h1 := hVM st
    change (VM.region VM.binaryArithmetic).plan.cost st + 1 ≤ _
    change (VM.region VM.binaryArithmetic).plan.cost st ≤
      T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) + 1 at h1
    omega
  have hblen : (simulate st).length = (16 + T1 + T1) * L1 := by
    rw [simulate_length]
    change bank.length = _
    dsimp only [bank]
    rw [writeSeedBank_exact, seed_length]
    rfl
  have hr : readStage1Region.plan.cost (L1, payload.length, cOut, simulate st) ≤
      200 * (L1 + 1) * ((16 + T1 + T1) * L1 + 1) := by
    have h1 := readStage1_cost_le (L1, payload.length, cOut, simulate st)
    simpa only [hblen] using h1
  have hvm_le : T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) + 2 ≤
      400 * (L1 + 1) ^ 2 * (T1 + 1) + 2 := by
    have h1 : 300 * (L1 + 1) ^ 2 + 10 * L1 + 30 ≤ 400 * (L1 + 1) ^ 2 := by nlinarith only
    have h2 : T1 * (300 * (L1 + 1) ^ 2 + 10 * L1 + 30) ≤ (T1 + 1) * (400 * (L1 + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.le_succ T1) h1
    have h3 : (T1 + 1) * (400 * (L1 + 1) ^ 2) = 400 * (L1 + 1) ^ 2 * (T1 + 1) := by ring
    omega
  have hr_le : 200 * (L1 + 1) * ((16 + T1 + T1) * L1 + 1) ≤
      4000 * (L1 + 1) ^ 2 * (T1 + 1) := by
    have h1 : (16 + T1 + T1) * L1 + 1 ≤ 18 * (T1 + 1) * (L1 + 1) := by nlinarith only
    have h2 : 200 * (L1 + 1) * ((16 + T1 + T1) * L1 + 1) ≤
        200 * (L1 + 1) * (18 * (T1 + 1) * (L1 + 1)) := Nat.mul_le_mul_left _ h1
    have h3 : 200 * (L1 + 1) * (18 * (T1 + 1) * (L1 + 1)) = 3600 * (L1 + 1) ^ 2 * (T1 + 1) := by
      ring
    have h4 : 3600 * (L1 + 1) ^ 2 * (T1 + 1) ≤ 4000 * (L1 + 1) ^ 2 * (T1 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have hw' : writeSeedBankRegion.plan.cost ((L1, T1), pkt.2, payload) ≤
      300 * (L1 + 1) ^ 2 * (T1 + 1) + 5 := hw
  have hsum : 300 * (L1 + 1) ^ 2 * (T1 + 1) + 400 * (L1 + 1) ^ 2 * (T1 + 1) +
      4000 * (L1 + 1) ^ 2 * (T1 + 1) ≤ 10000 * (L1 + 1) ^ 2 * (T1 + 1) := by
    have h : 300 * (L1 + 1) ^ 2 * (T1 + 1) + 400 * (L1 + 1) ^ 2 * (T1 + 1) +
        4000 * (L1 + 1) ^ 2 * (T1 + 1) = 4700 * (L1 + 1) ^ 2 * (T1 + 1) := by ring
    rw [h]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  change 1 + stage1PayloadRegion.plan.cost (pkt.1, raw, xs) +
    (1 + writeSeedBankRegion.plan.cost ((L1, T1), pkt.2, payload)) +
    (1 + (2 * tbl.length + 3)) +
    (1 + MachineKit.Wide.machine.plan.cost st) +
    (1 + readStage1Region.plan.cost (L1, payload.length, cOut, simulate st)) ≤ _
  omega

abbrev Stage2SimIn := (ℕ × ℕ × ℕ) × SeedPacket × List ℕ × ℕ × List Parts × List Parts

noncomputable def stage2SimFn (cfg : StageCfg) (x : Stage2SimIn) : Output :=
  let L2 := x.1.1; let T2 := x.1.2.1; let cOut := x.1.2.2
  let pkt := x.2.1; let raw := x.2.2.1; let xsLen := x.2.2.2.1
  let fl := x.2.2.2.2.1; let pr := x.2.2.2.2.2
  let payload := stage2Payload (pkt.1, raw, xsLen, fl, pr)
  let bank := writeSeedBank ((L2, T2), pkt.2, payload)
  let st := VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2)) bank
  normOutput (readStage2 (L2, payload.length, cOut, simulate st))

theorem stage2Sim_eq (cfg : StageCfg) (x : Stage2SimIn) :
    let L2 := x.1.1; let T2 := x.1.2.1; let cOut := x.1.2.2
    let pkt := x.2.1; let raw := x.2.2.1; let xsLen := x.2.2.2.1
    let fl := x.2.2.2.2.1; let pr := x.2.2.2.2.2
    stage2SimFn cfg x =
      normOutput (readStage2 (L2,
        (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xsLen, fl, pr)).length, cOut,
        simulate (VM.frame T2 0 0 L2 T2 (VM.table (MachineKit.Portable.flat cfg.p2))
          (seed L2 T2 (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xsLen, fl, pr)))))) := by
  dsimp only [stage2SimFn]
  set pkt := x.2.1; set raw := x.2.2.1; set xsLen := x.2.2.2.1
  set fl := x.2.2.2.2.1; set pr := x.2.2.2.2.2
  have hbank : writeSeedBank ((x.1.1, x.1.2.1), pkt.2, stage2Payload (pkt.1, raw, xsLen, fl, pr)) =
      seed x.1.1 x.1.2.1 (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xsLen, fl, pr)) := by
    rw [writeSeedBank_exact]
    exact congrArg (seed x.1.1 x.1.2.1) (installPowExps_stage2 pkt raw xsLen fl pr)
  have hlen : (stage2Payload (pkt.1, raw, xsLen, fl, pr)).length =
      (Code.encode (Value := ℕ) (materializeSeeds pkt, raw, xsLen, fl, pr)).length := by
    rw [← installPowExps_stage2 pkt raw xsLen fl pr, installPowExps_length]
  rw [hbank, hlen]

noncomputable def stage2SimRegion (cfg : StageCfg) : VerifiedRegion (stage2SimFn cfg) :=
  let progTbl := VM.table (MachineKit.Portable.flat cfg.p2)
  let s1 := (verified_moving_action (fun x : Stage2SimIn =>
      (((x.2.1.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2) : WideStage2Raw),
        (x.1, x.2.1.2)))).thenDo
    (stage2PayloadRegion.first ((ℕ × ℕ × ℕ) × PowExps))
  let s2 := (verified_moving_action (fun z : List ℕ × ((ℕ × ℕ × ℕ) × PowExps) =>
      ((((z.2.1.1, z.2.1.2.1), z.2.2, z.1) : SeedBankInput),
        (z.2.1.1, z.2.1.2.1, z.1.length, z.2.1.2.2)))).thenDo
    (writeSeedBankRegion.first (ℕ × ℕ × ℕ × ℕ))
  let s3 := (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ × ℕ) =>
      ((0 : ℕ), z))).thenDo
    ((BlockFlow.MaxFlow.Public.Write.tableRegion progTbl).first (List ℕ × (ℕ × ℕ × ℕ × ℕ)))
  let s4 := (verified_moving_action (fun z : List ℕ × (List ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
      let tbl := z.1; let bank := z.2.1
      let L2 := z.2.2.1; let T2 := z.2.2.2.1; let pLen := z.2.2.2.2.1; let cOut := z.2.2.2.2.2
      (VM.frame T2 0 0 L2 T2 tbl bank, (L2, pLen, cOut)))).thenDo
    (MachineKit.Wide.machine.first (ℕ × ℕ × ℕ))
  let s5 := (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      ((z.2.1, z.2.2.1, z.2.2.2, z.1) : BlockFlow.MaxFlow.Public.Read.Input))).thenDo
    (readStage2Region.thenDo normOutputRegion)
  ((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).congr (fun _ => rfl)

theorem stage2Sim_cost_le (cfg : StageCfg)
    (hVM : ∀ st : VM.State, (VM.region VM.binaryArithmetic).plan.cost st ≤
      VM.fuel st * (300 * (VM.width st.1 + 1) ^ 2 + 10 * VM.width st.1 + 30) + 1)
    (x : Stage2SimIn) :
    let L2 := x.1.1; let T2 := x.1.2.1
    let tblLen := (VM.table (MachineKit.Portable.flat cfg.p2)).length
    (stage2SimRegion cfg).plan.cost x ≤
      10000 * (L2 + 1) ^ 2 * (T2 + 1) +
        3 * (x.2.2.1.length + 2 * x.2.2.2.2.1.length + 2 * x.2.2.2.2.2.length) +
        2 * tblLen + 130 := by
  dsimp only [stage2SimRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    tbl_cost]
  set L2 := x.1.1; set T2 := x.1.2.1; set cOut := x.1.2.2
  set pkt := x.2.1; set raw := x.2.2.1; set xsLen := x.2.2.2.1
  set fl := x.2.2.2.2.1; set pr := x.2.2.2.2.2
  set payload := stage2Payload (pkt.1, raw, xsLen, fl, pr)
  set bank := writeSeedBank ((L2, T2), pkt.2, payload)
  set tbl := VM.table (MachineKit.Portable.flat cfg.p2)
  set st := VM.frame T2 0 0 L2 T2 tbl bank
  have hp := stage2Payload_cost_le (pkt.1, raw, xsLen, fl, pr)
  dsimp only at hp
  have hw := writeSeedBank_cost_le ((L2, T2), pkt.2, payload)
  have hvm : MachineKit.Wide.machine.plan.cost st ≤
      T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) + 2 := by
    have h1 := hVM st
    change (VM.region VM.binaryArithmetic).plan.cost st + 1 ≤ _
    change (VM.region VM.binaryArithmetic).plan.cost st ≤
      T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) + 1 at h1
    omega
  have hblen : (simulate st).length = (16 + T2 + T2) * L2 := by
    rw [simulate_length]
    change bank.length = _
    dsimp only [bank]
    rw [writeSeedBank_exact, seed_length]
    rfl
  have hr : readStage2Region.plan.cost (L2, payload.length, cOut, simulate st) ≤
      200 * (L2 + 1) * ((16 + T2 + T2) * L2 + 1) := by
    have h1 := readStage2_cost_le (L2, payload.length, cOut, simulate st)
    simpa only [hblen] using h1
  have hn := normOutput_cost_le (readStage2 (L2, payload.length, cOut, simulate st))
  have hvm_le : T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) + 2 ≤
      400 * (L2 + 1) ^ 2 * (T2 + 1) + 2 := by
    have h1 : 300 * (L2 + 1) ^ 2 + 10 * L2 + 30 ≤ 400 * (L2 + 1) ^ 2 := by nlinarith only
    have h2 : T2 * (300 * (L2 + 1) ^ 2 + 10 * L2 + 30) ≤ (T2 + 1) * (400 * (L2 + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.le_succ T2) h1
    have h3 : (T2 + 1) * (400 * (L2 + 1) ^ 2) = 400 * (L2 + 1) ^ 2 * (T2 + 1) := by ring
    omega
  have hr_le : 200 * (L2 + 1) * ((16 + T2 + T2) * L2 + 1) ≤
      4000 * (L2 + 1) ^ 2 * (T2 + 1) := by
    have h1 : (16 + T2 + T2) * L2 + 1 ≤ 18 * (T2 + 1) * (L2 + 1) := by nlinarith only
    have h2 : 200 * (L2 + 1) * ((16 + T2 + T2) * L2 + 1) ≤
        200 * (L2 + 1) * (18 * (T2 + 1) * (L2 + 1)) := Nat.mul_le_mul_left _ h1
    have h3 : 200 * (L2 + 1) * (18 * (T2 + 1) * (L2 + 1)) = 3600 * (L2 + 1) ^ 2 * (T2 + 1) := by
      ring
    have h4 : 3600 * (L2 + 1) ^ 2 * (T2 + 1) ≤ 4000 * (L2 + 1) ^ 2 * (T2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have hw' : writeSeedBankRegion.plan.cost ((L2, T2), pkt.2, payload) ≤
      300 * (L2 + 1) ^ 2 * (T2 + 1) + 5 := hw
  have hsum : 300 * (L2 + 1) ^ 2 * (T2 + 1) + 400 * (L2 + 1) ^ 2 * (T2 + 1) +
      4000 * (L2 + 1) ^ 2 * (T2 + 1) ≤ 10000 * (L2 + 1) ^ 2 * (T2 + 1) := by
    have h : 300 * (L2 + 1) ^ 2 * (T2 + 1) + 400 * (L2 + 1) ^ 2 * (T2 + 1) +
        4000 * (L2 + 1) ^ 2 * (T2 + 1) = 4700 * (L2 + 1) ^ 2 * (T2 + 1) := by ring
    rw [h]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  change 1 + stage2PayloadRegion.plan.cost (pkt.1, raw, xsLen, fl, pr) +
    (1 + writeSeedBankRegion.plan.cost ((L2, T2), pkt.2, payload)) +
    (1 + (2 * tbl.length + 3)) +
    (1 + MachineKit.Wide.machine.plan.cost st) +
    (1 + (readStage2Region.plan.cost (L2, payload.length, cOut, simulate st) +
      normOutputRegion.plan.cost (readStage2 (L2, payload.length, cOut, simulate st)))) ≤ _
  omega

/-! ## 6. Complete small-word two-stage orchestrator + `postRegion` -/

abbrev InnerIn := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

noncomputable def runPosFn (cfg : StageCfg) (z : InnerIn) : Output :=
  let n := z.1.1; let m := z.1.2.1; let Rpub := z.1.2.2
  let raw1 := z.2.1; let raw2 := z.2.2.1; let xs := z.2.2.2
  let ell := Nat.clog 2 Rpub
  let pkt := cfg.pkt ell
  let sched := cfg.schedule (raw1.length, xs.length, Rpub, ell)
  let L1 := sched.1.1; let T1 := sched.1.2
  let L2 := sched.2.1.1; let T2 := sched.2.1.2
  let cOut := sched.2.2
  let out1 := stage1SimFn cfg ((L1, T1, cOut), pkt, raw1, xs)
  if out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n then
    stage2SimFn cfg ((L2, T2, cOut), pkt, raw2, xs.length, out1.2.2.1, out1.2.2.2.1)
  else (0, 1, [], [])

private noncomputable def stage2GuardProbe :
    CheckedProbe (fun z : ℕ × Stage2SimIn => z.1 = 1) :=
  compile_checked_probe(fun z : ℕ × Stage2SimIn => z.1 = 1)

-- Reason: compiling 6 composed VerifiedRegion stages with tuple layouts requires >200k heartbeats.
set_option maxHeartbeats 1000000 in
theorem runPos_region (cfg : StageCfg)
    (hVM : ∀ st : VM.State, (VM.region VM.binaryArithmetic).plan.cost st ≤
      VM.fuel st * (300 * (VM.width st.1 + 1) ^ 2 + 10 * VM.width st.1 + 30) + 1) :
    ∃ (R : VerifiedRegion (runPosFn cfg)) (C : ℕ),
      ∀ z : InnerIn,
        let n := z.1.1; let m := z.1.2.1; let Rpub := z.1.2.2
        let raw1 := z.2.1; let raw2 := z.2.2.1; let xs := z.2.2.2
        let ell := Nat.clog 2 Rpub
        let L1 := cfg.L1 ell; let T1 := cfg.T1 raw1.length xs.length ell
        let L2 := cfg.L2 ell; let T2 := cfg.T2 raw1.length xs.length ell
        R.plan.cost z ≤
          C * ((L1 + 1) ^ 2 * (T1 + 1) + (L2 + 1) ^ 2 * (T2 + 1) +
            raw1.length + raw2.length + xs.length + n + m + ell + Rpub.log2 + 1) := by
  obtain ⟨Rpkt, Cpkt, hpkt⟩ :=
    seedPacket_region cfg.a cfg.A_setup cfg.C_w cfg.C_κ cfg.C_W₀ cfg.D_cap cfg.d_cap cfg.e_cap
  -- 1. Compute `ell = Nat.clog 2 Rpub`
  let s1 := (verified_moving_action (fun z : InnerIn => (z.1.2.2, z))).thenDo
    (Engine.Library.ceilLogRegion.first InnerIn)
  -- 2. Compute `pkt = cfg.pkt ell`
  let s2 := (verified_moving_action (fun z : ℕ × InnerIn => (z.1, z))).thenDo
    (Rpkt.first (ℕ × InnerIn))
  -- 3. Compute `sched = cfg.schedule (raw1.length, xs.length, Rpub, ell)`
  let s3 := (verified_moving_action (fun z : SeedPacket × ℕ × InnerIn =>
      ((z.2.2.2.1.length, z.2.2.2.2.2.length, z.2.2.1.2.2, z.2.1),
        (z.1, z.2.2.1.1, z.2.2.1.2.1, z.2.2.2.2.2.length,
          z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)))).thenDo
    ((scheduleRegion cfg).first
      (SeedPacket × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
  -- 4. Run Stage 1 simulator
  let s4 := (verified_moving_action
      (fun z : ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) ×
          (SeedPacket × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
        let L1 := z.1.1.1; let T1 := z.1.1.2
        let L2 := z.1.2.1.1; let T2 := z.1.2.1.2; let cOut := z.1.2.2
        let pkt := z.2.1; let n := z.2.2.1; let m := z.2.2.2.1; let xsLen := z.2.2.2.2.1
        let raw1 := z.2.2.2.2.2.1; let raw2 := z.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2
        ((((L1, T1, cOut), pkt, raw1, xs) : Stage1SimIn),
          ((n, m), (L2, T2, cOut), pkt, raw2, xsLen)))).thenDo
    ((stage1SimRegion cfg).first
      ((ℕ × ℕ) × (ℕ × ℕ × ℕ) × SeedPacket × List ℕ × ℕ))
  -- 5. Compute guard flag `ok` and assemble Stage2SimIn
  let s5 := verified_moving_action
    (fun z : Stage1Output × ((ℕ × ℕ) × (ℕ × ℕ × ℕ) × SeedPacket × List ℕ × ℕ) =>
      let out1 := z.1
      let n := z.2.1.1; let m := z.2.1.2
      let s2Par := z.2.2.1; let pkt := z.2.2.2.1
      let raw2 := z.2.2.2.2.1; let xsLen := z.2.2.2.2.2
      let ok := if out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n then 1 else 0
      (ok, ((s2Par, pkt, raw2, xsLen, out1.2.2.1, out1.2.2.2.1) : Stage2SimIn)))
  -- 6. Branch on `ok = 1`
  let rGo : VerifiedRegion (fun z : ℕ × Stage2SimIn => stage2SimFn cfg z.2) :=
    ((verified_moving_action (fun z : ℕ × Stage2SimIn => z.2)).thenDo
      (stage2SimRegion cfg)).congr (fun _ => rfl)
  let rNo : VerifiedRegion (fun _ : ℕ × Stage2SimIn =>
      ((0 : ℕ), (1 : ℕ), ([] : List Parts), ([] : List Parts))) :=
    ((verified_moving_action (fun z : ℕ × Stage2SimIn => z.1)).thenDo
      rejectFromNatRegion).congr (fun _ => rfl)
  let s6 := VerifiedRegion.branch (fun z : ℕ × Stage2SimIn => z.1 = 1) stage2GuardProbe rGo rNo
  let R : VerifiedRegion (runPosFn cfg) :=
    (((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).thenDo s6).congr (fun z => by
      dsimp only [s1, s2, s3, s4, s5, s6, rGo, rNo, runPosFn, StageCfg.pkt]
      set out1 := stage1SimFn cfg
        (((cfg.schedule (z.2.1.length, z.2.2.2.length, z.1.2.2, Nat.clog 2 z.1.2.2)).1.1,
          (cfg.schedule (z.2.1.length, z.2.2.2.length, z.1.2.2, Nat.clog 2 z.1.2.2)).1.2,
          (cfg.schedule (z.2.1.length, z.2.2.2.length, z.1.2.2, Nat.clog 2 z.1.2.2)).2.2),
         seedPacket cfg.a cfg.A_setup cfg.C_w cfg.C_κ cfg.C_W₀ cfg.D_cap cfg.d_cap cfg.e_cap
           (Nat.clog 2 z.1.2.2), z.2.1, z.2.2.2)
      by_cases hP : out1.1 = 1 ∧ out1.2.2.1.length = z.1.2.1 ∧ out1.2.2.2.1.length ≤ z.1.1 <;>
        simp [hP])
  let tbl1 := (VM.table (MachineKit.Portable.flat cfg.p1)).length
  let tbl2 := (VM.table (MachineKit.Portable.flat cfg.p2)).length
  let C := 10000 + Cpkt + 2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) +
    2 * tbl1 + 2 * tbl2 + 2000
  refine ⟨R, C, fun z => ?_⟩
  dsimp only [R, s1, s2, s3, s4, s5, s6, rGo, rNo]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost]
  set n := z.1.1; set m := z.1.2.1; set Rpub := z.1.2.2
  set raw1 := z.2.1; set raw2 := z.2.2.1; set xs := z.2.2.2
  set ell := Nat.clog 2 Rpub
  set pkt := cfg.pkt ell
  set L1 := cfg.L1 ell; set T1 := cfg.T1 raw1.length xs.length ell
  set L2 := cfg.L2 ell; set T2 := cfg.T2 raw1.length xs.length ell
  set cOut := outCap Rpub
  set out1 := stage1SimFn cfg ((L1, T1, cOut), pkt, raw1, xs)
  set M := (L1 + 1) ^ 2 * (T1 + 1) + (L2 + 1) ^ 2 * (T2 + 1) +
    raw1.length + raw2.length + xs.length + n + m + ell + Rpub.log2 + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hcl : Engine.Library.ceilLogRegion.plan.cost Rpub = 2 * Rpub.log2 + 6 := rfl
  have hp := hpkt ell
  have hsc := scheduleRegion_cost_le cfg (raw1.length, xs.length, Rpub, ell)
  have hs1 := stage1Sim_cost_le cfg hVM ((L1, T1, cOut), pkt, raw1, xs)
  dsimp only at hs1
  rw [hcl]
  change 1 + (2 * Rpub.log2 + 6) +
    (1 + Rpkt.plan.cost ell) +
    (1 + (scheduleRegion cfg).plan.cost (raw1.length, xs.length, Rpub, ell)) +
    (1 + (stage1SimRegion cfg).plan.cost ((L1, T1, cOut), pkt, raw1, xs)) +
    1 + (1 + if (if out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n then 1 else 0) = 1
      then 1 + (stage2SimRegion cfg).plan.cost
        ((L2, T2, cOut), pkt, raw2, xs.length, out1.2.2.1, out1.2.2.2.1)
      else 1 + rejectFromNatRegion.plan.cost
        (if out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n then 1 else 0)) ≤ C * M
  by_cases hok : out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n
  · simp only [hok, and_self, ↓reduceIte]
    have hs2 := stage2Sim_cost_le cfg hVM ((L2, T2, cOut), pkt, raw2, xs.length,
      out1.2.2.1, out1.2.2.2.1)
    dsimp only at hs2
    have hfl_le : out1.2.2.1.length = m := hok.2.1
    have hpr_le : out1.2.2.2.1.length ≤ n := hok.2.2
    have hCpkt : Cpkt * (ell + 1) ≤ Cpkt * M := Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
    have hC1 : (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * 1 ≤
        (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * M :=
      Nat.mul_le_mul_left _ hM1
    have hCM : C * M = 10000 * M + Cpkt * M +
        (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * M := by
      dsimp only [C]; ring
    have h10k_eq : 10000 * M = 10000 * (L1 + 1) ^ 2 * (T1 + 1) + 10000 * (L2 + 1) ^ 2 * (T2 + 1) +
        10000 * raw1.length + 10000 * raw2.length + 10000 * xs.length +
        10000 * n + 10000 * m + 10000 * ell + 10000 * Rpub.log2 + 10000 := by
      dsimp only [M]; ring
    have h10k : 10000 * (L1 + 1) ^ 2 * (T1 + 1) + 10000 * (L2 + 1) ^ 2 * (T2 + 1) +
        3 * (raw1.length + xs.length) +
        3 * (raw2.length + 2 * out1.2.2.1.length + 2 * out1.2.2.2.1.length) +
        2 * Rpub.log2 ≤ 10000 * M := by
      omega
    omega
  · have hite : (if out1.1 = 1 ∧ out1.2.2.1.length = m ∧ out1.2.2.2.1.length ≤ n then 1 else 0) = 0 :=
      if_neg hok
    simp only [hite, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hrej := rejectFromNat_cost 0
    have hCpkt : Cpkt * (ell + 1) ≤ Cpkt * M := Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
    have hC1 : (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * 1 ≤
        (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * M :=
      Nat.mul_le_mul_left _ hM1
    have hCM : C * M = 10000 * M + Cpkt * M +
        (2 * (cfg.d_L1 + cfg.d_T1 + cfg.d_L2 + cfg.d_T2) + 2 * tbl1 + 2 * tbl2 + 2000) * M := by
      dsimp only [C]; ring
    have h10k_eq : 10000 * M = 10000 * (L1 + 1) ^ 2 * (T1 + 1) + 10000 * (L2 + 1) ^ 2 * (T2 + 1) +
        10000 * raw1.length + 10000 * raw2.length + 10000 * xs.length +
        10000 * n + 10000 * m + 10000 * ell + 10000 * Rpub.log2 + 10000 := by
      dsimp only [M]; ring
    have h10k : 10000 * (L1 + 1) ^ 2 * (T1 + 1) +
        3 * (raw1.length + xs.length) + 2 * Rpub.log2 ≤ 10000 * M := by
      omega
    omega

/-- Complete inner solver (before `post`): branches on `m = 0` vs `m ≥ 1`. -/
noncomputable def runInnerFn {Store : Type}
    (front : List ℕ × ℕ → ParsedCore × Store) (cfg : StageCfg) (z : List ℕ × List ℕ) : Output :=
  let parsed := (front (z.1, z.2.length)).1
  if parsed.m = 0 then emptyEdgeOutput parsed.n
  else runPosFn cfg ((parsed.n, parsed.m, parsed.Rpub), (z.1, z.1, z.2))

/-- Complete small-word solver with `post` applied to `(raw, innerOutput)`. -/
noncomputable def runRawPostFn {Store : Type}
    (front : List ℕ × ℕ → ParsedCore × Store) (cfg : StageCfg)
    (post : List ℕ × Output → Output) (z : List ℕ × List ℕ) : Output :=
  post (z.1, runInnerFn front cfg z)

private noncomputable def mZeroProbe : CheckedProbe (fun z : InnerIn => z.1.2.1 = 0) :=
  compile_checked_probe(fun z : InnerIn => z.1.2.1 = 0)

theorem runRawPost_region {Store : Type}
    [Layout Store] [Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    {front : List ℕ × ℕ → ParsedCore × Store} (frontRegion : VerifiedRegion front)
    (cfg : StageCfg)
    {post : List ℕ × Output → Output} (postRegion : VerifiedRegion post)
    (hVM : ∀ st : VM.State, (VM.region VM.binaryArithmetic).plan.cost st ≤
      VM.fuel st * (300 * (VM.width st.1 + 1) ^ 2 + 10 * VM.width st.1 + 30) + 1) :
    ∃ (R : VerifiedRegion (runRawPostFn front cfg post)) (C : ℕ),
      ∀ z : List ℕ × List ℕ,
        let raw := z.1; let xs := z.2
        let parsed := (front (raw, xs.length)).1
        let n := parsed.n; let m := parsed.m; let Rpub := parsed.Rpub
        let ell := Nat.clog 2 Rpub
        let L1 := cfg.L1 ell; let T1 := cfg.T1 raw.length xs.length ell
        let L2 := cfg.L2 ell; let T2 := cfg.T2 raw.length xs.length ell
        let yIn := runInnerFn front cfg z
        R.plan.cost z ≤
          frontRegion.plan.cost (raw, xs.length) +
          postRegion.plan.cost (raw, yIn) +
          C * (raw.length + n + 1) +
          (if m = 0 then 0 else
            C * ((L1 + 1) ^ 2 * (T1 + 1) + (L2 + 1) ^ 2 * (T2 + 1) +
              raw.length + xs.length + n + m + ell + Rpub.log2 + 1)) := by
  obtain ⟨Rempty, Cempty, hempty⟩ := emptyEdge_region
  obtain ⟨Rpos, Cpos, hpos⟩ := runPos_region cfg hVM
  -- 1. Clone `raw` 4 times: `(raw, xs) ↦ (((raw, xs.length), ((raw, raw, xs), raw)))`
  let s1 := (dup4ListNatRegion.first (List ℕ)).thenDo
    (verified_moving_action (fun w : ((List ℕ × List ℕ) × (List ℕ × List ℕ)) × List ℕ =>
      ((w.1.1.1, w.2.length), ((w.1.1.2, w.1.2.1, w.2), w.1.2.2))))
  -- 2. Run `frontRegion`, drop `Store`, extract `(n, m, Rpub)`
  let s2 := ((frontRegion.first ((List ℕ × List ℕ × List ℕ) × List ℕ)).thenDo
    ((wireFst (A := ParsedCore) (B := Store)).first ((List ℕ × List ℕ × List ℕ) × List ℕ))).thenDo
    (verified_moving_action (fun w : ParsedCore × ((List ℕ × List ℕ × List ℕ) × List ℕ) =>
      ((((w.1.n, w.1.m, w.1.Rpub), w.2.1) : InnerIn), w.2.2)))
  -- 3. Branch on `m = 0` inside `.first (List ℕ)`
  let rEmptyArm : VerifiedRegion (fun z : InnerIn => emptyEdgeOutput z.1.1) :=
    ((verified_moving_action (fun z : InnerIn => z.1.1)).thenDo Rempty).congr (fun _ => rfl)
  let rInner : VerifiedRegion (fun z : InnerIn =>
      if z.1.2.1 = 0 then emptyEdgeOutput z.1.1 else runPosFn cfg z) :=
    VerifiedRegion.branch (fun z : InnerIn => z.1.2.1 = 0) mZeroProbe rEmptyArm Rpos
  let s3 := (rInner.first (List ℕ)).thenDo
    (verified_moving_action (fun w : Output × List ℕ => (w.2, w.1)))
  -- 4. Run `postRegion`
  let R : VerifiedRegion (runRawPostFn front cfg post) :=
    (((s1.thenDo s2).thenDo s3).thenDo postRegion).congr (fun _ => rfl)
  let C := Cempty + Cpos + 50
  refine ⟨R, C, fun z => ?_⟩
  dsimp only [R, s1, s2, s3, rInner, rEmptyArm]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.branch_cost, dup4ListNat_cost, wireFst_cost]
  set raw := z.1; set xs := z.2
  set parsed := (front (raw, xs.length)).1
  set n := parsed.n; set m := parsed.m; set Rpub := parsed.Rpub
  split_ifs with hm0
  · have he := hempty n
    have h1 : Cempty * (n + 1) ≤ Cempty * (raw.length + n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 21 * raw.length + 30 ≤ 50 * (raw.length + n + 1) := by omega
    have hCM : C * (raw.length + n + 1) =
        Cempty * (raw.length + n + 1) + Cpos * (raw.length + n + 1) +
        50 * (raw.length + n + 1) := by dsimp only [C]; ring
    have hyIn : runInnerFn front cfg z = emptyEdgeOutput n := by
      unfold runInnerFn; dsimp only [raw, xs, parsed, n, m]; rw [if_pos hm0]
    rw [hyIn]
    change 21 * raw.length + 13 + 1 +
      (frontRegion.plan.cost (raw, xs.length) + 1 + 1) +
      (1 + (1 + Rempty.plan.cost n) + 1) +
      postRegion.plan.cost (raw, emptyEdgeOutput n) ≤ _
    omega
  · have hp := hpos ((n, m, Rpub), (raw, raw, xs))
    dsimp only at hp
    have h1 : 21 * raw.length + 30 ≤ C * (raw.length + n + 1) := by
      have : 50 * (raw.length + n + 1) ≤ C * (raw.length + n + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      omega
    have h2 : Cpos * ((cfg.L1 (Nat.clog 2 Rpub) + 1) ^ 2 *
          (cfg.T1 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
        (cfg.L2 (Nat.clog 2 Rpub) + 1) ^ 2 *
          (cfg.T2 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
        raw.length + raw.length + xs.length + n + m + Nat.clog 2 Rpub + Rpub.log2 + 1) ≤
        C * ((cfg.L1 (Nat.clog 2 Rpub) + 1) ^ 2 *
          (cfg.T1 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
        (cfg.L2 (Nat.clog 2 Rpub) + 1) ^ 2 *
          (cfg.T2 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
        raw.length + xs.length + n + m + Nat.clog 2 Rpub + Rpub.log2 + 1) +
        Cpos * (raw.length + n + 1) := by
      have hsplit : ((cfg.L1 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T1 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          (cfg.L2 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T2 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          raw.length + raw.length + xs.length + n + m + Nat.clog 2 Rpub + Rpub.log2 + 1) =
          ((cfg.L1 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T1 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          (cfg.L2 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T2 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          raw.length + xs.length + n + m + Nat.clog 2 Rpub + Rpub.log2 + 1) + raw.length := by
        omega
      rw [hsplit, Nat.mul_add]
      have ha := Nat.mul_le_mul_right ((cfg.L1 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T1 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          (cfg.L2 (Nat.clog 2 Rpub) + 1) ^ 2 *
            (cfg.T2 raw.length xs.length (Nat.clog 2 Rpub) + 1) +
          raw.length + xs.length + n + m + Nat.clog 2 Rpub + Rpub.log2 + 1)
        (show Cpos ≤ C by dsimp only [C]; omega)
      have hb := Nat.mul_le_mul_left Cpos (show raw.length ≤ raw.length + n + 1 by omega)
      omega
    have hCM : (21 * raw.length + 30) + Cpos * (raw.length + n + 1) ≤ C * (raw.length + n + 1) := by
      have hdist : C * (raw.length + n + 1) =
          Cempty * (raw.length + n + 1) + Cpos * (raw.length + n + 1) +
          50 * (raw.length + n + 1) := by dsimp only [C]; ring
      omega
    have hyIn : runInnerFn front cfg z = runPosFn cfg ((n, m, Rpub), (raw, raw, xs)) := by
      unfold runInnerFn; dsimp only [raw, xs, parsed, n, m, Rpub]; rw [if_neg hm0]
    rw [hyIn]
    change 21 * raw.length + 13 + 1 +
      (frontRegion.plan.cost (raw, xs.length) + 1 + 1) +
      (1 + Rpos.plan.cost ((n, m, Rpub), (raw, raw, xs)) + 1) +
      postRegion.plan.cost (raw, runPosFn cfg ((n, m, Rpub), (raw, raw, xs))) ≤ _
    omega

end BlockFlow.Word.Program.CorePipelineRegions
