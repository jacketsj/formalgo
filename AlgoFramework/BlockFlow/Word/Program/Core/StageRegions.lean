import BlockFlow.Word.Program.RefineRegion
import BlockFlow.Word.Exit.Passes
import Engine.FlagRetryAdapter.Wire

/-!
# WP6 Core helper: small post-processing regions for Stage 1 and Stage 2

Provides:
- `stage1PostRegion`: converts `Loop.Decision` to `Stage1Output` in `≤ 15` steps,
- `dropStoreRegion`: polymorphic `Store × Exit.Reply → Exit.Reply` projection via `Wire.snd`,
- `replyToOutputRegion`: converts `Exit.Reply` to `Stage2Output` in `≤ 15` steps.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CoreStages

open Engine Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Word BlockFlow.Word.StageRegion BlockFlow.Word.Exit.Pass

/-! ## Stage 1 post-processing -/

abbrev StageDecision := BlockFlow.Word.StageRegion.Decision

def stage1Post (dec : StageDecision) : Stage1Output :=
  if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)

noncomputable def stage1FlagProbe : CheckedProbe (fun dec : StageDecision => dec.1 = 2) :=
  compile_checked_probe(fun dec : StageDecision => dec.1 = 2)

noncomputable def stage1AcceptRegion :
    VerifiedRegion (fun dec : StageDecision => ((1 : ℕ), dec.2.1)) :=
  verified_moving_action(fun dec : StageDecision => ((1 : ℕ), dec.2.1))

noncomputable def mkZeroNat1 : VerifiedRegion (fun _ : StageDecision => (0 : ℕ)) :=
  verified_moving_action(fun _ : StageDecision => (0 : ℕ))

noncomputable def dupZero1 :
    VerifiedRegion (fun z : ℕ × List Parts => ((0 : ℕ), z.2)) :=
  verified_moving_action(fun z : ℕ × List Parts => ((0 : ℕ), z.2))

noncomputable def finishReject1 :
    VerifiedRegion (fun z : (ℕ × List Parts) × List Parts =>
      ((0 : ℕ), ((0 : ℕ), z.2, z.1.2, (0 : ℕ)))) :=
  verified_moving_action(fun z : (ℕ × List Parts) × List Parts =>
    ((0 : ℕ), ((0 : ℕ), z.2, z.1.2, (0 : ℕ))))

noncomputable def stage1RejectRegion :
    VerifiedRegion (fun _ : StageDecision => ((0 : ℕ), emptyReply)) :=
  ((((mkZeroNat1.thenDo zeroRegion).thenDo dupZero1).thenDo
    (zeroRegion.first (List Parts))).thenDo finishReject1).congr (fun _ => rfl)

noncomputable def stage1PostRegion : VerifiedRegion stage1Post :=
  VerifiedRegion.branch (fun dec : StageDecision => dec.1 = 2)
    stage1FlagProbe stage1AcceptRegion stage1RejectRegion

theorem stage1Post_cost (dec : StageDecision) :
    stage1PostRegion.plan.cost dec ≤ 15 := by
  unfold stage1PostRegion
  rw [VerifiedRegion.branch_cost]
  split_ifs
  · change 1 + 1 ≤ 15; omega
  · dsimp only [stage1RejectRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost]
    change 1 + (1 + zeroWork 0 + 1 + zeroWork 0 + 1) ≤ 15
    unfold zeroWork
    omega

/-! ## Polymorphic `Store × Exit.Reply → Exit.Reply` projection -/

noncomputable def dropStoreRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    VerifiedRegion (Prod.snd : Store × Exit.Reply → Exit.Reply) :=
  VerifiedRegion.action Prod.snd
    ((Engine.FlagRetry.Glue.Wire.snd
      (Engine.FlagRetry.Glue.Wire.id (A := Store × Exit.Reply))).region (by
      simp only [Engine.FlagRetry.Glue.Wire.snd, Engine.FlagRetry.Glue.Wire.id,
        List.range_eq_range', List.drop_range']
      exact List.nodup_range')).code

theorem dropStore_cost {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (x : Store × Exit.Reply) :
    (dropStoreRegion (Store := Store)).plan.cost x = 1 := rfl

/-! ## Stage 2 post-processing (`replyToOutput`) -/

noncomputable def replyFlagProbe : CheckedProbe (fun y : Exit.Reply => y.1 = 1) :=
  compile_checked_probe(fun y : Exit.Reply => y.1 = 1)

noncomputable def replyAcceptRegion :
    VerifiedRegion (fun y : Exit.Reply => ((1 : ℕ), y.2.2.2, y.2.1, y.2.2.1)) :=
  verified_moving_action(fun y : Exit.Reply => ((1 : ℕ), y.2.2.2, y.2.1, y.2.2.1))

noncomputable def mkZeroNat2 : VerifiedRegion (fun _ : Exit.Reply => (0 : ℕ)) :=
  verified_moving_action(fun _ : Exit.Reply => (0 : ℕ))

noncomputable def finishReject2 :
    VerifiedRegion (fun z : (ℕ × List Parts) × List Parts =>
      ((0 : ℕ), (1 : ℕ), z.2, z.1.2)) :=
  verified_moving_action(fun z : (ℕ × List Parts) × List Parts =>
    ((0 : ℕ), (1 : ℕ), z.2, z.1.2))

noncomputable def replyRejectRegion :
    VerifiedRegion (fun _ : Exit.Reply =>
      ((0 : ℕ), (1 : ℕ), ([] : List Parts), ([] : List Parts))) :=
  ((((mkZeroNat2.thenDo zeroRegion).thenDo dupZero1).thenDo
    (zeroRegion.first (List Parts))).thenDo finishReject2).congr (fun _ => rfl)

noncomputable def replyToOutputRegion : VerifiedRegion replyToOutput :=
  (VerifiedRegion.branch (fun y : Exit.Reply => y.1 = 1)
    replyFlagProbe replyAcceptRegion replyRejectRegion).congr (fun _ => rfl)

theorem replyToOutput_cost (y : Exit.Reply) :
    replyToOutputRegion.plan.cost y ≤ 15 := by
  unfold replyToOutputRegion
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  split_ifs
  · change 1 + 1 ≤ 15; omega
  · dsimp only [replyRejectRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost]
    change 1 + (1 + zeroWork 0 + 1 + zeroWork 0 + 1) ≤ 15
    unfold zeroWork
    omega

end BlockFlow.Word.Program.CoreStages
