import BlockFlow.Word.StageRegion.Trim
import BlockFlow.Word.StageRegion.Boundary
import Engine.FlagRetryAdapter.Wire
import Engine.ClonePlan
import Engine.RawMetricPlan
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-! Concrete copy and metric-scan `VerifiedRegion`s for `LoopConcrete` (WP2c Phase B).
Factored by component so compilation is fast and modular. -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.LoopConcrete

open Engine Engine.Library Engine.FixedGrid Engine.FlagRetry.Glue
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Word

abbrev BlockCursorWords := Boundary.BlockCursorWords
abbrev TrimStatic := Trim.TrimStatic
abbrev BoundaryEnv := Boundary.BoundaryEnv
abbrev LoopConcrete :=
  ℕ × Exit.Reply × BlockCursorWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv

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

local macro "cwires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Wire.zero, count_pair, count_nat, count_list, count_rows, List.range_eq_range',
      take_range'_min, List.drop_range', List.take_append, List.drop_append,
      List.length_range', take_left_range, drop_left_range, Nat.add_zero, Nat.zero_add,
      List.append_nil, List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

/-! ### Generic product combinators for copy and measure -/

noncomputable def prodCopy {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [Layout.MetricBound A] [Layout.MetricBound B]
    (a : VerifiedRegion (fun x : A => (x, x)))
    (b : VerifiedRegion (fun x : B => (x, x))) :
    VerifiedRegion (fun p : A × B => (p, p)) :=
  let w1 : Wire (fun y : (A × A) × B => (y.2, y.1)) :=
    let w := Wire.id ((A × A) × B)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (B × B) × (A × A) => ((y.2.1, y.1.1), (y.2.2, y.1.2))) :=
    let w := Wire.id ((B × B) × (A × A))
    (w.snd.fst.pair w.fst.fst).pair (w.snd.snd.pair w.fst.snd)
  ((((a.first B).thenDo (wired w1 (by unfold w1; cwires))).thenDo (b.first (A × A))).thenDo
    (wired w2 (by unfold w2; cwires))).congr (fun _ => rfl)

theorem prodCopy_cost {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [Layout.MetricBound A] [Layout.MetricBound B]
    (a : VerifiedRegion (fun x : A => (x, x)))
    (b : VerifiedRegion (fun x : B => (x, x))) (p : A × B) :
    (prodCopy a b).plan.cost p = a.plan.cost p.1 + b.plan.cost p.2 + 2 := by
  simp only [prodCopy, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, wired, VerifiedRegion.action_cost]
  omega

noncomputable def mergeStatsRegion :
    VerifiedRegion (fun p : RawMetricPlan.Stats × RawMetricPlan.Stats =>
      RawMetricPlan.merge p.1 p.2) :=
  verified_moving_action(fun p : RawMetricPlan.Stats × RawMetricPlan.Stats =>
    RawMetricPlan.merge p.1 p.2)

noncomputable def prodMeasure {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [Layout.MetricBound A] [Layout.MetricBound B]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B]
    (a : VerifiedRegion (fun x : A => (x, RawMetricPlan.measure x)))
    (b : VerifiedRegion (fun x : B => (x, RawMetricPlan.measure x))) :
    VerifiedRegion (fun p : A × B => (p, RawMetricPlan.measure p)) :=
  let w1 : Wire (fun y : (A × RawMetricPlan.Stats) × B => (y.2, y.1)) :=
    let w := Wire.id ((A × RawMetricPlan.Stats) × B)
    w.snd.pair w.fst
  let w2 : Wire (fun y : (B × RawMetricPlan.Stats) × (A × RawMetricPlan.Stats) =>
      ((y.2.2, y.1.2), (y.2.1, y.1.1))) :=
    let w := Wire.id ((B × RawMetricPlan.Stats) × (A × RawMetricPlan.Stats))
    (w.snd.snd.pair w.fst.snd).pair (w.snd.fst.pair w.fst.fst)
  let w3 : Wire (fun y : RawMetricPlan.Stats × (A × B) => (y.2, y.1)) :=
    let w := Wire.id (RawMetricPlan.Stats × (A × B))
    w.snd.pair w.fst
  ((((((a.first B).thenDo (wired w1 (by unfold w1; cwires))).thenDo
      (b.first (A × RawMetricPlan.Stats))).thenDo (wired w2 (by unfold w2; cwires))).thenDo
      (mergeStatsRegion.first (A × B))).thenDo (wired w3 (by unfold w3; cwires))).congr
    (fun _ => rfl)

theorem prodMeasure_cost {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [Loader B]
    [Layout.MetricBound A] [Layout.MetricBound B]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B]
    (a : VerifiedRegion (fun x : A => (x, RawMetricPlan.measure x)))
    (b : VerifiedRegion (fun x : B => (x, RawMetricPlan.measure x))) (p : A × B) :
    (prodMeasure a b).plan.cost p = a.plan.cost p.1 + b.plan.cost p.2 + 4 := by
  simp only [prodMeasure, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, mergeStatsRegion, wired, VerifiedRegion.action_cost]
  omega

/-! ### Component copy regions -/

private noncomputable def copyNat : VerifiedRegion (fun x : ℕ => (x, x)) :=
  verified_moving_action(fun x : ℕ => (x, x))

private noncomputable def copyReplyCode :=
  compile_moving_region((ClonePlan.plan Exit.Reply).kernel)
private noncomputable def copyReply : VerifiedRegion (fun x : Exit.Reply => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan Exit.Reply) copyReplyCode
    (ClonePlan.work (A := Exit.Reply)) (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
-- Compiling ClonePlan for BlockCursorWords (6 flat lists).
private noncomputable def copyCursorCode :=
  compile_moving_region((ClonePlan.plan BlockCursorWords).kernel)
private noncomputable def copyCursor : VerifiedRegion (fun x : BlockCursorWords => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan BlockCursorWords) copyCursorCode
    (ClonePlan.work (A := BlockCursorWords)) (fun _ => le_rfl)

private noncomputable def copyTapeCode :=
  compile_moving_region((ClonePlan.plan (List ℕ × ℕ)).kernel)
private noncomputable def copyTape : VerifiedRegion (fun x : List ℕ × ℕ => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan (List ℕ × ℕ)) copyTapeCode
    (ClonePlan.work (A := List ℕ × ℕ)) (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
-- Compiling ClonePlan for TrimStatic (4 flat lists).
private noncomputable def copyTrimCode :=
  compile_moving_region((ClonePlan.plan TrimStatic).kernel)
private noncomputable def copyTrim : VerifiedRegion (fun x : TrimStatic => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan TrimStatic) copyTrimCode
    (ClonePlan.work (A := TrimStatic)) (fun _ => le_rfl)

set_option maxHeartbeats 8000000 in
-- Compiling ClonePlan for BoundaryEnv (Exit.Static × Exit.Params).
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def copyBEnvCode :=
  compile_moving_region((ClonePlan.plan BoundaryEnv).kernel)
private noncomputable def copyBEnv : VerifiedRegion (fun x : BoundaryEnv => (x, x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan BoundaryEnv) copyBEnvCode
    (ClonePlan.work (A := BoundaryEnv)) (fun _ => le_rfl)

noncomputable def copyRegion : VerifiedRegion (fun c : LoopConcrete => (c, c)) :=
  prodCopy copyNat (prodCopy copyReply (prodCopy copyCursor
    (prodCopy copyTape (prodCopy copyTrim copyBEnv))))

theorem copyRegion_cost (c : LoopConcrete) :
    copyRegion.plan.cost c ≤ ClonePlan.work c + 5 := by
  unfold copyRegion
  simp only [prodCopy_cost, copyNat, copyReply, copyCursor, copyTape, copyTrim, copyBEnv,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, ClonePlan.work_prod,
    ClonePlan.work_nat]
  omega

/-! ### Component measure regions -/

private noncomputable def measNat : VerifiedRegion (fun x : ℕ => (x, RawMetricPlan.measure x)) :=
  verified_moving_action(fun x : ℕ => (x, RawMetricPlan.measure x))

private noncomputable def measReplyCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan Exit.Reply).kernel)
private noncomputable def measReply :
    VerifiedRegion (fun x : Exit.Reply => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan Exit.Reply) measReplyCode
    (RawMetricPlan.work (A := Exit.Reply)) (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
-- Compiling RawMetricPlan for BlockCursorWords (6 flat lists).
private noncomputable def measCursorCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan BlockCursorWords).kernel)
private noncomputable def measCursor :
    VerifiedRegion (fun x : BlockCursorWords => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan BlockCursorWords) measCursorCode
    (RawMetricPlan.work (A := BlockCursorWords)) (fun _ => le_rfl)

private noncomputable def measTapeCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan (List ℕ × ℕ)).kernel)
private noncomputable def measTape :
    VerifiedRegion (fun x : List ℕ × ℕ => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan (List ℕ × ℕ)) measTapeCode
    (RawMetricPlan.work (A := List ℕ × ℕ)) (fun _ => le_rfl)

set_option maxHeartbeats 4000000 in
-- Compiling RawMetricPlan for TrimStatic (4 flat lists).
private noncomputable def measTrimCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan TrimStatic).kernel)
private noncomputable def measTrim :
    VerifiedRegion (fun x : TrimStatic => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan TrimStatic) measTrimCode
    (RawMetricPlan.work (A := TrimStatic)) (fun _ => le_rfl)

set_option maxHeartbeats 8000000 in
-- Compiling RawMetricPlan for BoundaryEnv (Exit.Static × Exit.Params).
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def measBEnvCode :=
  compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan BoundaryEnv).kernel)
private noncomputable def measBEnv :
    VerifiedRegion (fun x : BoundaryEnv => (x, RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan BoundaryEnv) measBEnvCode
    (RawMetricPlan.work (A := BoundaryEnv)) (fun _ => le_rfl)

noncomputable def measureRegion :
    VerifiedRegion (fun c : LoopConcrete => (c, RawMetricPlan.measure c)) :=
  prodMeasure measNat (prodMeasure measReply (prodMeasure measCursor
    (prodMeasure measTape (prodMeasure measTrim measBEnv))))

theorem measureRegion_cost (c : LoopConcrete) :
    measureRegion.plan.cost c ≤ RawMetricPlan.work c + 15 := by
  unfold measureRegion
  simp only [prodMeasure_cost, measNat, measReply, measCursor, measTape, measTrim, measBEnv,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, RawMetricPlan.work_prod,
    RawMetricPlan.work_nat]
  omega

end BlockFlow.Word.StageRegion.Impl.LoopConcrete
