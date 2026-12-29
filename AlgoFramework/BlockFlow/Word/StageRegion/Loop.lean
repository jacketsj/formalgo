import BlockFlow.Word.StageRegion.Trim
import BlockFlow.Word.StageRegion.Boundary
import BlockFlow.Word.StageRegion.LoopConcrete
import Engine.GuardedCountdown
import MachineKit.VerifiedGuardedBody
import MachineKit.VerifiedRegionWork

/-! Compiled guarded stage loop `VerifiedRegion` via `Engine.GuardedCountdown.verified`,
parameterized by an open compiled refinement `VerifiedRegion`, an evaluator `E : Evaluator Store`,
and copy/metric regions for the polymorphic `Cfg × Store` tail (WP2c Phase B). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.Loop

open Engine Engine.Library Engine.FixedGrid Engine.FlagRetry.Glue
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Ipm.Nonlinear BlockFlow.Word BlockFlow.Word.Eval

abbrev BlockStageWords := Boundary.BlockStageWords
abbrev BlockCursorWords := Boundary.BlockCursorWords
abbrev TrimStatic := Trim.TrimStatic
abbrev BoundaryEnv := Boundary.BoundaryEnv
abbrev LoopState (Cfg Store : Type) :=
  BlockCursorWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv × Cfg × Store
abbrev Refined (Cfg Store : Type) := ℕ × LoopState Cfg Store
abbrev RefineCall (Cfg Store : Type) := LoopState Cfg Store → Refined Cfg Store
abbrev LoopReply (Cfg Store : Type) := ℕ × Exit.Reply × LoopState Cfg Store
abbrev LoopInput (Cfg Store : Type) := (ℕ × ℕ) × LoopState Cfg Store
abbrev LoopFrame (Cfg Store : Type) := GuardedCountdown.Frame (LoopReply Cfg Store)
abbrev Decision := ℕ × Exit.Reply × ℕ
abbrev LoopConcrete :=
  ℕ × Exit.Reply × BlockCursorWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv

def loopConcrete {Cfg Store : Type} (r : LoopReply Cfg Store) : LoopConcrete :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)

def withPoint {Cfg Store : Type} (x : LoopState Cfg Store) (p : PointWords) :
    LoopState Cfg Store :=
  ((x.1.1, p, x.1.2.2), x.2)

def withLeft {Cfg Store : Type} (x : LoopState Cfg Store) (left : ℕ) :
    LoopState Cfg Store :=
  (((x.1.1.1, x.1.1.2.1, left), x.1.2), x.2)

def withTrimStatic {Cfg Store : Type} (x : LoopState Cfg Store) (t : TrimStatic) :
    LoopState Cfg Store :=
  (x.1, x.2.1, t, x.2.2.2)

def trimCallInput {Cfg Store : Type} (x : LoopState Cfg Store) : Trim.TrimInput :=
  (x.2.2.1, (x.2.2.2.1.1.2, 75 * x.2.2.2.1.1.1 + 3), x.1.2.1)

def boundaryCallInput {Cfg Store : Type} (x : LoopState Cfg Store) :
    Boundary.BoundaryInput Store :=
  (x.1, x.2.2.2.1, x.2.2.2.2.2)

def boundaryReply {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  let r := Boundary.output E (boundaryCallInput x)
  (r.1, r.2.2.1, (r.2.1, x.2.1, x.2.2.1, r.2.2.2.1, x.2.2.2.2.1, r.2.2.2.2))

def afterRefine {Cfg Store : Type} (z : Refined Cfg Store) : LoopReply Cfg Store :=
  if z.1 = 1 then
    (0, Boundary.emptyReply, withLeft z.2 (z.2.1.1.2.2 - 1))
  else
    (1, Boundary.emptyReply, z.2)

def activeReply {Cfg Store : Type} (call : RefineCall Cfg Store)
    (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  let t := Trim.output (trimCallInput x)
  let x' := withPoint (withTrimStatic x t.1) t.2.2
  if t.2.1 = 1 then afterRefine (call x') else (1, Boundary.emptyReply, x')

def action {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (call : RefineCall Cfg Store)
    (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  if x.1.1.2.2 = 0 then boundaryReply E x else activeReply call x

def step {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (call : RefineCall Cfg Store)
    (r : LoopReply Cfg Store) : LoopReply Cfg Store :=
  action E call r.2.2

def flag {Cfg Store : Type} (r : LoopReply Cfg Store) : ℕ := r.1

def start {Cfg Store : Type} (x : LoopInput Cfg Store) : LoopFrame Cfg Store :=
  ((x.1.1, x.1.2, 0), 0, Boundary.emptyReply, x.2)

def terminal {Cfg Store : Type} (z : LoopFrame Cfg Store) : Decision :=
  if z.1.2.2 = 0 ∧ z.2.1 = 2 then (2, z.2.2.1, z.2.2.2.2.1.2)
  else (1, Boundary.emptyReply, z.2.2.2.2.1.2)

def output {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (x : LoopInput Cfg Store) : Decision :=
  terminal (GuardedCountdown.output (step E call) flag (start x))

noncomputable def actionBound {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Layout Cfg] [Formalgo.Code Cfg ℕ]
    (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) (C_act : ℕ)
    (s : LoopState Cfg Store) : ℕ :=
  if s.1.1.2.2 = 0 then
    (if s.1.1.1 = 0 then 0
     else X.plan.cost (s.2.2.2.2.2, Boundary.exitCallOf s.1 s.2.2.2.1) +
       ClonePlan.work s.2.2.2.1.2) +
      Boundary.overhead (boundaryCallInput s) + C_act
  else
    let t := Trim.output (trimCallInput s)
    Trim.work (trimCallInput s) +
      (if t.2.1 = 1 then p.plan.cost (withPoint (withTrimStatic s t.1) t.2.2) else 0) +
      C_act

noncomputable def stepBodyBound {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Layout Cfg] [Formalgo.Code Cfg ℕ]
    [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call)
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (C_step : ℕ) (s : LoopState Cfg Store) : ℕ :=
  let r : LoopReply Cfg Store := (0, Boundary.emptyReply, s)
  let y : LoopReply Cfg Store := action E call s
  actionBound E X call p C_step s +
    copyExtra.plan.cost s.2.2.2.2 + ClonePlan.work (loopConcrete r) +
    measureExtra.plan.cost y.2.2.2.2.2.2 + RawMetricPlan.work (loopConcrete y) + C_step

/-! ### Helper: wired routing over abstract layouts -/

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

/-! ### Concrete scalar/header subregions (independent of `Cfg` and `Store`) -/

noncomputable def mergeStatsRegion := LoopConcrete.mergeStatsRegion

noncomputable def trimDepthRegion : VerifiedRegion (fun p : ℕ × ℕ => (p.2, 75 * p.1 + 3)) :=
  verified_moving_action(fun p : ℕ × ℕ => (p.2, 75 * p.1 + 3))

noncomputable def decLeftRegion : VerifiedRegion (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2 - 1)) :=
  verified_moving_action(fun p : ℕ × ℕ × ℕ => (p.1, p.2.1, p.2.2 - 1))

noncomputable def chooseHeaderYes :
    VerifiedRegion (fun p : ℕ × ℕ × ℕ => (p.1 - 1, p.2.1, p.2.2)) :=
  verified_moving_action(fun p : ℕ × ℕ × ℕ => (p.1 - 1, p.2.1, p.2.2))

noncomputable def chooseHeaderNo :
    VerifiedRegion (fun p : ℕ × ℕ × ℕ => (p.1 - 1, p.2.1, (1 : ℕ))) :=
  verified_moving_action(fun p : ℕ × ℕ × ℕ => (p.1 - 1, p.2.1, (1 : ℕ)))

def emptyReplyNatPlan (tag : ℕ) : Algorithm (fun x : ℕ => (tag, Boundary.emptyReply, x)) :=
  (Boundary.emptyReplyPlan ℕ).map fun z => (tag, z.2, z.1)

theorem emptyReplyNatPlan_cost (tag x : ℕ) : (emptyReplyNatPlan tag).cost x = 10 := rfl

noncomputable def emptyReply0Code := compile_moving_region((emptyReplyNatPlan 0).kernel)
noncomputable def emptyReply1Code := compile_moving_region((emptyReplyNatPlan 1).kernel)

noncomputable def emptyReply0Region :
    VerifiedRegion (fun x : ℕ => ((0 : ℕ), Boundary.emptyReply, x)) :=
  VerifiedRegion.ofBound (emptyReplyNatPlan 0) emptyReply0Code (fun _ => 10) (fun _ => le_rfl)

noncomputable def emptyReply1Region :
    VerifiedRegion (fun x : ℕ => ((1 : ℕ), Boundary.emptyReply, x)) :=
  VerifiedRegion.ofBound (emptyReplyNatPlan 1) emptyReply1Code (fun _ => 10) (fun _ => le_rfl)

def startHeaderPlan :
    Algorithm (fun p : ℕ × ℕ => (((p.1, p.2, (0 : ℕ)), (0 : ℕ)), Boundary.emptyReply)) :=
  (Boundary.emptyReplyPlan (ℕ × ℕ)).map fun z => (((z.1.1, z.1.2, 0), 0), z.2)

theorem startHeaderPlan_cost (p : ℕ × ℕ) : startHeaderPlan.cost p = 10 := rfl

noncomputable def startHeaderCode := compile_moving_region(startHeaderPlan.kernel)

noncomputable def startHeaderRegion :
    VerifiedRegion (fun p : ℕ × ℕ => (((p.1, p.2, (0 : ℕ)), (0 : ℕ)), Boundary.emptyReply)) :=
  VerifiedRegion.ofBound startHeaderPlan startHeaderCode (fun _ => 10) (fun _ => le_rfl)

/-! ### Polymorphic stage action and guarded countdown -/

section Poly

variable {Cfg Store : Type}
  [Layout Cfg] [Formalgo.Code Cfg ℕ] [Loader Cfg] [Layout.MetricBound Cfg]
  [ClonePlan Cfg] [RawMetricPlan.Measure Cfg]
  [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
  [ClonePlan Store] [RawMetricPlan.Measure Store]

private theorem merge_assoc (a b c : RawMetricPlan.Stats) :
    RawMetricPlan.merge (RawMetricPlan.merge a b) c =
      RawMetricPlan.merge a (RawMetricPlan.merge b c) := by
  unfold RawMetricPlan.merge
  ext <;> simp [Nat.add_assoc, max_assoc]

private theorem measure_prod_eq {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    [RawMetricPlan.Measure A] [RawMetricPlan.Measure B] (a : A) (b : B) :
    RawMetricPlan.measure (a, b) =
      RawMetricPlan.merge (RawMetricPlan.measure a) (RawMetricPlan.measure b) := rfl

omit [Layout Cfg] [Loader Cfg] [Layout.MetricBound Cfg] [ClonePlan Cfg]
  [Layout Store] [Loader Store] [Layout.MetricBound Store] [ClonePlan Store] in
private theorem measure_loopReply_eq (r : LoopReply Cfg Store) :
    RawMetricPlan.measure r =
      RawMetricPlan.merge (RawMetricPlan.measure (loopConcrete r))
        (RawMetricPlan.measure r.2.2.2.2.2.2) := by
  rcases r with ⟨tag, rep, cur, tape, ts, benv, extra⟩
  unfold loopConcrete
  dsimp only
  simp only [measure_prod_eq, merge_assoc]

/-! #### 1. Action region (`boundaryReply` vs `activeReply`) -/

private abbrev BoundTail (Cfg : Type) := (List ℕ × ℕ) × TrimStatic × Cfg

private noncomputable def wBoundIn :
    VerifiedRegion (fun s : LoopState Cfg Store =>
      (boundaryCallInput s, ((s.2.1, s.2.2.1, s.2.2.2.2.1) : BoundTail Cfg))) :=
  let w := Wire.id (LoopState Cfg Store)
  let c := w.fst
  let tape := w.snd.fst
  let ts := w.snd.snd.fst
  let benv := w.snd.snd.snd.fst
  let cfg := w.snd.snd.snd.snd.fst
  let st := w.snd.snd.snd.snd.snd
  wired ((c.pair (benv.pair st)).pair (tape.pair (ts.pair cfg))) (by lwires)

private noncomputable def wBoundOut :
    VerifiedRegion (fun z : Boundary.BoundaryResult Store × BoundTail Cfg =>
      ((z.1.1, z.1.2.2.1,
        (z.1.2.1, z.2.1, z.2.2.1, z.1.2.2.2.1, z.2.2.2, z.1.2.2.2.2)) : LoopReply Cfg Store)) :=
  let w := Wire.id (Boundary.BoundaryResult Store × BoundTail Cfg)
  let r := w.fst
  let t := w.snd
  let state := r.snd.fst.pair (t.fst.pair (t.snd.fst.pair
    (r.snd.snd.snd.fst.pair (t.snd.snd.pair r.snd.snd.snd.snd))))
  wired (r.fst.pair (r.snd.snd.fst.pair state)) (by lwires)

private noncomputable def boundaryActionRegion (E : Evaluator Store)
    (X : VerifiedRegion (Exit.exitRun E)) :
    VerifiedRegion (boundaryReply (Cfg := Cfg) E) :=
  ((wBoundIn.thenDo ((Boundary.composedRegion E X).first (BoundTail Cfg))).thenDo wBoundOut).congr
    (fun _ => rfl)

private abbrev TrimRest (Cfg Store : Type) :=
  (ℕ × ℕ × ℕ) × BlockStageWords × (List ℕ × ℕ) × BoundaryEnv × Cfg × Store

private noncomputable def wTrimPrep1 :
    VerifiedRegion (fun s : LoopState Cfg Store => (s.2.2.2.1.1, s)) :=
  let w := Wire.id (LoopState Cfg Store)
  let ellS := w.snd.snd.snd.fst.fst
  wired (ellS.pair w) (by lwires)

private noncomputable def wTrimPrep2 :
    VerifiedRegion (fun z : (ℕ × ℕ) × LoopState Cfg Store =>
      ((z.2.2.2.1, z.1, z.2.1.2.1),
       ((z.2.1.1, z.2.1.2.2, z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2) : TrimRest Cfg Store))) :=
  let w := Wire.id ((ℕ × ℕ) × LoopState Cfg Store)
  let snb := w.fst
  let s := w.snd
  let tin := s.snd.snd.fst.pair (snb.pair s.fst.snd.fst)
  let rest := s.fst.fst.pair (s.fst.snd.snd.pair (s.snd.fst.pair s.snd.snd.snd))
  wired (tin.pair rest) (by lwires)

private noncomputable def wTrimAfter :
    VerifiedRegion (fun z : Trim.TrimOutput × TrimRest Cfg Store =>
      ((z.1.2.1, ((z.2.1, z.1.2.2, z.2.2.1), z.2.2.2.1, z.1.1, z.2.2.2.2)) :
        Refined Cfg Store)) :=
  let w := Wire.id (Trim.TrimOutput × TrimRest Cfg Store)
  let t := w.fst
  let r := w.snd
  let cur := r.fst.pair (t.snd.snd.pair r.snd.fst)
  let st := cur.pair (r.snd.snd.fst.pair (t.fst.pair r.snd.snd.snd))
  wired (t.snd.fst.pair st) (by lwires)

private noncomputable def trimStepRegion :
    VerifiedRegion (fun s : LoopState Cfg Store =>
      let t := Trim.output (trimCallInput s)
      ((t.2.1, withPoint (withTrimStatic s t.1) t.2.2) : Refined Cfg Store)) :=
  ((((wTrimPrep1.thenDo (trimDepthRegion.first (LoopState Cfg Store))).thenDo wTrimPrep2).thenDo
    (Trim.region.first (TrimRest Cfg Store))).thenDo wTrimAfter).congr (fun _ => rfl)

private noncomputable def wDropFlag :
    VerifiedRegion (fun z : Refined Cfg Store => z.2) :=
  wired (Wire.id (Refined Cfg Store)).snd (by lwires)

private noncomputable def wDecIn :
    VerifiedRegion (fun z : Refined Cfg Store =>
      (z.2.1.1, (z.2.1.2, z.2.2))) :=
  let w := Wire.id (Refined Cfg Store)
  wired (w.snd.fst.fst.pair (w.snd.fst.snd.pair w.snd.snd)) (by lwires)

private noncomputable def wZeroArg {A : Type} [Layout A] [Formalgo.Code A ℕ] :
    VerifiedRegion (fun x : A => ((0 : ℕ), x)) :=
  wired ((Wire.zero A).pair (Wire.id A)) (by lwires)

private noncomputable def wAttachReply :
    VerifiedRegion (fun z : (ℕ × Exit.Reply × ℕ) × LoopState Cfg Store =>
      ((z.1.1, z.1.2.1, z.2) : LoopReply Cfg Store)) :=
  let w := Wire.id ((ℕ × Exit.Reply × ℕ) × LoopState Cfg Store)
  wired (w.fst.fst.pair (w.fst.snd.fst.pair w.snd)) (by lwires)

private noncomputable def wRebuildCur :
    VerifiedRegion (fun z : (ℕ × ℕ × ℕ) × (PointWords × BlockStageWords) ×
        ((List ℕ × ℕ) × TrimStatic × BoundaryEnv × Cfg × Store) =>
      (((z.1, z.2.1), z.2.2) : LoopState Cfg Store)) :=
  let w := Wire.id ((ℕ × ℕ × ℕ) × (PointWords × BlockStageWords) ×
    ((List ℕ × ℕ) × TrimStatic × BoundaryEnv × Cfg × Store))
  wired ((w.fst.pair w.snd.fst).pair w.snd.snd) (by lwires)

private noncomputable def afterRefineYes :
    VerifiedRegion (fun z : Refined Cfg Store =>
      ((0, Boundary.emptyReply, withLeft z.2 (z.2.1.1.2.2 - 1)) : LoopReply Cfg Store)) :=
  ((((wDecIn.thenDo (decLeftRegion.first _)).thenDo wRebuildCur).thenDo wZeroArg).thenDo
    (emptyReply0Region.first (LoopState Cfg Store))).thenDo wAttachReply |>.congr (fun _ => rfl)

private noncomputable def afterRefineNo :
    VerifiedRegion (fun z : Refined Cfg Store =>
      ((1, Boundary.emptyReply, z.2) : LoopReply Cfg Store)) :=
  ((wDropFlag.thenDo wZeroArg).thenDo
    (emptyReply1Region.first (LoopState Cfg Store))).thenDo wAttachReply |>.congr (fun _ => rfl)

private noncomputable def refineFlagProbe :
    CheckedProbe (fun z : Refined Cfg Store => z.1 = 1) :=
  compile_checked_probe(fun z : Refined Cfg Store => z.1 = 1)

private noncomputable def afterRefineRegion :
    VerifiedRegion (afterRefine (Cfg := Cfg) (Store := Store)) :=
  (VerifiedRegion.branch (fun z : Refined Cfg Store => z.1 = 1)
    refineFlagProbe afterRefineYes afterRefineNo).congr (fun _ => rfl)

private noncomputable def activeActionRegion (call : RefineCall Cfg Store)
    (p : VerifiedRegion call) : VerifiedRegion (activeReply call) :=
  let callBranch : VerifiedRegion (fun z : Refined Cfg Store => afterRefine (call z.2)) :=
    (wDropFlag.thenDo p).thenDo afterRefineRegion
  (trimStepRegion.thenDo
    (VerifiedRegion.branch (fun z : Refined Cfg Store => z.1 = 1)
      refineFlagProbe callBranch afterRefineNo)).congr (fun _ => rfl)

private noncomputable def leftZeroProbe :
    CheckedProbe (fun s : LoopState Cfg Store => s.1.1.2.2 = 0) :=
  compile_checked_probe(fun s : LoopState Cfg Store => s.1.1.2.2 = 0)

noncomputable def actionRegion (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    VerifiedRegion (action E call) :=
  (VerifiedRegion.branch (fun s : LoopState Cfg Store => s.1.1.2.2 = 0)
    leftZeroProbe (boundaryActionRegion E X) (activeActionRegion call p)).congr (fun _ => rfl)

omit [ClonePlan Cfg] [RawMetricPlan.Measure Cfg] [ClonePlan Store] [RawMetricPlan.Measure Store] in
private theorem actionRegion_cost (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) (s : LoopState Cfg Store) :
    (actionRegion E X call p).plan.cost s ≤ actionBound E X call p 40 s := by
  unfold actionRegion actionBound
  rw [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  by_cases h0 : s.1.1.2.2 = 0
  · rw [if_pos h0, if_pos h0]
    have hb := Boundary.composedRegion_cost E X (boundaryCallInput s)
    have hc : (boundaryActionRegion E X).plan.cost s =
        1 + (Boundary.composedRegion E X).plan.cost (boundaryCallInput s) + 1 := by
      simp only [boundaryActionRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, wBoundIn, wBoundOut, wired, VerifiedRegion.action_cost]
    rw [hc]
    change 1 + (1 + (Boundary.composedRegion E X).plan.cost (boundaryCallInput s) + 1) ≤ _
    change (Boundary.composedRegion E X).plan.cost (boundaryCallInput s) ≤
      (if s.1.1.1 = 0 then 0
       else X.plan.cost (s.2.2.2.2.2, Boundary.exitCallOf s.1 s.2.2.2.1) +
         ClonePlan.work s.2.2.2.1.2) +
        Boundary.overhead (boundaryCallInput s) at hb
    omega
  · rw [if_neg h0, if_neg h0]
    have ht := Trim.region_cost (trimCallInput s)
    set t := Trim.output (trimCallInput s)
    set s' := withPoint (withTrimStatic s t.1) t.2.2
    have htr : trimStepRegion.plan.cost s =
        1 + 1 + 1 + Trim.region.plan.cost (trimCallInput s) + 1 := by
      simp only [trimStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, wTrimPrep1, wTrimPrep2, wTrimAfter, wired,
        trimDepthRegion, VerifiedRegion.action_cost]
      rfl
    have hact : (activeActionRegion call p).plan.cost s =
        trimStepRegion.plan.cost s +
          (1 + if t.2.1 = 1 then
            (1 + p.plan.cost s' +
              (1 + if (call s').1 = 1 then 15 else 13))
          else 13) := by
      simp only [activeActionRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.branch_cost, afterRefineRegion, afterRefineYes, afterRefineNo,
        VerifiedRegion.first_cost, wDropFlag, wDecIn, wRebuildCur, wZeroArg, wAttachReply,
        wired, decLeftRegion, emptyReply0Region, emptyReply1Region,
        VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost]
      rfl
    rw [hact, htr]
    dsimp only [s']
    split_ifs <;> omega

/-! #### 2. Copy, measure, choose, start, terminal regions for `GuardedCountdown` -/

private noncomputable def wSplitReply :
    VerifiedRegion (fun r : LoopReply Cfg Store => (loopConcrete r, r.2.2.2.2.2.2)) :=
  let w := Wire.id (LoopReply Cfg Store)
  let st := w.snd.snd
  let conc := w.fst.pair (w.snd.fst.pair (st.fst.pair (st.snd.fst.pair
    (st.snd.snd.fst.pair st.snd.snd.snd.fst))))
  wired (conc.pair st.snd.snd.snd.snd) (by lwires)

private noncomputable def wJoinReply :
    VerifiedRegion (fun z : LoopConcrete × (Cfg × Store) =>
      ((z.1.1, z.1.2.1,
        (z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2, z.2)) : LoopReply Cfg Store)) :=
  let w := Wire.id (LoopConcrete × (Cfg × Store))
  let c := w.fst
  let e := w.snd
  let st := c.snd.snd.fst.pair (c.snd.snd.snd.fst.pair (c.snd.snd.snd.snd.fst.pair
    (c.snd.snd.snd.snd.snd.pair e)))
  wired (c.fst.pair (c.snd.fst.pair st)) (by lwires)

private noncomputable def wFrameCopyIn :
    VerifiedRegion (fun x : LoopFrame Cfg Store =>
      (loopConcrete x.2, x.2.2.2.2.2.2.2, x.1)) :=
  let w := Wire.id (LoopFrame Cfg Store)
  let r := w.snd
  let st := r.snd.snd
  let conc := r.fst.pair (r.snd.fst.pair (st.fst.pair (st.snd.fst.pair
    (st.snd.snd.fst.pair st.snd.snd.snd.fst))))
  wired (conc.pair (st.snd.snd.snd.snd.pair w.fst)) (by lwires)

private noncomputable def wFrameCopyMid :
    VerifiedRegion (fun z : (LoopConcrete × LoopConcrete) × (Cfg × Store) × (ℕ × ℕ × ℕ) =>
      (z.2.1, z.1, z.2.2)) :=
  let w := Wire.id ((LoopConcrete × LoopConcrete) × (Cfg × Store) × (ℕ × ℕ × ℕ))
  wired (w.snd.fst.pair (w.fst.pair w.snd.snd)) (by lwires)

private noncomputable def wFrameCopyOut :
    VerifiedRegion (fun z : ((Cfg × Store) × (Cfg × Store)) ×
        (LoopConcrete × LoopConcrete) × (ℕ × ℕ × ℕ) =>
      let r1 : LoopReply Cfg Store := (z.2.1.1.1, z.2.1.1.2.1,
        (z.2.1.1.2.2.1, z.2.1.1.2.2.2.1, z.2.1.1.2.2.2.2.1, z.2.1.1.2.2.2.2.2, z.1.1))
      let r2 : LoopReply Cfg Store := (z.2.1.2.1, z.2.1.2.2.1,
        (z.2.1.2.2.2.1, z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2.1, z.2.1.2.2.2.2.2.2, z.1.2))
      (r1, (z.2.2, r2))) :=
  let w := Wire.id (((Cfg × Store) × (Cfg × Store)) ×
    (LoopConcrete × LoopConcrete) × (ℕ × ℕ × ℕ))
  let e1 := w.fst.fst
  let e2 := w.fst.snd
  let c1 := w.snd.fst.fst
  let c2 := w.snd.fst.snd
  let hdr := w.snd.snd
  let r1 := c1.fst.pair (c1.snd.fst.pair (c1.snd.snd.fst.pair (c1.snd.snd.snd.fst.pair
    (c1.snd.snd.snd.snd.fst.pair (c1.snd.snd.snd.snd.snd.pair e1)))))
  let r2 := c2.fst.pair (c2.snd.fst.pair (c2.snd.snd.fst.pair (c2.snd.snd.snd.fst.pair
    (c2.snd.snd.snd.snd.fst.pair (c2.snd.snd.snd.snd.snd.pair e2)))))
  wired (r1.pair (hdr.pair r2)) (by lwires)

private noncomputable def copyRegion
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z))) :
    VerifiedRegion (fun x : LoopFrame Cfg Store => (x.2, x)) :=
  ((((wFrameCopyIn.thenDo (LoopConcrete.copyRegion.first _)).thenDo wFrameCopyMid).thenDo
    (copyExtra.first _)).thenDo wFrameCopyOut).congr (fun _ => rfl)

private noncomputable def wMeasMid1 :
    VerifiedRegion (fun z : (LoopConcrete × RawMetricPlan.Stats) × (Cfg × Store) =>
      (z.2, z.1)) :=
  let w := Wire.id ((LoopConcrete × RawMetricPlan.Stats) × (Cfg × Store))
  wired (w.snd.pair w.fst) (by lwires)

private noncomputable def wMeasMid2 :
    VerifiedRegion (fun z : ((Cfg × Store) × RawMetricPlan.Stats) ×
        (LoopConcrete × RawMetricPlan.Stats) =>
      ((z.2.2, z.1.2), (z.2.1, z.1.1))) :=
  let w := Wire.id (((Cfg × Store) × RawMetricPlan.Stats) ×
    (LoopConcrete × RawMetricPlan.Stats))
  wired ((w.snd.snd.pair w.fst.snd).pair (w.snd.fst.pair w.fst.fst)) (by lwires)

private noncomputable def wMeasOut :
    VerifiedRegion (fun z : RawMetricPlan.Stats × (LoopConcrete × (Cfg × Store)) =>
      ((z.2.1.1, z.2.1.2.1,
        (z.2.1.2.2.1, z.2.1.2.2.2.1, z.2.1.2.2.2.2.1, z.2.1.2.2.2.2.2, z.2.2)), z.1)) :=
  let w := Wire.id (RawMetricPlan.Stats × (LoopConcrete × (Cfg × Store)))
  let c := w.snd.fst
  let e := w.snd.snd
  let r := c.fst.pair (c.snd.fst.pair (c.snd.snd.fst.pair (c.snd.snd.snd.fst.pair
    (c.snd.snd.snd.snd.fst.pair (c.snd.snd.snd.snd.snd.pair e)))))
  wired (r.pair w.fst) (by lwires)

private noncomputable def measureRegion
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z))) :
    VerifiedRegion (fun r : LoopReply Cfg Store => (r, RawMetricPlan.measure r)) :=
  ((((((wSplitReply.thenDo (LoopConcrete.measureRegion.first _)).thenDo wMeasMid1).thenDo
      (measureExtra.first _)).thenDo wMeasMid2).thenDo
      (mergeStatsRegion.first _)).thenDo wMeasOut).congr
    (fun r => Prod.ext rfl (measure_loopReply_eq r).symm)

private abbrev ChooseIn (Cfg Store : Type) :=
  (RawMetricPlan.Stats × (ℕ × ℕ × ℕ)) × (LoopReply Cfg Store × LoopReply Cfg Store)

private noncomputable def wChoosePrep :
    VerifiedRegion (fun z : GuardedCountdown.Trial (LoopReply Cfg Store) =>
      (((z.1.2, z.2.1), (z.1.1, z.2.2)) : ChooseIn Cfg Store)) :=
  let w := Wire.id (GuardedCountdown.Trial (LoopReply Cfg Store))
  wired ((w.fst.snd.pair w.snd.fst).pair (w.fst.fst.pair w.snd.snd)) (by lwires)

private noncomputable def wChooseYes :
    VerifiedRegion (fun z : ChooseIn Cfg Store => (z.1.2, z.2.1)) :=
  let w := Wire.id (ChooseIn Cfg Store)
  wired (w.fst.snd.pair w.snd.fst) (by lwires)

private noncomputable def wChooseNo :
    VerifiedRegion (fun z : ChooseIn Cfg Store => (z.1.2, z.2.2)) :=
  let w := Wire.id (ChooseIn Cfg Store)
  wired (w.fst.snd.pair w.snd.snd) (by lwires)

private noncomputable def chooseProbe :
    CheckedProbe (fun z : ChooseIn Cfg Store => max z.1.1.1 z.1.1.2 ≤ z.1.2.2.1) :=
  compile_checked_probe(fun z : ChooseIn Cfg Store => max z.1.1.1 z.1.1.2 ≤ z.1.2.2.1)

private noncomputable def chooseRegion :
    VerifiedRegion (GuardedCountdown.finish (A := LoopReply Cfg Store)) :=
  (wChoosePrep.thenDo
    (VerifiedRegion.branch (fun z : ChooseIn Cfg Store => max z.1.1.1 z.1.1.2 ≤ z.1.2.2.1)
      chooseProbe
      (wChooseYes.thenDo (chooseHeaderYes.first (LoopReply Cfg Store)))
      (wChooseNo.thenDo (chooseHeaderNo.first (LoopReply Cfg Store))))).congr (fun z => by
        unfold GuardedCountdown.finish GuardedCountdown.trialOK GuardedCountdown.remaining
          GuardedCountdown.cap GuardedCountdown.aborted
        split_ifs <;> rfl)

private noncomputable def wStepPrep :
    VerifiedRegion (fun r : LoopReply Cfg Store => r.2.2) :=
  wired (Wire.id (LoopReply Cfg Store)).snd.snd (by lwires)

private noncomputable def stepRegion (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    VerifiedRegion (step E call) :=
  wStepPrep.thenDo (actionRegion E X call p)

private noncomputable def bodyRegion (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.next (step E call)) :=
  GuardedCountdown.verifiedBody (step E call)
    (stepRegion E X call p) (copyRegion copyExtra) (measureRegion measureExtra) chooseRegion

private noncomputable def guardProbe :
    CheckedProbe (Countdown.more (GuardedCountdown.remaining (A := LoopReply Cfg Store))
      (GuardedCountdown.flag (flag (Cfg := Cfg) (Store := Store)))) := by
  have h : Countdown.more (GuardedCountdown.remaining (A := LoopReply Cfg Store))
      (GuardedCountdown.flag (flag (Cfg := Cfg) (Store := Store))) =
      fun x : LoopFrame Cfg Store => 0 < x.1.1 ∧ (if x.1.2.2 = 0 then x.2.1 else 1) = 0 := by
    funext x; rfl
  rw [h]
  exact compile_checked_probe
    (fun x : LoopFrame Cfg Store => 0 < x.1.1 ∧ (if x.1.2.2 = 0 then x.2.1 else 1) = 0)

private noncomputable def guardRegion (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.output (step E call) flag) :=
  GuardedCountdown.verified (step E call) flag
    (bodyRegion E X copyExtra measureExtra call p) guardProbe

private noncomputable def wStartOut :
    VerifiedRegion (fun z : (((ℕ × ℕ × ℕ) × ℕ) × Exit.Reply) × LoopState Cfg Store =>
      ((z.1.1.1, z.1.1.2, z.1.2, z.2) : LoopFrame Cfg Store)) :=
  let w := Wire.id ((((ℕ × ℕ × ℕ) × ℕ) × Exit.Reply) × LoopState Cfg Store)
  wired (w.fst.fst.fst.pair (w.fst.fst.snd.pair (w.fst.snd.pair w.snd))) (by lwires)

private noncomputable def startRegion :
    VerifiedRegion (start (Cfg := Cfg) (Store := Store)) :=
  ((startHeaderRegion.first (LoopState Cfg Store)).thenDo wStartOut).congr (fun _ => rfl)

private noncomputable def termProbe :
    CheckedProbe (fun z : LoopFrame Cfg Store => z.1.2.2 = 0 ∧ z.2.1 = 2) :=
  compile_checked_probe(fun z : LoopFrame Cfg Store => z.1.2.2 = 0 ∧ z.2.1 = 2)

private noncomputable def wTermYes :
    VerifiedRegion (fun z : LoopFrame Cfg Store => (z.2.1, z.2.2.1, z.2.2.2.2.1.2)) :=
  let w := Wire.id (LoopFrame Cfg Store)
  wired (w.snd.fst.pair (w.snd.snd.fst.pair w.snd.snd.snd.snd.fst.snd)) (by lwires)

private noncomputable def wTermOff :
    VerifiedRegion (fun z : LoopFrame Cfg Store => z.2.2.2.2.1.2) :=
  let w := Wire.id (LoopFrame Cfg Store)
  wired w.snd.snd.snd.snd.fst.snd (by lwires)

private noncomputable def terminalRegion :
    VerifiedRegion (terminal (Cfg := Cfg) (Store := Store)) :=
  (VerifiedRegion.branch (fun z : LoopFrame Cfg Store => z.1.2.2 = 0 ∧ z.2.1 = 2)
    termProbe wTermYes (wTermOff.thenDo emptyReply1Region)).congr (fun z => by
      unfold terminal
      split_ifs with h
      · rw [h.2]
      · rfl)

noncomputable def region (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    VerifiedRegion (output E call) :=
  (startRegion.thenDo (guardRegion E X copyExtra measureExtra call p)).thenDo terminalRegion

/-! #### 3. All-path cost bound -/

omit [ClonePlan Cfg] [ClonePlan Store] in
private theorem bodyRegion_cost (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call)
    (k C : ℕ) (s : LoopState Cfg Store) :
    (bodyRegion E X copyExtra measureExtra call p).plan.cost
        ((k, C, 0), 0, Boundary.emptyReply, s) ≤
      stepBodyBound E X call p copyExtra measureExtra 40 s := by
  let r : LoopReply Cfg Store := (0, Boundary.emptyReply, s)
  let x : LoopFrame Cfg Store := ((k, C, 0), r)
  let y : LoopReply Cfg Store := action E call s
  have hact := actionRegion_cost E X call p s
  have hcopy : (copyRegion copyExtra).plan.cost x ≤
      1 + (ClonePlan.work (loopConcrete r) + 5) + 1 + copyExtra.plan.cost s.2.2.2.2 + 1 := by
    have hc := LoopConcrete.copyRegion_cost (loopConcrete r)
    have heq : (copyRegion copyExtra).plan.cost x =
        1 + LoopConcrete.copyRegion.plan.cost (loopConcrete r) + 1 +
          copyExtra.plan.cost s.2.2.2.2 + 1 := by
      simp only [copyRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, wFrameCopyIn, wFrameCopyMid, wFrameCopyOut,
        wired, VerifiedRegion.action_cost]
      rfl
    rw [heq]; omega
  have hmeas : (measureRegion measureExtra).plan.cost y ≤
      1 + (RawMetricPlan.work (loopConcrete y) + 15) + 1 +
        measureExtra.plan.cost y.2.2.2.2.2.2 + 1 + 1 + 1 := by
    have hm := LoopConcrete.measureRegion_cost (loopConcrete y)
    have heq : (measureRegion measureExtra).plan.cost y =
        1 + LoopConcrete.measureRegion.plan.cost (loopConcrete y) + 1 +
          measureExtra.plan.cost y.2.2.2.2.2.2 + 1 + 1 + 1 := by
      simp only [measureRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, mergeStatsRegion, LoopConcrete.mergeStatsRegion,
        wSplitReply, wMeasMid1, wMeasMid2, wMeasOut, wired, VerifiedRegion.action_cost]
    rw [heq]; omega
  have hchoose : ∀ z : GuardedCountdown.Trial (LoopReply Cfg Store),
      chooseRegion.plan.cost z = 4 := by
    intro z
    simp only [chooseRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.branch_cost, VerifiedRegion.first_cost, wChoosePrep, wChooseYes, wChooseNo,
      chooseHeaderYes, chooseHeaderNo, wired, VerifiedRegion.action_cost, ite_self]
  have hstep : (stepRegion E X call p).plan.cost r = 1 + (actionRegion E X call p).plan.cost s := by
    simp only [stepRegion, VerifiedRegion.thenDo_cost, wStepPrep, wired, VerifiedRegion.action_cost]
    rfl
  have hbody : (bodyRegion E X copyExtra measureExtra call p).plan.cost x =
      (copyRegion copyExtra).plan.cost x + (stepRegion E X call p).plan.cost r +
        (measureRegion measureExtra).plan.cost y +
        chooseRegion.plan.cost ((y, RawMetricPlan.measure y), x) := by
    simp only [bodyRegion, GuardedCountdown.verifiedBody, VerifiedRegion.congr_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
    rfl
  change (bodyRegion E X copyExtra measureExtra call p).plan.cost x ≤ _
  rw [hbody, hstep, hchoose]
  unfold stepBodyBound
  dsimp only [r, y] at hact hcopy hmeas ⊢
  omega

omit [Layout Cfg] [Formalgo.Code Cfg ℕ] [Loader Cfg] [Layout.MetricBound Cfg]
  [ClonePlan Cfg] [RawMetricPlan.Measure Cfg] [Loader Store] [Layout.MetricBound Store]
  [ClonePlan Store] [RawMetricPlan.Measure Store] in
private theorem action_reply_of_cont (E : Evaluator Store) (call : RefineCall Cfg Store)
    (s : LoopState Cfg Store) (hc : (action E call s).1 = 0) :
    (action E call s).2.1 = Boundary.emptyReply := by
  unfold action at hc ⊢
  by_cases h0 : s.1.1.2.2 = 0
  · rw [if_pos h0] at hc ⊢
    unfold boundaryReply Boundary.output at hc ⊢
    dsimp only at hc ⊢
    split_ifs at hc ⊢ <;> rfl
  · rw [if_neg h0] at hc ⊢
    unfold activeReply at hc ⊢
    dsimp only at hc ⊢
    split_ifs at hc ⊢ with ht
    · unfold afterRefine at hc ⊢
      split_ifs at hc ⊢
      rfl

omit [Layout Cfg] [Loader Cfg] [Layout.MetricBound Cfg] [ClonePlan Cfg]
  [RawMetricPlan.Measure Cfg] [Loader Store] [Layout.MetricBound Store] [ClonePlan Store]
  [RawMetricPlan.Measure Store] in
private theorem charge_stopped (E : Evaluator Store) (call : RefineCall Cfg Store)
    (price : LoopFrame Cfg Store → ℕ) (k : ℕ) (z : LoopFrame Cfg Store)
    (h : GuardedCountdown.flag flag z ≠ 0) :
    Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
      price k z = 1 := by
  cases k <;> simp [Countdown.charge, h]

omit [ClonePlan Cfg] [ClonePlan Store] in
private theorem charge_allPaths (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call)
    (Inv : LoopState Cfg Store → Prop) (B C : ℕ)
    (hPres : ∀ s, Inv s → (action E call s).1 = 0 → Inv (action E call s).2.2)
    (hBound : ∀ s, Inv s → stepBodyBound E X call p copyExtra measureExtra 40 s ≤ B) :
    ∀ (k : ℕ) (s : LoopState Cfg Store), Inv s →
      Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
        (bodyRegion E X copyExtra measureExtra call p).plan.cost
        k ((k, C, 0), 0, Boundary.emptyReply, s) ≤ k * (B + 2) + 1 := by
  intro k
  induction k with
  | zero =>
    intro s _
    simp [Countdown.charge]
  | succ k ih =>
    intro s hs
    let x : LoopFrame Cfg Store := ((k + 1, C, 0), 0, Boundary.emptyReply, s)
    have hfl : GuardedCountdown.flag flag x = 0 := rfl
    change Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
      (bodyRegion E X copyExtra measureExtra call p).plan.cost (k + 1) x ≤ _
    rw [Countdown.charge, if_pos hfl]
    have hbp : (bodyRegion E X copyExtra measureExtra call p).plan.cost x ≤ B :=
      (bodyRegion_cost E X copyExtra measureExtra call p (k + 1) C s).trans (hBound s hs)
    by_cases hacc : GuardedCountdown.accepted (step E call) x
    · have hnext : GuardedCountdown.next (step E call) x = ((k, C, 0), action E call s) := by
        unfold GuardedCountdown.next
        rw [if_pos hacc]
        rfl
      rw [hnext]
      let y := action E call s
      change (bodyRegion E X copyExtra measureExtra call p).plan.cost x + 2 +
        Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
          (bodyRegion E X copyExtra measureExtra call p).plan.cost k ((k, C, 0), y) ≤ _
      by_cases hy : y.1 = 0
      · have hrep := action_reply_of_cont E call s hy
        have hinv := hPres s hs hy
        have hyeq : y = (0, Boundary.emptyReply, y.2.2) :=
          Prod.ext hy (Prod.ext hrep rfl)
        rw [hyeq]
        have hrest := ih y.2.2 hinv
        rw [Nat.succ_mul]
        omega
      · have hstop : GuardedCountdown.flag flag ((k, C, 0), y) ≠ 0 := hy
        rw [charge_stopped E call _ k _ hstop, Nat.succ_mul]
        omega
    · have hnext : GuardedCountdown.next (step E call) x =
          ((k, C, 1), 0, Boundary.emptyReply, s) := by
        unfold GuardedCountdown.next
        rw [if_neg hacc]
        rfl
      rw [hnext]
      have hstop : GuardedCountdown.flag flag ((k, C, 1), 0, Boundary.emptyReply, s) ≠ 0 := by
        change (1 : ℕ) ≠ 0; decide
      rw [charge_stopped E call _ k _ hstop, Nat.succ_mul]
      omega

theorem stageLoop_region (E : Evaluator Store)
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    ∃ (R : VerifiedRegion (output E call))
      (X : VerifiedRegion (Exit.exitRun E)) (A C_step : ℕ),
      (∀ (I : BlockInstance) (d : Problem I) (F : Eval.Family) (V : Exit.BlockView I F)
        (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (x : Exit.Call),
        Exit.Ready d E F V κ W₀ T H store x → X.plan.cost (store, x) ≤ Exit.exitWork A T x) ∧
      ∀ (Inv : LoopState Cfg Store → Prop) (B : ℕ) (x : LoopInput Cfg Store),
        Inv x.2 →
        (∀ s, Inv s → (action E call s).1 = 0 → Inv (action E call s).2.2) →
        (∀ s, Inv s → stepBodyBound E X call p copyExtra measureExtra C_step s ≤ B) →
        R.plan.cost x ≤ x.1.1 * (B + 2) + C_step := by
  obtain ⟨X, A, hX⟩ := Exit.exit_region E
  refine ⟨region E X copyExtra measureExtra call p, X, A, 40, hX, ?_⟩
  intro Inv B x hx hPres hBound
  have hch := charge_allPaths E X copyExtra measureExtra call p Inv B x.1.2 hPres hBound
    x.1.1 x.2 hx
  have hst : startRegion.plan.cost x = 11 := by
    simp only [startRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, startHeaderRegion, wStartOut, wired,
      VerifiedRegion.ofBound_cost, VerifiedRegion.action_cost]
  have htm : ∀ z : LoopFrame Cfg Store, terminalRegion.plan.cost z ≤ 12 := by
    intro z
    simp only [terminalRegion, VerifiedRegion.congr_cost, VerifiedRegion.branch_cost,
      VerifiedRegion.thenDo_cost, wTermYes, wTermOff, emptyReply1Region, wired,
      VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost]
    split_ifs <;> omega
  have htot : (region E X copyExtra measureExtra call p).plan.cost x =
      startRegion.plan.cost x +
        Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
          (bodyRegion E X copyExtra measureExtra call p).plan.cost x.1.1 (start x) +
        terminalRegion.plan.cost (GuardedCountdown.output (step E call) flag (start x)) := by
    simp only [region, VerifiedRegion.thenDo_cost]
    rfl
  rw [htot, hst]
  have ht := htm (GuardedCountdown.output (step E call) flag (start x))
  change 11 + Countdown.charge (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
    (bodyRegion E X copyExtra measureExtra call p).plan.cost
    x.1.1 ((x.1.1, x.1.2, 0), 0, Boundary.emptyReply, x.2) + _ ≤ _
  omega

end Poly

end BlockFlow.Word.StageRegion.Impl.Loop
