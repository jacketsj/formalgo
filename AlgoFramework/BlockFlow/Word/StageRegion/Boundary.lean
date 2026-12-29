import BlockFlow.Word.Exit
import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.StageWords.Penalty
import BlockFlow.Impl.Finite.StageWords.Double
import Engine.FlagRetryAdapter.Wire
import Engine.ClonePlan
import Engine.Tabulate
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-! Compiled completed-stage boundary `VerifiedRegion` calling frozen `Word/Exit.exit_region`
(WP2c Phase B). -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.StageRegion.Impl.Boundary

open Engine Engine.Library Engine.FixedGrid Engine.FlagRetry.Glue
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Ipm.Nonlinear BlockFlow.Word BlockFlow.Word.Eval

abbrev BlockStageWords :=
  FractionWords × List FractionWords × List FractionWords × List FractionWords
abbrev BlockCursorWords := (ℕ × ℕ × ℕ) × PointWords × BlockStageWords
abbrev BoundaryEnv := (ℕ × ℕ) × Exit.Static × Exit.Params
abbrev BoundaryInput (Store : Type) := BlockCursorWords × BoundaryEnv × Store
abbrev BoundaryResult (Store : Type) :=
  ℕ × BlockCursorWords × Exit.Reply × BoundaryEnv × Store

def emptyReply : Exit.Reply := (0, [], [], 0)

def penaltyCursor (ell : ℕ) (c : BlockCursorWords) : BlockCursorWords :=
  let k := c.1.2.1
  let tag := if k < 8 * ell then 0 else 1
  let j := if k < 8 * ell then k + 1 else 0
  ((tag, j, 169 * ell), c.2.1,
    (c.2.2.1,
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.1),
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.2.1),
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.2.2)))

def doubleCursor (ell : ℕ) (c : BlockCursorWords) : BlockCursorWords :=
  ((1, c.1.2.1 + 1, 169 * ell),
   (c.2.1.1, StageWords.Double.priceOutput c.2.1.2),
   ((2 * c.2.2.1.1, c.2.2.1.2), c.2.2.2))

def exitCallOf (c : BlockCursorWords) (env : BoundaryEnv) : Exit.Call :=
  let n := env.2.1.1.1
  let m := env.2.1.1.2.1
  let flowSlice := (List.range m).map (Coordinates.read c.2.1.1)
  let slackSlice := (List.range m).map fun i => Coordinates.read c.2.1.1 (m + i)
  let yBalSlice := (List.range n).map (Coordinates.read c.2.1.2)
  (env.2.1, env.2.2, (env.1.2, c.2.2.1.1, c.2.2.1.2, 0), (flowSlice, slackSlice, yBalSlice))

def output {Store : Type} [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (x : BoundaryInput Store) : BoundaryResult Store :=
  if x.1.1.1 = 0 then
    (0, penaltyCursor x.2.1.1.1 x.1, emptyReply, x.2.1, x.2.2)
  else
    let res := Exit.exitRun E (x.2.2, exitCallOf x.1 x.2.1)
    let y := res.2
    if Exit.flag y = 1 then
      (2, x.1, y, x.2.1, res.1)
    else if x.1.1.2.1 < 12 * x.2.1.1.1 then
      (0, doubleCursor x.2.1.1.1 x.1, emptyReply, x.2.1, res.1)
    else
      (1, x.1, emptyReply, x.2.1, res.1)

def overhead {Store : Type} (x : BoundaryInput Store) : ℕ :=
  6 * x.2.1.2.1.1.2.1 + 3 * x.2.1.2.1.1.1 +
    3 * x.1.2.1.2.length +
    3 * (x.1.2.2.2.1.length + x.1.2.2.2.2.1.length + x.1.2.2.2.2.2.length) + 200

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

local macro "bwires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Wire.zero, count_pair, count_nat, count_list, count_rows, List.range_eq_range',
      take_range'_min, List.drop_range', List.take_append, List.drop_append,
      List.length_range', take_left_range, drop_left_range, Nat.add_zero, Nat.zero_add,
      List.append_nil, List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

/-! ### Empty `Exit.Reply` allocator -/

def emptyPartsPlan (A : Type) : Algorithm (fun x : A => (x, ([] : List Parts))) :=
  (Algorithm.fillRows (fun _ : A => 0) (fun _ _ => ((0, 0) : Parts))).congr (fun _ => rfl)

theorem emptyPartsPlan_cost (A : Type) (x : A) : (emptyPartsPlan A).cost x = 4 := rfl

def emptyReplyPlan (A : Type) : Algorithm (fun x : A => (x, emptyReply)) :=
  ((emptyPartsPlan A).thenDo (emptyPartsPlan (A × List Parts))).map
    fun z => (z.1.1, (0, z.1.2, z.2, 0))

theorem emptyReplyPlan_cost (A : Type) (x : A) : (emptyReplyPlan A).cost x = 9 := rfl

/-! ### Concrete penalty subregion (no `Store`) -/

abbrev PenIn := BlockCursorWords × BoundaryEnv
abbrev PenOut := ℕ × BlockCursorWords × Exit.Reply × BoundaryEnv

def penOut (z : PenIn) : PenOut :=
  (0, penaltyCursor z.2.1.1 z.1, emptyReply, z.2)

abbrev PenTail := ℕ × ℕ × PointWords × FractionWords × BoundaryEnv
abbrev PenS1 := List FractionWords × StageWords.Penalty.BatchInput ×
  StageWords.Penalty.BatchInput × PenTail
abbrev PenS2 := List FractionWords × List FractionWords ×
  StageWords.Penalty.BatchInput × PenTail
abbrev PenS3 := List FractionWords × List FractionWords × List FractionWords × PenTail

def penPlan : Algorithm penOut :=
  let frame := Algorithm.act fun z : PenIn =>
      let k := z.1.1.2.1
      let ell := z.2.1.1
      (((k, ell), z.1.2.2.2.1), ((k, ell), z.1.2.2.2.2.1), ((k, ell), z.1.2.2.2.2.2),
        (k, ell, z.1.2.1, z.1.2.2.1, z.2))
  let p1 := StageWords.Penalty.batchPlan.first
    (StageWords.Penalty.BatchInput × StageWords.Penalty.BatchInput × PenTail)
  let p2 := (StageWords.Penalty.batchPlan.first
    (List FractionWords × StageWords.Penalty.BatchInput × PenTail)).prepare
    fun s : PenS1 => (s.2.1, s.1, s.2.2)
  let p3 := (StageWords.Penalty.batchPlan.first
    (List FractionWords × List FractionWords × PenTail)).prepare
    fun s : PenS2 => (s.2.2.1, s.1, s.2.1, s.2.2.2)
  let build : Algorithm (fun z : PenIn => (penaltyCursor z.2.1.1 z.1, z.2)) :=
    (((frame.thenDo p1).thenDo p2).thenDo p3).map fun s : PenS3 =>
      let k := s.2.2.2.1
      let ell := s.2.2.2.2.1
      let tag := if k < 8 * ell then 0 else 1
      let j := if k < 8 * ell then k + 1 else 0
      (((tag, j, 169 * ell), s.2.2.2.2.2.1, (s.2.2.2.2.2.2.1, s.2.2.1, s.2.1, s.1)),
        s.2.2.2.2.2.2.2)
  (build.thenDo (emptyReplyPlan (BlockCursorWords × BoundaryEnv))).map
    fun y => (0, y.1.1, y.2, y.1.2)

def penFee (z : PenIn) : ℕ :=
  3 * (z.1.2.2.2.1.length + z.1.2.2.2.2.1.length + z.1.2.2.2.2.2.length) + 30

theorem penPlan_cost (z : PenIn) : penPlan.cost z ≤ penFee z := by
  change (1 + StageWords.Penalty.batchPlan.cost ((z.1.1.2.1, z.2.1.1), z.1.2.2.2.1) +
    (1 + StageWords.Penalty.batchPlan.cost ((z.1.1.2.1, z.2.1.1), z.1.2.2.2.2.1)) +
    (1 + StageWords.Penalty.batchPlan.cost ((z.1.1.2.1, z.2.1.1), z.1.2.2.2.2.2)) + 1) +
    (emptyReplyPlan (BlockCursorWords × BoundaryEnv)).cost (penaltyCursor z.2.1.1 z.1, z.2) + 1 ≤ _
  rw [StageWords.Penalty.batchPlan_cost, StageWords.Penalty.batchPlan_cost,
    StageWords.Penalty.batchPlan_cost, emptyReplyPlan_cost]
  unfold penFee
  dsimp only
  omega

private local instance : Growth penFee := by
  unfold penFee; infer_instance

set_option maxHeartbeats 12000000 in
-- Compiling the three-array penalty halve/drop region into a mobile region.
set_option synthInstance.maxHeartbeats 3000000 in
noncomputable def penCode := compile_moving_region(penPlan.kernel)

noncomputable def penRegion : VerifiedRegion penOut :=
  VerifiedRegion.ofBound penPlan penCode penFee penPlan_cost

/-! ### Concrete objective preparation subregion (clone `Exit.Static × Exit.Params` + 3 slices) -/

def objPrepOut (z : PenIn) : Exit.Call × PenIn := (exitCallOf z.1 z.2, z)

abbrev CloneFrame := (Exit.Static × Exit.Params) × PenIn
abbrev FlowF := CloneFrame × List ℕ
abbrev SlackF := FlowF × List ℕ

def cloneStaticPlan : Algorithm (fun z : PenIn => ((z.2.2, z) : CloneFrame)) :=
  ((ClonePlan.plan (Exit.Static × Exit.Params)).first (BlockCursorWords × (ℕ × ℕ))).prepare
    (fun z : PenIn => (z.2.2, z.1, z.2.1)) |>.map
    fun y => (y.1.1, (y.2.1, (y.2.2, y.1.2)))

def flowSlicePlan : Algorithm (fun y : CloneFrame =>
    (y, (List.range y.2.2.2.1.1.2.1).map (Coordinates.read y.2.1.2.1.1))) :=
  Algorithm.fillRows (fun y : CloneFrame => y.2.2.2.1.1.2.1)
    (fun y i => Coordinates.read y.2.1.2.1.1 i)

def slackSlicePlan : Algorithm (fun y : FlowF =>
    (y, (List.range y.1.2.2.2.1.1.2.1).map fun i =>
      Coordinates.read y.1.2.1.2.1.1 (y.1.2.2.2.1.1.2.1 + i))) :=
  Algorithm.fillRows (fun y : FlowF => y.1.2.2.2.1.1.2.1)
    (fun y i => Coordinates.read y.1.2.1.2.1.1 (y.1.2.2.2.1.1.2.1 + i))

def yBalSlicePlan : Algorithm (fun y : SlackF =>
    (y, (List.range y.1.1.2.2.2.1.1.1).map (Coordinates.read y.1.1.2.1.2.1.2))) :=
  Algorithm.fillRows (fun y : SlackF => y.1.1.2.2.2.1.1.1)
    (fun y i => Coordinates.read y.1.1.2.1.2.1.2 i)

def objPrepPlan : Algorithm objPrepOut :=
  (((cloneStaticPlan.thenDo flowSlicePlan).thenDo slackSlicePlan).thenDo yBalSlicePlan).map
    fun y : SlackF × List Parts =>
      let z := y.1.1.1.2
      let cl := y.1.1.1.1
      ((cl.1, cl.2, (z.2.1.2, z.1.2.2.1.1, z.1.2.2.1.2, 0), (y.1.1.2, y.1.2, y.2)), z)

def objPrepFee (z : PenIn) : ℕ :=
  ClonePlan.work z.2.2 + 6 * z.2.2.1.1.2.1 + 3 * z.2.2.1.1.1 + 16

theorem objPrepPlan_cost (z : PenIn) : objPrepPlan.cost z ≤ objPrepFee z := by
  change (1 + ClonePlan.work z.2.2 + 1) +
    ((z.2.2.1.1.2.1 + 1) + (2 * z.2.2.1.1.2.1 + 3)) +
    ((z.2.2.1.1.2.1 + 1) + (2 * z.2.2.1.1.2.1 + 3)) +
    ((z.2.2.1.1.1 + 1) + (2 * z.2.2.1.1.1 + 3)) + 1 ≤ _
  unfold objPrepFee
  omega

private local instance : Growth objPrepFee := by
  letI : Growth (fun z : PenIn => ClonePlan.work z.2.2) :=
    Growth.comp (ClonePlan.work (A := Exit.Static × Exit.Params)) (fun z : PenIn => z.2.2)
      (fun z => Growth.MetricPath.le (u := fun w : PenIn => w.2.2) z)
  unfold objPrepFee; infer_instance

set_option maxHeartbeats 12000000 in
-- Compiling static Exit clone and three point slices into a mobile region.
set_option synthInstance.maxHeartbeats 3000000 in
noncomputable def objPrepCode := compile_moving_region(objPrepPlan.kernel)

noncomputable def objPrepRegion : VerifiedRegion objPrepOut :=
  VerifiedRegion.ofBound objPrepPlan objPrepCode objPrepFee objPrepPlan_cost

/-! ### Concrete objective reply subregion (accept / double / cap-exhausted) -/

abbrev ReplyIn := Exit.Reply × PenIn

def replyOut (w : ReplyIn) : PenOut :=
  if Exit.flag w.1 = 1 then
    (2, w.2.1, w.1, w.2.2)
  else if w.2.1.1.2.1 < 12 * w.2.2.1.1 then
    (0, doubleCursor w.2.2.1.1 w.2.1, emptyReply, w.2.2)
  else
    (1, w.2.1, emptyReply, w.2.2)

def doubleBranchPlan : Algorithm (fun w : ReplyIn =>
    (0, doubleCursor w.2.2.1.1 w.2.1, emptyReply, w.2.2)) :=
  let dp : Algorithm (fun w : ReplyIn => (doubleCursor w.2.2.1.1 w.2.1, w.2.2)) :=
    ((StageWords.Double.pricePlan.first
      (ℕ × ℕ × List ℕ × BlockStageWords × BoundaryEnv)).prepare
      fun w : ReplyIn =>
        (w.2.1.2.1.2, (w.2.2.1.1, w.2.1.1.2.1, w.2.1.2.1.1, w.2.1.2.2, w.2.2))).map
      fun y =>
        (((1, y.2.2.1 + 1, 169 * y.2.1), (y.2.2.2.1, y.1),
          ((2 * y.2.2.2.2.1.1.1, y.2.2.2.2.1.1.2), y.2.2.2.2.1.2)),
         y.2.2.2.2.2)
  (dp.thenDo (emptyReplyPlan (BlockCursorWords × BoundaryEnv))).map
    fun y => (0, y.1.1, y.2, y.1.2)

def capBranchPlan : Algorithm (fun w : ReplyIn => (1, w.2.1, emptyReply, w.2.2)) :=
  (emptyReplyPlan ReplyIn).map fun y => (1, y.1.2.1, y.2, y.1.2.2)

def retryOrCapPlan : Algorithm (fun w : ReplyIn =>
    if w.2.1.1.2.1 < 12 * w.2.2.1.1 then
      (0, doubleCursor w.2.2.1.1 w.2.1, emptyReply, w.2.2)
    else
      (1, w.2.1, emptyReply, w.2.2)) :=
  Algorithm.branch (fun w : ReplyIn => w.2.1.1.2.1 < 12 * w.2.2.1.1)
    doubleBranchPlan capBranchPlan

def replyPlan : Algorithm replyOut :=
  Algorithm.branch (fun w : ReplyIn => Exit.flag w.1 = 1)
    (Algorithm.act fun w : ReplyIn => (2, w.2.1, w.1, w.2.2))
    retryOrCapPlan

def replyFee (w : ReplyIn) : ℕ := 3 * w.2.1.2.1.2.length + 22

theorem replyPlan_cost (w : ReplyIn) : replyPlan.cost w ≤ replyFee w := by
  change 1 + max 1
    (1 + max ((1 + StageWords.Double.pricePlan.cost w.2.1.2.1.2 + 1) +
      (emptyReplyPlan (BlockCursorWords × BoundaryEnv)).cost
        (doubleCursor w.2.2.1.1 w.2.1, w.2.2) + 1)
      ((emptyReplyPlan ReplyIn).cost w + 1)) ≤ _
  rw [StageWords.Double.pricePlan_cost, emptyReplyPlan_cost, emptyReplyPlan_cost]
  unfold replyFee
  omega

private local instance : Growth replyFee := by
  unfold replyFee; infer_instance

set_option maxHeartbeats 12000000 in
-- Compiling objective reply dispatch and price/tau doubling into a mobile region.
set_option synthInstance.maxHeartbeats 3000000 in
noncomputable def replyCode := compile_moving_region(replyPlan.kernel)

noncomputable def replyRegion : VerifiedRegion replyOut :=
  VerifiedRegion.ofBound replyPlan replyCode replyFee replyPlan_cost

/-! ### Polymorphic assembly around `Store` and `Exit.exit_region` -/

section Poly

variable {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [Layout.MetricBound Store]

private noncomputable def phaseProbe : CheckedProbe (fun x : BoundaryInput Store => x.1.1.1 = 0) :=
  compile_checked_probe(fun x : BoundaryInput Store => x.1.1.1 = 0)

private noncomputable def wireIn :
    VerifiedRegion (fun x : BoundaryInput Store => ((x.1, x.2.1), x.2.2)) :=
  let w := Wire.id (BoundaryInput Store)
  wired ((w.fst.pair w.snd.fst).pair w.snd.snd) (by bwires)

private noncomputable def wireOut :
    VerifiedRegion (fun z : PenOut × Store =>
      (z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2, z.2)) :=
  let w := Wire.id (PenOut × Store)
  wired (w.fst.fst.pair (w.fst.snd.fst.pair (w.fst.snd.snd.fst.pair
    (w.fst.snd.snd.snd.pair w.snd)))) (by bwires)

private noncomputable def wireToExit :
    VerifiedRegion (fun z : (Exit.Call × PenIn) × Store => ((z.2, z.1.1), z.1.2)) :=
  let w := Wire.id ((Exit.Call × PenIn) × Store)
  wired ((w.snd.pair w.fst.fst).pair w.fst.snd) (by bwires)

private noncomputable def wireFromExit :
    VerifiedRegion (fun z : (Store × Exit.Reply) × PenIn => ((z.1.2, z.2), z.1.1)) :=
  let w := Wire.id ((Store × Exit.Reply) × PenIn)
  wired ((w.fst.snd.pair w.snd).pair w.fst.fst) (by bwires)

noncomputable def penaltyBranch : VerifiedRegion (fun x : BoundaryInput Store =>
    (0, penaltyCursor x.2.1.1.1 x.1, emptyReply, x.2.1, x.2.2)) :=
  ((wireIn.thenDo (penRegion.first Store)).thenDo wireOut).congr (fun _ => rfl)

noncomputable def objectiveBranch (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E)) :
    VerifiedRegion (fun x : BoundaryInput Store =>
      let res := Exit.exitRun E (x.2.2, exitCallOf x.1 x.2.1)
      let y := res.2
      if Exit.flag y = 1 then (2, x.1, y, x.2.1, res.1)
      else if x.1.1.2.1 < 12 * x.2.1.1.1 then
        (0, doubleCursor x.2.1.1.1 x.1, emptyReply, x.2.1, res.1)
      else (1, x.1, emptyReply, x.2.1, res.1)) :=
  ((((((wireIn.thenDo (objPrepRegion.first Store)).thenDo wireToExit).thenDo
      (X.first PenIn)).thenDo wireFromExit).thenDo
      (replyRegion.first Store)).thenDo wireOut).congr (fun x => by
        unfold objPrepOut replyOut
        dsimp only
        split_ifs <;> rfl)

noncomputable def composedRegion (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E)) :
    VerifiedRegion (output E) :=
  (VerifiedRegion.branch (fun x : BoundaryInput Store => x.1.1.1 = 0)
    phaseProbe penaltyBranch (objectiveBranch E X)).congr (fun _ => rfl)

theorem composedRegion_cost (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (x : BoundaryInput Store) :
    (composedRegion E X).plan.cost x ≤
      (if x.1.1.1 = 0 then 0
       else X.plan.cost (x.2.2, exitCallOf x.1 x.2.1) + ClonePlan.work x.2.1.2) +
      overhead x := by
  have hcost : (composedRegion E X).plan.cost x =
      1 + (if x.1.1.1 = 0 then
          1 + penFee (x.1, x.2.1) + 1
        else
          1 + objPrepFee (x.1, x.2.1) + 1 +
            X.plan.cost (x.2.2, exitCallOf x.1 x.2.1) + 1 +
            replyFee ((Exit.exitRun E (x.2.2, exitCallOf x.1 x.2.1)).2, (x.1, x.2.1)) + 1) := by
    simp only [composedRegion, penaltyBranch, objectiveBranch,
      VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, penRegion, objPrepRegion, replyRegion,
      wireIn, wireOut, wireToExit, wireFromExit, wired,
      VerifiedRegion.ofBound_cost, VerifiedRegion.action_cost, objPrepOut]
  rw [hcost]
  unfold penFee objPrepFee replyFee overhead
  dsimp only
  split_ifs <;> omega

theorem boundary_region (E : Evaluator Store) :
    ∃ (R : VerifiedRegion (output E))
      (X : VerifiedRegion (Exit.exitRun E)) (A : ℕ),
      (∀ (I : BlockInstance) (d : Problem I) (F : Eval.Family) (V : Exit.BlockView I F)
        (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (x : Exit.Call),
        Exit.Ready d E F V κ W₀ T H store x → X.plan.cost (store, x) ≤ Exit.exitWork A T x) ∧
      ∀ x : BoundaryInput Store,
        R.plan.cost x ≤
          (if x.1.1.1 = 0 then 0
           else X.plan.cost (x.2.2, exitCallOf x.1 x.2.1) + ClonePlan.work x.2.1.2) +
          overhead x := by
  obtain ⟨X, A, hX⟩ := Exit.exit_region E
  exact ⟨composedRegion E X, X, A, hX, composedRegion_cost E X⟩

end Poly

end BlockFlow.Word.StageRegion.Impl.Boundary
