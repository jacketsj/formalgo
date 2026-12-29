import BlockFlow.Word.Program.Startup.ExitBuild
import BlockFlow.Word.Exit
import Engine.FixedGridFloor
import Engine.FlagRetryAdapter.Wire
import MachineKit.VerifiedRegionWork

/-! # Stage 2 `wideCheckPrep`: compiled region, unconditional readiness, idempotence, and soundness

Builds `wideCheckPrepImpl` sharing `exitStaticBuild` and `exitParamsFromBP` verbatim with Stage 1,
compiles it to a polymorphic `VerifiedRegion` over arbitrary `Store`, and proves:
- `wideCheckPrep_ready_aux` (unconditional `Exit.Ready` on arbitrary `(flowOut, priceW)`),
- `wideCheckPrep_idempotent_aux` (exact bit-for-bit idempotence on any accepting Stage 1 reply),
- `stage2_sound_aux` (unconditional `AcceptsDual` via `Exit.exit_sound` + `restoreWith_certified`). -/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.CheckPrep

open Engine Engine.Library Engine.FixedGrid Engine.FlagRetry.Glue MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program
open BlockFlow.Word.Program.StartupImpl.Collapse
open BlockFlow.Word.Program.StartupImpl.Tables
open BlockFlow.Word.Program.StartupImpl.ExitBuild

/-! ## 1. Concrete `checkPrepCall` and polymorphic `wideCheckPrepImpl` -/

abbrev CheckPrepIn := ParsedCore × WideSeeds × List Parts × List Parts

def checkPrepCall (z : CheckPrepIn) : Exit.Call :=
  let x := z.1
  let w := z.2.1
  let flowOut := z.2.2.1
  let priceW := z.2.2.2
  let bp := bPowers w.B
  let B120 := bp.2.2.1
  let colRes := collapseRun (rawGraph x)
  let k := colRes.1
  let col := colRes.2
  let jEdges := joinedEdgesOf x col
  let static := exitStaticBuild (x, B120, k, jEdges, col)
  let params := exitParamsFromBP x w bp
  let μ := x.U * B120
  let stage : Exit.Stage := (μ, 1, 1, 0)
  let flowW := (List.range x.m).map fun e =>
    let fo := Coordinates.read flowOut e
    let lo := FixedGrid.scale B120 (Coordinates.read x.edges e).2.1.1
    (fo.1 + lo.2) - (fo.2 + lo.1)
  let slackW := (List.range x.m).map fun e =>
    let c := capRawNum (Coordinates.read x.edges e) * B120
    let f := Coordinates.read flowW e
    c - f
  let yBal := (List.range k).map fun v => Coordinates.read priceW v
  (static, params, stage, (flowW, slackW, yBal))

def wideCheckPrepImpl {Store : Type} (inp : Stage2Input Store) : Store × Exit.Call :=
  (inp.2.2.1, checkPrepCall (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2))

/-! ## 2. Compiled `VerifiedRegion` for `wideCheckPrepImpl` -/

private def cpStep1 (z : CheckPrepIn) : ArcRowsWords.Input × ℕ × CheckPrepIn :=
  (rawGraph z.1, z.2.1.B, z)

private def cpStep1Plan : Algorithm cpStep1 :=
  (Algorithm.fillRows (fun z : CheckPrepIn => z.1.m)
    (fun z e => (Coordinates.read z.1.edges e).1)).map
    fun p => ((p.1.1.n, p.1.1.m, p.2), p.1.2.1.B, p.1)

private def cpStep1Fee (z : CheckPrepIn) : ℕ := 3 * z.1.m + 10

private theorem cpStep1Plan_cost (z : CheckPrepIn) : cpStep1Plan.cost z ≤ cpStep1Fee z := by
  change (z.1.m + 1 + (2 * z.1.m + 3)) + 1 ≤ cpStep1Fee z
  unfold cpStep1Fee
  omega

private local instance : Growth cpStep1Fee := by
  unfold cpStep1Fee ParsedCore.m; infer_instance

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def cpStep1Code := compile_moving_region(cpStep1Plan.kernel)

private noncomputable def cpStep1Region : VerifiedRegion cpStep1 :=
  VerifiedRegion.ofBound cpStep1Plan cpStep1Code cpStep1Fee cpStep1Plan_cost

private abbrev CpMidIn := (ℕ × List ℕ) × BPowers × CheckPrepIn
private abbrev CpMidOut := ExitStaticIn × Exit.Params × Exit.Stage × Exit.Point

private def cpMidFn (u : CpMidIn) : CpMidOut :=
  let k := u.1.1
  let col := u.1.2
  let bp := u.2.1
  let B120 := bp.2.2.1
  let z := u.2.2
  let x := z.1
  let w := z.2.1
  let flowOut := z.2.2.1
  let priceW := z.2.2.2
  let jEdges := joinedEdgesOf x col
  let params := exitParamsFromBP x w bp
  let stage : Exit.Stage := (x.U * B120, 1, 1, 0)
  let flowW := (List.range x.m).map fun e =>
    let fo := Coordinates.read flowOut e
    let lo := FixedGrid.scale B120 (Coordinates.read x.edges e).2.1.1
    (fo.1 + lo.2) - (fo.2 + lo.1)
  let slackW := (List.range x.m).map fun e =>
    let c := capRawNum (Coordinates.read x.edges e) * B120
    let f := Coordinates.read flowW e
    c - f
  let yBal := (List.range k).map fun v => Coordinates.read priceW v
  ((x, B120, k, jEdges, col), params, stage, (flowW, slackW, yBal))

private def cpMidPlan : Algorithm cpMidFn :=
  let p1 := Algorithm.fillRows (fun u : CpMidIn => u.2.2.1.m)
    (fun u e =>
      let row := Coordinates.read u.2.2.1.edges e
      (Coordinates.read u.1.2 row.1.1, Coordinates.read u.1.2 row.1.2))
  let p2 := Algorithm.fillRows (fun s : CpMidIn × List (ℕ × ℕ) => s.1.2.2.1.m)
    (fun s e =>
      let u := s.1
      let B120 := u.2.1.2.2.1
      let fo := Coordinates.read u.2.2.2.2.1 e
      let lo := FixedGrid.scale B120 (Coordinates.read u.2.2.1.edges e).2.1.1
      (fo.1 + lo.2) - (fo.2 + lo.1))
  let p3 := Algorithm.fillRows (fun s : (CpMidIn × List (ℕ × ℕ)) × List ℕ => s.1.1.2.2.1.m)
    (fun s e =>
      let u := s.1.1
      let B120 := u.2.1.2.2.1
      let c := capRawNum (Coordinates.read u.2.2.1.edges e) * B120
      let f := Coordinates.read s.2 e
      c - f)
  let p4 := Algorithm.fillRows
    (fun s : ((CpMidIn × List (ℕ × ℕ)) × List ℕ) × List ℕ => s.1.1.1.1.1)
    (fun s v => Coordinates.read s.1.1.1.2.2.2.2.2 v)
  (((p1.thenDo p2).thenDo p3).thenDo p4).map fun s =>
    let u := s.1.1.1.1
    let jEdges := s.1.1.1.2
    let flowW := s.1.1.2
    let slackW := s.1.2
    let yBal := s.2
    let k := u.1.1
    let col := u.1.2
    let bp := u.2.1
    let B120 := bp.2.2.1
    let z := u.2.2
    let x := z.1
    let w := z.2.1
    ((x, B120, k, jEdges, col), exitParamsFromBP x w bp, (x.U * B120, 1, 1, 0),
      (flowW, slackW, yBal))

private def cpMidFee (u : CpMidIn) : ℕ := 9 * u.2.2.1.m + 3 * u.1.1 + 30

private theorem cpMidPlan_cost (u : CpMidIn) : cpMidPlan.cost u ≤ cpMidFee u := by
  change (u.2.2.1.m + 1 + (2 * u.2.2.1.m + 3)) +
    (u.2.2.1.m + 1 + (2 * u.2.2.1.m + 3)) +
    (u.2.2.1.m + 1 + (2 * u.2.2.1.m + 3)) +
    (u.1.1 + 1 + (2 * u.1.1 + 3)) + 1 ≤ cpMidFee u
  unfold cpMidFee
  omega

private local instance : Growth cpMidFee := by
  unfold cpMidFee ParsedCore.m; infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def cpMidCode := compile_moving_region(cpMidPlan.kernel)

private noncomputable def cpMidRegion : VerifiedRegion cpMidFn :=
  VerifiedRegion.ofBound cpMidPlan cpMidCode cpMidFee cpMidPlan_cost

private noncomputable def cpSwap1 :
    VerifiedRegion (fun p : (ℕ × List ℕ) × ℕ × CheckPrepIn => (p.2.1, p.1, p.2.2)) :=
  verified_moving_action(fun p : (ℕ × List ℕ) × ℕ × CheckPrepIn => (p.2.1, p.1, p.2.2))

private noncomputable def cpSwap2 :
    VerifiedRegion (fun p : BPowers × (ℕ × List ℕ) × CheckPrepIn => ((p.2.1, p.1, p.2.2) : CpMidIn)) :=
  verified_moving_action(fun p : BPowers × (ℕ × List ℕ) × CheckPrepIn => ((p.2.1, p.1, p.2.2) : CpMidIn))

noncomputable def checkPrepCallRegion : VerifiedRegion checkPrepCall :=
  ((((((cpStep1Region.thenDo
    (collapseRegion.first (ℕ × CheckPrepIn))).thenDo
    cpSwap1).thenDo
    (bPowersRegion.first ((ℕ × List ℕ) × CheckPrepIn))).thenDo
    cpSwap2).thenDo
    cpMidRegion).thenDo
    (exitStaticRegion.first (Exit.Params × Exit.Stage × Exit.Point))).congr
    fun _ => rfl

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

theorem checkPrepCallRegion_cost (z : CheckPrepIn) :
    checkPrepCallRegion.plan.cost z ≤ 200 * (z.1.n + z.1.m + z.1.J + z.1.K + 1) := by
  have hcost : checkPrepCallRegion.plan.cost z =
      cpStep1Fee z +
      collapseRegion.plan.cost (rawGraph z.1) +
      1 +
      bPowersRegion.plan.cost z.2.1.B +
      1 +
      cpMidFee (collapseRun (rawGraph z.1), bPowers z.2.1.B, z) +
      exitStaticRegion.plan.cost (cpMidFn (collapseRun (rawGraph z.1), bPowers z.2.1.B, z)).1 := by
    simp only [checkPrepCallRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, cpStep1Region, cpMidRegion, cpSwap1, cpSwap2,
      VerifiedRegion.ofBound_cost, VerifiedRegion.action_cost, cpStep1]
  rw [hcost]
  have hcol := collapseRegion_cost (rawGraph z.1)
  have hbp := bPowersRegion_cost z.2.1.B
  have hex := exitStaticRegion_cost (cpMidFn (collapseRun (rawGraph z.1), bPowers z.2.1.B, z)).1
  have hk := collapseRun_fst_le (rawGraph z.1)
  have hrawLen : (rawGraph z.1).2.2.length = z.1.m := by simp [rawGraph]
  have hrawN : (rawGraph z.1).1 = z.1.n := rfl
  have hrawM : (rawGraph z.1).2.1 = z.1.m := rfl
  rw [hrawLen, hrawN, hrawM] at hcol
  rw [hrawN] at hk
  unfold cpStep1Fee cpMidFee
  dsimp only
  have hex' : exitStaticRegion.plan.cost
      (cpMidFn (collapseRun (rawGraph z.1), bPowers z.2.1.B, z)).1 ≤
      (collapseRun (rawGraph z.1)).1 + 16 * z.1.m + 16 * z.1.J + 15 * z.1.K + 80 := hex
  omega

/-! ### Polymorphic `Wire` wrapper preserving `Store` without copying -/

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

private noncomputable def wCheckIn {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    VerifiedRegion (fun inp : Stage2Input Store =>
      (((inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2) : CheckPrepIn), inp.2.2.1)) :=
  let w := Wire.id (Stage2Input Store)
  let x := w.fst
  let seeds := w.snd.fst
  let st := w.snd.snd.fst
  let fl := w.snd.snd.snd.fst
  let pr := w.snd.snd.snd.snd
  wired ((x.pair (seeds.pair (fl.pair pr))).pair st) (by lwires)

private noncomputable def wCheckOut {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] :
    VerifiedRegion (fun p : Exit.Call × Store => (p.2, p.1)) :=
  let w := Wire.id (Exit.Call × Store)
  wired (w.snd.pair w.fst) (by lwires)

noncomputable def wideCheckPrepRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store] :
    VerifiedRegion (wideCheckPrepImpl (Store := Store)) :=
  ((wCheckIn.thenDo (checkPrepCallRegion.first Store)).thenDo wCheckOut).congr (fun _ => rfl)

theorem wideCheckPrepRegion_cost {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    (inp : Stage2Input Store) :
    (wideCheckPrepRegion (Store := Store)).plan.cost inp ≤
      202 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + inp.1.edges.length +
        inp.1.demands.length + inp.1.blocks.length + inp.2.2.2.1.length +
        inp.2.2.2.2.length + 1) *
        (inp.2.1.ell + inp.2.1.unit + inp.2.1.kappaBits + inp.2.1.widthBase + 1) ^ 1 := by
  have hc : (wideCheckPrepRegion (Store := Store)).plan.cost inp =
      1 + checkPrepCallRegion.plan.cost (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2) + 1 := by
    simp only [wideCheckPrepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, wCheckIn, wCheckOut, wired, VerifiedRegion.action_cost]
  rw [hc]
  have h1 := checkPrepCallRegion_cost (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2)
  dsimp only at h1
  have hle : 1 + 200 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + 1) + 1 ≤
      202 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + inp.1.edges.length +
        inp.1.demands.length + inp.1.blocks.length + inp.2.2.2.1.length +
        inp.2.2.2.2.length + 1) := by omega
  rw [pow_one]
  exact (show 1 + checkPrepCallRegion.plan.cost (inp.1, inp.2.1, inp.2.2.2.1, inp.2.2.2.2) + 1 ≤
    1 + 200 * (inp.1.n + inp.1.m + inp.1.J + inp.1.K + 1) + 1 by omega).trans
      (hle.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

/-! ## 3. Unconditional readiness (`wideCheckPrep_ready_aux`) -/

theorem wideCheckPrep_ready_aux {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell) (hκ : ci.κ ≤ (2 : ℝ) ^ w.kappaBits)
    (hκp : w.kappaPow = 2 ^ w.kappaBits) (hW0 : w.widthBase = ci.W₀)
    (flowOut priceW : List Parts) :
    let g : ArcRowsWords.Input :=
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
    let k := (collapseSpecFn g).1
    ∀ (num : ci.inst.G.Hub ≃ Fin k)
      (hcol : ∀ u : Fin ci.net.n, (collapseSpecFn g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val)
      (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num)),
      d.R = (Rpub : ℝ) → d.ε = ci.net.ε → d.δ = ci.net.δ →
      let call := wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
      call.1 = ci.store ∧
      call.2.2.1 = exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B) ∧
      Exit.Ready d E ci.family
        ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩
        ci.κ ci.W₀ ci.queryWork ci.queryExp ci.store call.2 ∧
      Exit.collapse call.2 =
        List.ofFn (fun v : Fin ci.net.n => (ci.inst.G.collapseWith num v).val) := by
  intro g k num hcol d hR hε hδ call
  have hraw : rawGraph (ci.toParsed Rpub) = g := rawGraph_eq ci Rpub
  have hrun : collapseRun (rawGraph (ci.toParsed Rpub)) = collapseSpecFn g := by
    rw [hraw, collapseRun_eq]
  obtain ⟨hk1, _, _, hcolLen, _, _⟩ := collapse_spec_aux ci.inst.G hm
  have hcol_eq : (collapseSpecFn g).2 =
      List.ofFn (fun v : Fin ci.net.n => (ci.inst.G.collapseWith num v).val) := by
    apply List.ext_getElem
    · rw [List.length_ofFn]; exact hcolLen
    · intro i hi hj
      have hn : i < ci.net.n := by simpa using hj
      have hget := hcol ⟨i, hn⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      simpa using hget
  have hcol_lt : ∀ v ∈ (collapseSpecFn g).2, v < k := by
    intro v hv
    rw [hcol_eq, List.mem_ofFn] at hv
    obtain ⟨u, rfl⟩ := hv
    exact (ci.inst.G.collapseWith num u).isLt
  have hjEdges : joinedEdgesOf (ci.toParsed Rpub) (collapseSpecFn g).2 =
      List.ofFn fun e : Fin (ci.inst.joinWith ci.net.startFlow num).m =>
        (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
         ((ci.inst.joinWith ci.net.startFlow num).G.head e).val) :=
    joinedEdgesOf_eq ci Rpub num (collapseSpecFn g).2 hcol
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hcall_static : call.2.1 =
      exitStaticBuild (ci.toParsed Rpub, w.B ^ 120, k,
        List.ofFn fun e : Fin (ci.inst.joinWith ci.net.startFlow num).m =>
          (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
           ((ci.inst.joinWith ci.net.startFlow num).G.head e).val),
        (collapseSpecFn g).2) := by
    change (checkPrepCall (ci.toParsed Rpub, w, flowOut, priceW)).1 = _
    unfold checkPrepCall
    dsimp only
    rw [hrun, hjEdges]
    rfl
  have hcall_params : call.2.2.1 = exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B) := rfl
  have hKle : ((ci.inst.joinWith ci.net.startFlow num).K : ℝ) ≤ BlockFlow.Gen.dyadicScale d.R := by
    rw [hR]
    exact (show (ci.K : ℝ) ≤ Rpub by exact_mod_cast (show ci.K ≤ Rpub by omega)).trans
      (BlockFlow.Gen.le_dyadicScale (Rpub : ℝ))
  -- StaticRep and ScalesOK only depend on `(call.2.1, call.2.2.1)`!
  have hrep0 := exitStaticBuild_staticRep ci num Rpub w hBpos (collapseSpecFn g).2 hcol_lt
    (exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B)) rfl rfl
  have hsc0 := exitParams_scalesOK ci num d Rpub hR hε hδ hR2 hRdims w hEll hB hκ hκp hW0 call.2.1
  have hrep : Exit.StaticRep (ci.inst.joinWith ci.net.startFlow num)
      ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩ call.2 := by
    refine
      { graph := by
          obtain ⟨g0, hg1, hg2⟩ := hrep0.graph
          exact ⟨g0, hg1, by change call.2.1.1 = _; rw [hcall_static]; exact hg2⟩
        group_length := by change call.2.1.2.1.length = _; rw [hcall_static]; exact hrep0.group_length
        group := fun e => by
          change Coordinates.read call.2.1.2.1 e.val = _; rw [hcall_static]; exact hrep0.group e
        coeff_length := by change call.2.1.2.2.1.length = _; rw [hcall_static]; exact hrep0.coeff_length
        coeff := fun e => by
          change Coordinates.read (call.2.1.2.2.1 : List ℝ) e.val / (call.2.2.1.2.1 : ℝ) = _
          rw [hcall_static, hcall_params]; exact hrep0.coeff e
        cap_length := by change call.2.1.2.2.2.1.length = _; rw [hcall_static]; exact hrep0.cap_length
        cap := fun e => by
          change Coordinates.read (call.2.1.2.2.2.1 : List ℝ) e.val / (call.2.2.1.1 : ℝ) = _
          rw [hcall_static, hcall_params]; exact hrep0.cap e
        lower_length := by change call.2.1.2.2.2.2.1.length = _; rw [hcall_static]; exact hrep0.lower_length
        lower := fun e => by
          change value call.2.2.1.1 (Coordinates.read call.2.1.2.2.2.2.1 e.val) = _
          rw [hcall_static, hcall_params]; exact hrep0.lower e
        demand_length := by change call.2.1.2.2.2.2.2.1.length = _; rw [hcall_static]; exact hrep0.demand_length
        demand := fun v => by
          change value call.2.2.1.1 (Coordinates.read call.2.1.2.2.2.2.2.1 v.val) = _
          rw [hcall_static, hcall_params]; exact hrep0.demand v
        count := by change call.2.1.2.2.2.2.2.2.1.length = _; rw [hcall_static]; exact hrep0.count
        blocks := fun B => by
          change (let d := Coordinates.read call.2.1.2.2.2.2.2.2.1 B.val;
            (List.range d.2).map (fun t => Coordinates.read call.2.1.2.2.2.2.2.2.2.1 (d.1 + t))) = _
          rw [hcall_static]; exact hrep0.blocks B
        collapse := by
          change ∀ v ∈ call.2.1.2.2.2.2.2.2.2.2.1, v < _
          rw [hcall_static]; exact hrep0.collapse
        zeros := by
          change call.2.1.2.2.2.2.2.2.2.2.2 = _
          rw [hcall_static]; exact hrep0.zeros }
  have hsc : Exit.ScalesOK d.R d.ε d.δ ci.κ ci.W₀ call.2 :=
    { α_pos := hsc0.α_pos
      grid := hsc0.grid
      bits_pos := hsc0.bits_pos
      scale := hsc0.scale
      precision := hsc0.precision
      width_low := hsc0.width_low
      width_high := hsc0.width_high
      shift := hsc0.shift
      inv_error := hsc0.inv_error
      U_pos := hsc0.U_pos
      eps := hsc0.eps
      delta := hsc0.delta
      margin_low := hsc0.margin_low
      margin_high := hsc0.margin_high
      cap_low := hsc0.cap_low
      cap_high := hsc0.cap_high }
  have hshaped : Exit.Shaped (ci.inst.joinWith ci.net.startFlow num) call.2 :=
    { root := by change 0 < k; exact hk1
      flow_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      slack_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      price_length := by
        change ((List.range (collapseRun (rawGraph (ci.toParsed Rpub))).1).map _).length = k
        rw [hrun, List.length_map, List.length_range] }
  refine ⟨rfl, rfl, ⟨hKle, hE, hrep, hsc, hshaped⟩, ?_⟩
  change call.2.1.2.2.2.2.2.2.2.2.1 = _
  rw [hcall_static]
  exact hcol_eq

/-! ## 4. Bit-for-bit idempotence (`wideCheckPrep_idempotent_aux`) -/

private theorem read_rep0_parts (k i : ℕ) :
    Coordinates.read (List.replicate k (0, 0)) i = (0, 0) := by
  unfold Coordinates.read
  by_cases h : i < k <;> simp [h] <;> rfl

private theorem canonical_of_add_output (a b : List Parts) (e : ℕ) :
    (Coordinates.read (ForestWords.Add.output (a, b)) e).1 = 0 ∨
    (Coordinates.read (ForestWords.Add.output (a, b)) e).2 = 0 := by
  unfold ForestWords.Add.output Coordinates.read
  by_cases h : e < a.length
  · rw [List.getElem?_eq_getElem (by simp [h]), List.getElem_map, List.getElem_range]
    dsimp only [Option.getD_some, ForestWords.Add.entry, FixedGrid.add, FixedGrid.normalize]
    omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    left; rfl

private theorem add_output_read_lt (a b : List Parts) (e : ℕ) (he : e < a.length) :
    Coordinates.read (ForestWords.Add.output (a, b)) e =
      FixedGrid.add (Coordinates.read a e) (Coordinates.read b e) := by
  unfold ForestWords.Add.output Coordinates.read
  rw [List.getElem?_eq_getElem (by simp [he]), List.getElem_map, List.getElem_range]
  rfl

private theorem add_output_len (a b : List Parts) :
    (ForestWords.Add.output (a, b)).length = a.length := by
  simp [ForestWords.Add.output]

private theorem add_zero_of_canonical (p : Parts) (hc : p.1 = 0 ∨ p.2 = 0) :
    FixedGrid.add p (0, 0) = p := by
  rcases p with ⟨a, b⟩
  unfold FixedGrid.add FixedGrid.normalize
  dsimp only at hc ⊢
  rcases hc with rfl | rfl <;> simp

private theorem floorParts_nonneg_exact (f c : ℕ) (hc : 0 < c) :
    FixedGrid.floorParts (FixedGrid.scale f (c, 0)) c = (f, 0) := by
  unfold FixedGrid.scale FixedGrid.floorParts
  simp [hc.ne', Nat.mul_div_cancel f hc]

private theorem floorParts_scale_same (μ : ℕ) (hμ : 0 < μ) (p : Parts) :
    FixedGrid.integer (FixedGrid.floorParts (FixedGrid.scale μ p) μ) = FixedGrid.integer p := by
  rw [FixedGrid.integer_floorParts, FixedGrid.integer_scale]
  have hμZ : (μ : ℤ) ≠ 0 := by omega
  exact Int.mul_ediv_cancel_left _ hμZ

private theorem sub_eq_of_integer_eq (a b a' b' : Parts)
    (h : integer a - integer b = integer a' - integer b') :
    FixedGrid.sub a b = FixedGrid.sub a' b' := by
  unfold FixedGrid.sub FixedGrid.normalize integer at *
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  rcases a' with ⟨a1', a2'⟩; rcases b' with ⟨b1', b2'⟩
  dsimp only at h ⊢
  ext <;> omega

private theorem read_set_parts (xs : List Parts) (i j : ℕ) (v : Parts) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) j = if j = i then v else Coordinates.read xs j := by
  unfold Coordinates.read
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

private theorem mem_set_parts (xs : List Parts) (i : ℕ) (v p : Parts)
    (hp : p ∈ xs.set i v) : p ∈ xs ∨ p = v := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  by_cases hji : j = i
  · right; subst hji; simp [List.getElem_set_self]
  · left
    rw [List.getElem_set_ne (Ne.symm hji)]
    exact List.getElem_mem (by simpa using hj)

private theorem set_rep0_zero (n i : ℕ) :
    (List.replicate n (0, 0)).set i (0, 0) = List.replicate n (0, 0) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    by_cases hji : j = i
    · subst hji; simp
    · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_replicate]

private theorem route_output_zero (ord : List ℕ) (env : ForestWords.Route.Env) (k : ℕ) :
    ForestWords.Route.output (ord, env, List.replicate k (0, 0)) =
      List.replicate env.1.2.1 (0, 0) := by
  unfold ForestWords.Route.output ForestWords.Route.run ForestWords.Route.start
  have hinv : ∀ l : List ℕ,
      l.foldl (ForestWords.Route.step env)
        (List.replicate k (0, 0), List.replicate env.1.2.1 (0, 0)) =
      (List.replicate k (0, 0), List.replicate env.1.2.1 (0, 0)) := by
    intro l
    induction l with
    | nil => rfl
    | cons v vs ih =>
      rw [List.foldl_cons]
      have hstep : ForestWords.Route.step env
          (List.replicate k (0, 0), List.replicate env.1.2.1 (0, 0)) v =
          (List.replicate k (0, 0), List.replicate env.1.2.1 (0, 0)) := by
        unfold ForestWords.Route.step
        dsimp only
        split_ifs <;>
          simp [read_rep0_parts, FixedGrid.add, FixedGrid.normalize,
            ForestWords.Route.clip, FixedGrid.negate, set_rep0_zero]
      rw [hstep]
      exact ih
  rw [hinv ord]

private theorem residual_balance_inv (g : ArcRowsWords.Input) (f d : List Parts)
    (hdLen : d.length = g.1)
    (hdCan : ∀ p ∈ d, p.1 = 0 ∨ p.2 = 0)
    (hgEnds : ∀ e < g.2.1, (g.2.2.getD e (0, 0)).1 < g.1 ∧ (g.2.2.getD e (0, 0)).2 < g.1) :
    let res := ForestWords.Residual.output ((g, f), d)
    let bal := (List.range g.2.1).foldl (fun acc e =>
      let ends := g.2.2.getD e (0, 0)
      let fe := Coordinates.read f e
      let acc := acc.set ends.2 (FixedGrid.add (Coordinates.read acc ends.2) fe)
      acc.set ends.1 (FixedGrid.sub (Coordinates.read acc ends.1) fe))
      (List.replicate g.1 (0, 0))
    res.length = g.1 ∧
    (∀ p ∈ res, p.1 = 0 ∨ p.2 = 0) ∧
    (∀ v < g.1,
      integer (Coordinates.read res v) =
        integer (Coordinates.read d v) - integer (Coordinates.read bal v)) := by
  have hfold : ∀ r ≤ g.2.1,
      let res := (List.range r).foldl (ForestWords.Residual.step (g, f)) d
      let bal := (List.range r).foldl (fun acc e =>
        let ends := g.2.2.getD e (0, 0)
        let fe := Coordinates.read f e
        let acc := acc.set ends.2 (FixedGrid.add (Coordinates.read acc ends.2) fe)
        acc.set ends.1 (FixedGrid.sub (Coordinates.read acc ends.1) fe))
        (List.replicate g.1 (0, 0))
      res.length = g.1 ∧ bal.length = g.1 ∧
      (∀ p ∈ res, p.1 = 0 ∨ p.2 = 0) ∧
      (∀ v < g.1,
        integer (Coordinates.read res v) =
          integer (Coordinates.read d v) - integer (Coordinates.read bal v)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨hdLen, by simp, hdCan, fun v _ => ?_⟩
      simp [read_rep0_parts, integer]
    | succ r ih =>
      intro hr
      obtain ⟨hresL, hbalL, hresCan, hdiff⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set res := (List.range r).foldl (ForestWords.Residual.step (g, f)) d
      set bal := (List.range r).foldl (fun acc e =>
        let ends := g.2.2.getD e (0, 0)
        let fe := Coordinates.read f e
        let acc := acc.set ends.2 (FixedGrid.add (Coordinates.read acc ends.2) fe)
        acc.set ends.1 (FixedGrid.sub (Coordinates.read acc ends.1) fe))
        (List.replicate g.1 (0, 0))
      have hr' : r < g.2.1 := by omega
      obtain ⟨hu, hv⟩ := hgEnds r hr'
      set ends := g.2.2.getD r (0, 0)
      have hed : NaturalIncidence.Endpoint.edge g r = ends := by
        unfold NaturalIncidence.Endpoint.edge ends
        rw [List.getD_eq_getElem?_getD]
      set fe := Coordinates.read f r
      -- Residual step: +fe at ends.1, -fe at ends.2
      dsimp only [ForestWords.Residual.step]
      rw [hed]
      set res1 := res.set ends.1 (FixedGrid.add (Coordinates.read res ends.1) fe)
      set bal1 := bal.set ends.2 (FixedGrid.add (Coordinates.read bal ends.2) fe)
      have hres1L : res1.length = g.1 := by simp [res1, hresL]
      have hbal1L : bal1.length = g.1 := by simp [bal1, hbalL]
      refine ⟨by simp [hres1L], by change (bal1.set ends.1 _).length = g.1; simp [hbal1L], ?_, fun v hv_lt => ?_⟩
      · intro p hp
        rcases mem_set_parts _ _ _ _ hp with h1 | rfl
        · rcases mem_set_parts _ _ _ _ h1 with h2 | rfl
          · exact hresCan p h2
          · unfold FixedGrid.add FixedGrid.normalize; dsimp only; omega
        · unfold FixedGrid.sub FixedGrid.normalize; dsimp only; omega
      · have hr1 : ∀ w, integer (Coordinates.read res1 w) =
            integer (Coordinates.read res w) + (if w = ends.1 then integer fe else 0) := by
          intro w
          rw [read_set_parts res ends.1 w _ (by rw [hresL]; exact hu)]
          by_cases h1 : w = ends.1
          · subst h1; rw [if_pos rfl, if_pos rfl, FixedGrid.integer_add]
          · rw [if_neg h1, if_neg h1, add_zero]
        have hb1 : ∀ w, integer (Coordinates.read bal1 w) =
            integer (Coordinates.read bal w) + (if w = ends.2 then integer fe else 0) := by
          intro w
          rw [read_set_parts bal ends.2 w _ (by rw [hbalL]; exact hv)]
          by_cases h2 : w = ends.2
          · subst h2; rw [if_pos rfl, if_pos rfl, FixedGrid.integer_add]
          · rw [if_neg h2, if_neg h2, add_zero]
        have hres_step : integer (Coordinates.read
            (res1.set ends.2 (FixedGrid.sub (Coordinates.read res1 ends.2) fe)) v) =
            integer (Coordinates.read res v) +
              (if v = ends.1 then integer fe else 0) -
              (if v = ends.2 then integer fe else 0) := by
          rw [read_set_parts res1 ends.2 v _ (by rw [hres1L]; exact hv)]
          by_cases h2 : v = ends.2
          · rw [if_pos h2, if_pos h2, FixedGrid.integer_sub, ← h2, hr1 v]
          · rw [if_neg h2, if_neg h2, hr1 v, sub_zero]
        have hbal_step : integer (Coordinates.read
            (bal1.set ends.1 (FixedGrid.sub (Coordinates.read bal1 ends.1) fe)) v) =
            integer (Coordinates.read bal v) +
              (if v = ends.2 then integer fe else 0) -
              (if v = ends.1 then integer fe else 0) := by
          rw [read_set_parts bal1 ends.1 v _ (by rw [hbal1L]; exact hu)]
          by_cases h1 : v = ends.1
          · rw [if_pos h1, if_pos h1, FixedGrid.integer_sub, ← h1, hb1 v]
          · rw [if_neg h1, if_neg h1, hb1 v, sub_zero]
        change integer (Coordinates.read
            (res1.set ends.2 (FixedGrid.sub (Coordinates.read res1 ends.2) fe)) v) =
          integer (Coordinates.read d v) -
          integer (Coordinates.read
            (bal1.set ends.1 (FixedGrid.sub (Coordinates.read bal1 ends.1) fe)) v)
        rw [hres_step, hbal_step, hdiff v hv_lt]
        ring
  obtain ⟨h1, _, h3, h4⟩ := hfold g.2.1 le_rfl
  exact ⟨h1, h3, h4⟩

private theorem list_foldl_range_congr {α : Type} (f1 f2 : α → ℕ → α) (init : α) (n : ℕ)
    (h : ∀ a i, i < n → f1 a i = f2 a i) :
    (List.range n).foldl f1 init = (List.range n).foldl f2 init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun a i hi => h a i (Nat.lt_succ_of_lt hi))]
    exact h _ n (Nat.lt_succ_self n)

private theorem gapSum_congr (c1 c2 : Exit.Call) (g1 g2 : List Parts)
    (hedges : Exit.edges c1 = Exit.edges c2)
    (hsh : Exit.shiftedW c1 = Exit.shiftedW c2)
    (hcap : Exit.capNum c1 = Exit.capNum c2)
    (hred : ∀ e < Exit.edges c1, Exit.reducedW c1 g1 e = Exit.reducedW c2 g2 e) :
    Exit.gapSum c1 g1 = Exit.gapSum c2 g2 := by
  unfold Exit.gapSum
  rw [← hedges]
  apply list_foldl_range_congr
  intro acc e he
  have hgap : Exit.gapW c1 g1 e = Exit.gapW c2 g2 e := by
    dsimp only [Exit.gapW]
    rw [hred e he, hsh, hcap]
  rw [hgap]

theorem wideCheckPrep_idempotent_aux {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (w : WideSeeds) (hB : w.B = 2 ^ w.ell)
    (x1 : Exit.Call)
    (hacc : Exit.flag (Exit.exitRun E (ci.store, x1)).2 = 1)
    (hstatic1 : ExitStaticMatch x1.1 (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, [], [])).2.1)
    (hparams1 : x1.2.1 = (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1)
    (hcol1 : Exit.collapse x1 = List.range x1.1.1.1) :
    let y1 := (Exit.exitRun E (ci.store, x1)).2
    let y2 := (Exit.exitRun E (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, y1.2.1, y1.2.2.1))).2
    Exit.flag y2 = 1 ∧ y2.2.1 = y1.2.1 ∧ y2.2.2.2 = y1.2.2.2 := by
  intro y1 y2
  set c2 := (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, y1.2.1, y1.2.2.1)).2
  have hmatch : ExitStaticMatch x1.1 c2.1 := hstatic1
  have hpar : x1.2.1 = c2.2.1 := hparams1
  obtain ⟨hgraph0, hgroup0, hcoeff0, hcap0, hlower0, hdem0, hdir0, hmem0, hzeros0⟩ := hmatch
  have hgraph : Exit.graph x1 = Exit.graph c2 := hgraph0
  have hgroup : Exit.group x1 = Exit.group c2 := hgroup0
  have hcoeff : Exit.coeffNum x1 = Exit.coeffNum c2 := hcoeff0
  have hcap : Exit.capNum x1 = Exit.capNum c2 := hcap0
  have hlower : Exit.lowerNum x1 = Exit.lowerNum c2 := hlower0
  have hdem : Exit.demandNum x1 = Exit.demandNum c2 := hdem0
  have hdir : Exit.directory x1 = Exit.directory c2 := hdir0
  have hmem : Exit.members x1 = Exit.members c2 := hmem0
  have hzeros : Exit.zeros x1 = Exit.zeros c2 := hzeros0
  have hedges : Exit.edges x1 = Exit.edges c2 := by unfold Exit.edges; rw [hgraph]
  have hblkCnt : Exit.blockCount x1 = Exit.blockCount c2 := by
    unfold Exit.blockCount; rw [hdir]
  have hblkGrps : ∀ B, Exit.blockGroups x1 B = Exit.blockGroups c2 B := fun B => by
    unfold Exit.blockGroups; rw [hdir, hmem]
  have hμeq : Exit.μ x1 = Exit.μ c2 := congrArg Prod.fst hpar
  have hαeq : Exit.α x1 = Exit.α c2 := congrArg (fun p => p.2.1) hpar
  have hbitseq : Exit.bits x1 = Exit.bits c2 := congrArg (fun p => p.2.2.1) hpar
  have hSeq : Exit.S x1 = Exit.S c2 := congrArg (fun p => p.2.2.2.1) hpar
  have hweq : Exit.width x1 = Exit.width c2 := congrArg (fun p => p.2.2.2.2.1) hpar
  have hZeq : Exit.Z x1 = Exit.Z c2 := congrArg (fun p => p.2.2.2.2.2.1) hpar
  have hEinveq : Exit.Einv x1 = Exit.Einv c2 := congrArg (fun p => p.2.2.2.2.2.2.2.1) hpar
  have hUeq : Exit.U x1 = Exit.U c2 := congrArg (fun p => p.2.2.2.2.2.2.2.2.1) hpar
  have hεeq : Exit.εNum x1 = Exit.εNum c2 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.1) hpar
  have hδeq : Exit.δNum x1 = Exit.δNum c2 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.1) hpar
  have hθeq : Exit.θ x1 = Exit.θ c2 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.1) hpar
  have hccEq : Exit.costCap x1 = Exit.costCap c2 := congrArg (fun p => p.2.2.2.2.2.2.2.2.2.2.2.2) hpar
  -- Unpack acceptance of y1
  have hacc_raw : (if Exit.feasibleOK x1 then Exit.verdict E ci.store x1 else 0) = 1 := hacc
  have hfeas1 : Exit.feasibleOK x1 = true := by
    cases hf : Exit.feasibleOK x1
    · rw [hf] at hacc_raw; simp at hacc_raw
    · rfl
  have hverd1 : Exit.verdict E ci.store x1 = 1 := by
    rw [hfeas1, if_pos rfl] at hacc_raw; exact hacc_raw
  have hmargin1 : Exit.marginOK x1 = true := (Bool.and_eq_true _ _ |>.mp hfeas1).1
  have hbal1 : Exit.balanceOK x1 = true := (Bool.and_eq_true _ _ |>.mp hfeas1).2
  -- Graph and collapse facts for c2
  set g : ArcRowsWords.Input :=
    (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
  have hraw : rawGraph (ci.toParsed Rpub) = g := rawGraph_eq ci Rpub
  have hrun : collapseRun (rawGraph (ci.toParsed Rpub)) = collapseSpecFn g := by
    rw [hraw, collapseRun_eq]
  obtain ⟨hk1, hkn, num, hcolLen, hcolSpec, _⟩ := collapse_spec_aux ci.inst.G hm
  set k := (collapseSpecFn g).1
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hμval : Exit.μ c2 = ci.net.U * w.B ^ 120 := rfl
  have hμpos : 0 < Exit.μ c2 := by rw [hμval]; exact Nat.mul_pos hUpos (pow_pos hBpos 120)
  have hθval : Exit.θ c2 = ci.net.U * w.B ^ 101 := rfl
  have hθpos : 1 ≤ Exit.θ x1 := by
    rw [hθeq, hθval]; exact Nat.mul_pos hUpos (pow_pos hBpos 101)
  have hc2_k : (Exit.graph c2).1 = k := by
    change (collapseRun (rawGraph (ci.toParsed Rpub))).1 = k
    rw [hrun]
  have hc2_m : Exit.edges c2 = ci.net.m := rfl
  have hc2_capLen : (Exit.capNum c2).length = ci.net.m := by
    change ((List.range ci.net.m).map _).length = ci.net.m; simp
  have hc2_lowerLen : (Exit.lowerNum c2).length = ci.net.m := by
    change ((List.range ci.net.m).map _).length = ci.net.m; simp
  have hjEdges : joinedEdgesOf (ci.toParsed Rpub) (collapseSpecFn g).2 =
      List.ofFn fun e : Fin (ci.inst.joinWith ci.net.startFlow num).m =>
        (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
         ((ci.inst.joinWith ci.net.startFlow num).G.head e).val) :=
    joinedEdgesOf_eq ci Rpub num (collapseSpecFn g).2 hcolSpec
  have hgEnds : ∀ e < (Exit.graph c2).2.1,
      ((Exit.graph c2).2.2.getD e (0, 0)).1 < (Exit.graph c2).1 ∧
      ((Exit.graph c2).2.2.getD e (0, 0)).2 < (Exit.graph c2).1 := by
    intro e he
    have he' : e < ci.net.m := he
    rw [hc2_k]
    change ((joinedEdgesOf (ci.toParsed Rpub) (collapseRun (rawGraph (ci.toParsed Rpub))).2).getD e (0, 0)).1 < k ∧
           ((joinedEdgesOf (ci.toParsed Rpub) (collapseRun (rawGraph (ci.toParsed Rpub))).2).getD e (0, 0)).2 < k
    rw [hrun, hjEdges, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact he'),
      Option.getD_some, List.getElem_ofFn]
    exact ⟨((ci.inst.joinWith ci.net.startFlow num).G.tail ⟨e, he'⟩).isLt,
           ((ci.inst.joinWith ci.net.startFlow num).G.head ⟨e, he'⟩).isLt⟩
  have hdemSpec : (Exit.demandNum c2).length = (Exit.graph c2).1 ∧
      ∀ p ∈ Exit.demandNum c2, p.1 = 0 ∨ p.2 = 0 := by
    rw [hc2_k]
    have hs := demandBuild_spec ci Rpub num (w.B ^ 120)
    change (demandBuild ((collapseRun (rawGraph (ci.toParsed Rpub))).1, ci.net.m,
        (ci.toParsed Rpub).edges,
        joinedEdgesOf (ci.toParsed Rpub) (collapseRun (rawGraph (ci.toParsed Rpub))).2,
        w.B ^ 120)).length = k ∧
      ∀ p ∈ demandBuild ((collapseRun (rawGraph (ci.toParsed Rpub))).1, ci.net.m,
        (ci.toParsed Rpub).edges,
        joinedEdgesOf (ci.toParsed Rpub) (collapseRun (rawGraph (ci.toParsed Rpub))).2,
        w.B ^ 120), p.1 = 0 ∨ p.2 = 0
    rw [hrun, hjEdges]
    exact ⟨hs.1, hs.2.1⟩
  -- Step A: `Exit.blendW c2 = Exit.shiftedW x1`
  have hsh1_len : (Exit.shiftedW x1).length = ci.net.m := by
    unfold Exit.shiftedW
    rw [add_output_len]
    unfold Exit.blendW ExitWords.blendOutput
    rw [List.length_map, List.length_range, List.length_map]
    change (Exit.capNum x1).length = ci.net.m
    rw [hcap, hc2_capLen]
  have hblend_eq : Exit.blendW c2 = Exit.shiftedW x1 := by
    apply List.ext_getElem
    · unfold Exit.blendW ExitWords.blendOutput
      rw [List.length_map, List.length_range, List.length_map, hc2_capLen, hsh1_len]
    · intro e he1 he2
      have he : e < ci.net.m := by simpa [hsh1_len] using he2
      -- Margin bound on shiftedW x1 at edge e
      have hmarg_e : (Exit.θ x1 : ℤ) ≤ integer (Coordinates.read (Exit.shiftedW x1) e) ∧
          integer (Coordinates.read (Exit.shiftedW x1) e) + Exit.θ x1 ≤
            Coordinates.read (Exit.capNum x1) e := by
        unfold Exit.marginOK at hmargin1
        rw [List.all_eq_true] at hmargin1
        have hmem_r : e ∈ List.range (Exit.edges x1) := by
          rw [List.mem_range, hedges, hc2_m]; exact he
        simpa using hmargin1 e hmem_r
      have hcan_e : (Coordinates.read (Exit.shiftedW x1) e).1 = 0 ∨
          (Coordinates.read (Exit.shiftedW x1) e).2 = 0 :=
        canonical_of_add_output (Exit.blendW x1)
          (ForestWords.Route.output ((Exit.forestW x1).2, (Exit.graph x1, (Exit.forestW x1).1, Exit.routeCap x1), Exit.residualW x1)) e
      set sh := Coordinates.read (Exit.shiftedW x1) e
      have hsh_pos : sh = (sh.1, 0) ∧ 1 ≤ sh.1 ∧ sh.1 + 1 ≤ Coordinates.read (Exit.capNum c2) e := by
        rw [hcap] at hmarg_e
        rcases sh with ⟨a, b⟩
        dsimp only [integer] at hmarg_e hcan_e ⊢
        rcases hcan_e with h1 | h2
        · exfalso; omega
        · refine ⟨Prod.ext rfl h2, by omega, by omega⟩
      -- Read flowOut x1 at e
      have hfo_read : Coordinates.read y1.2.1 e =
          FixedGrid.add (Coordinates.read (Exit.lowerNum c2) e) sh := by
        change Coordinates.read (Exit.flowOut x1) e = _
        unfold Exit.flowOut
        rw [add_output_read_lt _ _ e (by rw [hlower, hc2_lowerLen]; exact he), hlower]
      have hlo_eq : Coordinates.read (Exit.lowerNum c2) e =
          FixedGrid.scale (w.B ^ 120) (Coordinates.read (ci.toParsed Rpub).edges e).2.1.1 := by
        change Coordinates.read ((List.range ci.net.m).map fun i =>
          FixedGrid.scale (w.B ^ 120) (Coordinates.read (ci.toParsed Rpub).edges i).2.1.1) e = _
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [he]), List.getElem_map, List.getElem_range]; rfl
      have hcap_eq : Coordinates.read (Exit.capNum c2) e =
          capRawNum (Coordinates.read (ci.toParsed Rpub).edges e) * w.B ^ 120 := by
        change Coordinates.read ((List.range ci.net.m).map fun i =>
          capRawNum (Coordinates.read (ci.toParsed Rpub).edges i) * w.B ^ 120) e = _
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [he]), List.getElem_map, List.getElem_range]; rfl
      -- Compute flowW c2[e] = sh.1 and slackW c2[e] = cap - sh.1
      have hfl_e : Coordinates.read (Exit.flowW c2) e = sh.1 := by
        change Coordinates.read ((List.range ci.net.m).map _) e = sh.1
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [he]), List.getElem_map, List.getElem_range]
        dsimp only [Option.getD_some]
        change ((Coordinates.read y1.2.1 e).1 +
            (FixedGrid.scale (w.B ^ 120) (Coordinates.read (ci.toParsed Rpub).edges e).2.1.1).2) -
          ((Coordinates.read y1.2.1 e).2 +
            (FixedGrid.scale (w.B ^ 120) (Coordinates.read (ci.toParsed Rpub).edges e).2.1.1).1) = sh.1
        rw [← hlo_eq]
        have hint_fo : integer (Coordinates.read y1.2.1 e) =
            integer (Coordinates.read (Exit.lowerNum c2) e) + integer sh := by
          rw [hfo_read, FixedGrid.integer_add]
        rw [hsh_pos.1] at hint_fo
        unfold integer at hint_fo
        dsimp only at hint_fo
        omega
      have hsl_e : Coordinates.read (Exit.slackW c2) e = Coordinates.read (Exit.capNum c2) e - sh.1 := by
        change Coordinates.read ((List.range ci.net.m).map _) e = _
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by simp [he]), List.getElem_map, List.getElem_range]
        dsimp only [Option.getD_some]
        change capRawNum (Coordinates.read (ci.toParsed Rpub).edges e) * w.B ^ 120 -
            Coordinates.read (Exit.flowW c2) e = _
        rw [← hcap_eq, hfl_e]
        rfl
      -- Now evaluate blendW c2[e]
      have hbl_lhs : (Exit.blendW c2)[e] =
          ExitWords.blendEntry (1, (Exit.capNum c2).map (fun c => (c, 0)),
            Exit.flowW c2, Exit.slackW c2) e := by
        unfold Exit.blendW ExitWords.blendOutput
        rw [List.getElem_map, List.getElem_range]
      rw [hbl_lhs]
      unfold ExitWords.blendEntry
      dsimp only
      rw [hfl_e, hsl_e]
      have hcapP : Coordinates.read ((Exit.capNum c2).map (fun c => (c, 0))) e =
          (Coordinates.read (Exit.capNum c2) e, 0) := by
        unfold Coordinates.read
        rw [List.getElem?_eq_getElem (by rw [List.length_map, hc2_capLen]; exact he),
          List.getElem_map, List.getElem?_eq_getElem (by rw [hc2_capLen]; exact he)]
        rfl
      rw [hcapP, one_mul]
      have hsum : sh.1 + (Coordinates.read (Exit.capNum c2) e - sh.1) =
          Coordinates.read (Exit.capNum c2) e := by omega
      rw [hsum, floorParts_nonneg_exact sh.1 _ (by omega)]
      have hsh_rhs : (Exit.shiftedW x1)[e] = sh := by
        unfold sh Coordinates.read
        rw [List.getElem?_eq_getElem he2]; rfl
      rw [hsh_rhs, hsh_pos.1]
  -- Step B: `Exit.residualW c2 = List.replicate (Exit.graph c2).1 (0, 0)`
  have hres_zero : Exit.residualW c2 = List.replicate (Exit.graph c2).1 (0, 0) := by
    unfold Exit.residualW
    rw [hblend_eq]
    obtain ⟨hresLen, hresCan, hresDiff⟩ := residual_balance_inv (Exit.graph c2)
      (Exit.shiftedW x1) (Exit.demandNum c2) hdemSpec.1 hdemSpec.2 hgEnds
    apply List.ext_getElem
    · rw [hresLen, List.length_replicate]
    · intro v hv1 _
      have hv : v < (Exit.graph c2).1 := by simpa [hresLen] using hv1
      rw [List.getElem_replicate]
      have hread_v : Coordinates.read (ForestWords.Residual.output ((Exit.graph c2, Exit.shiftedW x1), Exit.demandNum c2)) v =
          (ForestWords.Residual.output ((Exit.graph c2, Exit.shiftedW x1), Exit.demandNum c2))[v] := by
        unfold Coordinates.read; rw [List.getElem?_eq_getElem hv1]; rfl
      have hbal_v : integer (Coordinates.read (Exit.balanceW x1) v) =
          integer (Coordinates.read (Exit.demandNum x1) v) := by
        unfold Exit.balanceOK at hbal1
        rw [List.all_eq_true] at hbal1
        have hmv : v ∈ List.range (Exit.graph x1).1 := by
          rw [List.mem_range, hgraph]; exact hv
        simpa using hbal1 v hmv
      have hbal_eq : (List.range (Exit.graph c2).2.1).foldl (fun acc e =>
          let ends := (Exit.graph c2).2.2.getD e (0, 0)
          let fe := Coordinates.read (Exit.shiftedW x1) e
          let acc := acc.set ends.2 (FixedGrid.add (Coordinates.read acc ends.2) fe)
          acc.set ends.1 (FixedGrid.sub (Coordinates.read acc ends.1) fe))
          (List.replicate (Exit.graph c2).1 (0, 0)) = Exit.balanceW x1 := by
        unfold Exit.balanceW Exit.edges
        rw [hgraph]
      have hint0 : integer (ForestWords.Residual.output ((Exit.graph c2, Exit.shiftedW x1), Exit.demandNum c2))[v] = 0 := by
        rw [← hread_v, hresDiff v hv, hbal_eq, hbal_v, hdem]
        omega
      have hcan0 := hresCan _ (List.getElem_mem hv1)
      set pv := (ForestWords.Residual.output ((Exit.graph c2, Exit.shiftedW x1), Exit.demandNum c2))[v]
      rcases pv with ⟨a, b⟩
      dsimp only [integer] at hint0 hcan0
      rcases hcan0 with rfl | rfl <;> ext <;> omega
  -- Step C: `Exit.shiftedW c2 = Exit.shiftedW x1`
  have hshifted_eq : Exit.shiftedW c2 = Exit.shiftedW x1 := by
    unfold Exit.shiftedW
    rw [hblend_eq, hres_zero, route_output_zero]
    apply List.ext_getElem
    · rw [add_output_len]; rfl
    · intro e he1 he2
      have he2' : e < (Exit.shiftedW x1).length := he2
      have h1 : (ForestWords.Add.output (Exit.shiftedW x1, List.replicate (Exit.graph c2).2.1 (0, 0)))[e] =
          Coordinates.read (ForestWords.Add.output (Exit.shiftedW x1, List.replicate (Exit.graph c2).2.1 (0, 0))) e := by
        unfold Coordinates.read; rw [List.getElem?_eq_getElem he1]; rfl
      rw [h1, add_output_read_lt _ _ e he2', read_rep0_parts]
      have hcan : (Coordinates.read (Exit.shiftedW x1) e).1 = 0 ∨
          (Coordinates.read (Exit.shiftedW x1) e).2 = 0 :=
        canonical_of_add_output (Exit.blendW x1)
          (ForestWords.Route.output ((Exit.forestW x1).2, (Exit.graph x1, (Exit.forestW x1).1, Exit.routeCap x1), Exit.residualW x1)) e
      rw [add_zero_of_canonical _ hcan]
      change Coordinates.read (Exit.shiftedW x1) e = (Exit.shiftedW x1)[e]
      unfold Coordinates.read; rw [List.getElem?_eq_getElem he2']; rfl
  -- Step D: Immediate consequences for flowOut, feasibleOK, loadW, answers, gradBank, costSum
  have hflowOut_eq : Exit.flowOut c2 = Exit.flowOut x1 := by
    unfold Exit.flowOut; rw [← hlower, hshifted_eq]
  have hmargin_eq : Exit.marginOK c2 = Exit.marginOK x1 := by
    unfold Exit.marginOK; rw [← hedges, hshifted_eq, ← hθeq, ← hcap]
  have hbalW_eq : Exit.balanceW c2 = Exit.balanceW x1 := by
    unfold Exit.balanceW; rw [← hedges, ← hgraph, hshifted_eq]
  have hbal_eq : Exit.balanceOK c2 = Exit.balanceOK x1 := by
    unfold Exit.balanceOK; rw [← hgraph, hbalW_eq, ← hdem]
  have hfeas2 : Exit.feasibleOK c2 = true := by
    unfold Exit.feasibleOK; rw [hmargin_eq, hbal_eq]; exact hfeas1
  have hload_eq : Exit.loadW c2 = Exit.loadW x1 := by
    unfold Exit.loadW; rw [← hedges, ← hgroup, ← hcoeff, hshifted_eq, ← hzeros]
  have hreq_eq : ∀ B, Exit.request c2 B = Exit.request x1 B := fun B => by
    unfold Exit.request Exit.localPoint
    rw [← hbitseq, ← hSeq, ← hweq, ← hblkGrps, hload_eq, ← hαeq, ← hμeq]
  have hans_eq : Exit.answers E ci.store c2 = Exit.answers E ci.store x1 := by
    unfold Exit.answers
    rw [← hblkCnt]
    apply List.map_congr_left
    intro B _
    rw [hreq_eq B]
  have hgrad_eq : Exit.gradBank c2 (Exit.answers E ci.store c2) =
      Exit.gradBank x1 (Exit.answers E ci.store x1) := by
    unfold Exit.gradBank
    rw [← hblkCnt, hans_eq, ← hzeros, ← hSeq, ← hμeq, ← hZeq]
    congr 1; funext bank B
    rw [← hblkGrps B]
  have hcost_eq : Exit.costSum c2 (Exit.answers E ci.store c2) =
      Exit.costSum x1 (Exit.answers E ci.store x1) := by
    unfold Exit.costSum
    rw [hans_eq, ← hSeq, ← hμeq, ← hZeq]
  -- Step E: Price differences match bit-for-bit
  have hprice_diff : ∀ v < (Exit.graph c2).1,
      integer (Coordinates.read (Exit.priceW c2) v) =
        integer (Coordinates.read (Exit.priceW x1) v) -
        integer (Coordinates.read (Exit.priceW x1) 0) := by
    intro v hv
    have hybal_len : (Exit.yBal c2).length = (Exit.graph c2).1 := by
      change ((List.range (collapseRun (rawGraph (ci.toParsed Rpub))).1).map _).length = _
      rw [hc2_k, hrun, List.length_map, List.length_range]
    have hybal_read : ∀ u < (Exit.graph c2).1,
        Coordinates.read (Exit.yBal c2) u = Coordinates.read (Exit.priceW x1) u := by
      intro u hu
      change Coordinates.read ((List.range (collapseRun (rawGraph (ci.toParsed Rpub))).1).map
        (Coordinates.read y1.2.2.1)) u = _
      have hu' : u < (collapseRun (rawGraph (ci.toParsed Rpub))).1 := by
        rw [hrun]; rw [hc2_k] at hu; exact hu
      unfold Coordinates.read
      rw [List.getElem?_eq_getElem (by simp [hu']), List.getElem_map, List.getElem_range]
      dsimp only [Option.getD_some]
      change Coordinates.read (Exit.priceOut x1) u = _
      unfold Exit.priceOut
      rw [hcol1]
      have hu1 : u < (Exit.graph x1).1 := by rw [hgraph]; exact hu
      change Coordinates.read ((List.range (Exit.graph x1).1).map (Coordinates.read (Exit.priceW x1))) u = _
      unfold Coordinates.read
      rw [List.getElem?_eq_getElem (by simp [hu1]), List.getElem_map, List.getElem_range]
      rfl
    have hpr_read : Coordinates.read (Exit.priceW c2) v =
        ExitWords.priceEntry ((Exit.Sg c2, Exit.μ c2, Exit.τNum c2, Exit.τDen c2, Exit.root c2),
          Exit.yBal c2) v := by
      unfold Exit.priceW ExitWords.priceOutput Coordinates.read
      rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range, hybal_len]; exact hv),
        List.getElem_map, List.getElem_range]
      rfl
    rw [hpr_read]
    unfold ExitWords.priceEntry
    dsimp only
    have hSg : Exit.Sg c2 = Exit.μ c2 := rfl
    have htn : Exit.τNum c2 = 1 := rfl
    have htd : Exit.τDen c2 = 1 := rfl
    have hrt : Exit.root c2 = 0 := rfl
    rw [hSg, htn, htd, hrt, mul_one, hybal_read v hv, hybal_read 0 (by rw [hc2_k]; exact hk1)]
    rw [floorParts_scale_same (Exit.μ c2) hμpos, FixedGrid.integer_sub]
  have hred_eq : ∀ e < Exit.edges c2,
      Exit.reducedW c2 (Exit.gradBank c2 (Exit.answers E ci.store c2)) e =
      Exit.reducedW x1 (Exit.gradBank x1 (Exit.answers E ci.store x1)) e := by
    intro e he
    obtain ⟨hu, hv⟩ := hgEnds e he
    unfold Exit.reducedW
    rw [← hgraph, ← hcoeff, hgrad_eq, ← hgroup, ← hαeq]
    apply congrArg (FixedGrid.sub _)
    apply congrArg (FixedGrid.scale _)
    apply sub_eq_of_integer_eq
    rw [hgraph, hprice_diff _ hv, hprice_diff _ hu]
    ring
  have hgapSum_eq : Exit.gapSum c2 (Exit.gradBank c2 (Exit.answers E ci.store c2)) =
      Exit.gapSum x1 (Exit.gradBank x1 (Exit.answers E ci.store x1)) :=
    gapSum_congr c2 x1 _ _ hedges.symm hshifted_eq hcap.symm hred_eq
  have htest_eq : Exit.testW c2
      (Exit.gapSum c2 (Exit.gradBank c2 (Exit.answers E ci.store c2)))
      (Exit.costSum c2 (Exit.answers E ci.store c2)) =
    Exit.testW x1
      (Exit.gapSum x1 (Exit.gradBank x1 (Exit.answers E ci.store x1)))
      (Exit.costSum x1 (Exit.answers E ci.store x1)) := by
    unfold Exit.testW
    rw [← hαeq, ← hμeq, ← hEinveq, hgapSum_eq, ← hedges, hcost_eq, ← hblkCnt, ← hUeq, ← hεeq, ← hδeq]
  have hverd2 : Exit.verdict E ci.store c2 = 1 := by
    unfold Exit.verdict
    dsimp only
    rw [htest_eq, hcost_eq, ← hccEq]
    exact hverd1
  refine ⟨?_, ?_, ?_⟩
  · change (if Exit.feasibleOK c2 then Exit.verdict E ci.store c2 else 0) = 1
    rw [hfeas2, if_pos rfl, hverd2]
  · change Exit.flowOut c2 = Exit.flowOut x1
    exact hflowOut_eq
  · change Exit.μ c2 = Exit.μ x1
    exact hμeq.symm

/-! ## 5. Unconditional soundness of Stage 2 (`stage2_sound_aux`) -/

theorem stage2_sound_aux {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell) (hκ : ci.κ ≤ (2 : ℝ) ^ w.kappaBits)
    (hκp : w.kappaPow = 2 ^ w.kappaBits) (hW0 : w.widthBase = ci.W₀)
    (flowOut priceW : List Parts)
    (dOf : ∀ {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k),
      Σ' d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num),
        d.R = (Rpub : ℝ) ∧ d.ε = ci.net.ε ∧ d.δ = ci.net.δ)
    (hacc : Exit.flag (Exit.exitRun E
      (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2 = 1) :
    let y := (Exit.exitRun E
      (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2
    AcceptsDual ci.inst ci.net.ε ci.net.δ
      (if y.1 = 1 then (1, y.2.2.2, y.2.1, y.2.2.1) else (0, 1, [], [])) := by
  intro y
  set g : ArcRowsWords.Input :=
    (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
  obtain ⟨hk1, hkn, num, hcolLen, hcolSpec, _⟩ := collapse_spec_aux ci.inst.G hm
  obtain ⟨d, hR, hε, hδ⟩ := dOf num
  obtain ⟨hst, hpar, hready, hcolEq⟩ := wideCheckPrep_ready_aux E ci hm Rpub hR2 hRdims hE w
    hEll hB hκ hκp hW0 flowOut priceW num hcolSpec d hR hε hδ
  have hcall_eq : wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW) =
      (ci.store, (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2) :=
    Prod.ext hst rfl
  have hacc' : Exit.flag (Exit.exitRun E
      (ci.store, (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2)).2 = 1 := by
    rw [← hcall_eq]; exact hacc
  obtain ⟨p, hp, hpr⟩ := Exit.exit_sound hready hacc'
  -- Restore feasibility and certification to the original unjoined `ci.inst`
  have hf0 : ci.inst.StrictlyFeasible ci.net.startFlow :=
    ⟨fun e => ⟨div_lt_div_of_pos_right (by exact_mod_cast (ci.valid.interior e).1) ci.valid.U_pos,
      div_lt_div_of_pos_right (by exact_mod_cast (ci.valid.interior e).2) ci.valid.U_pos⟩,
     fun v => by
       change ci.net.graph.inflow (fun e => ci.net.val (ci.net.start e)) v =
         ci.net.val (ci.net.demand v)
       have hb := ci.valid.balance v
       unfold Digraph.inflow NetData.val
       rw [← hb]
       unfold Digraph.inflow
       push_cast
       rw [Finset.sum_div]
       apply Finset.sum_congr rfl
       intro e _
       split_ifs <;> ring⟩
  have hcert0 := BlockInstance.restoreWith_certified hf0 num
    (o := ⟨fun e => Exit.flowVal y e.val, p⟩) (by rwa [hcall_eq] at hp)
  have hprice_eq : (fun v : Fin ci.inst.n => Exit.priceVal y v.val) =
      p ∘ ci.inst.G.collapseWith num := by
    funext v
    have hi : v.val < (Exit.collapse (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2).length := by
      rw [hcolEq, List.length_ofFn]; exact v.isLt
    obtain ⟨hv, he⟩ := hpr v.val hi
    change Exit.priceVal (Exit.exitRun E (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2 v.val = _
    rw [hcall_eq, he]
    apply congrArg p
    apply Fin.ext
    change (Exit.collapse (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2)[v.val] =
      (ci.inst.G.collapseWith num v).val
    simp only [hcolEq, List.getElem_ofFn]
    rfl
  have hcert : ci.inst.Certified ci.net.ε ci.net.δ
      (fun e => Exit.flowVal y e.val) (fun v => Exit.priceVal y v.val) := by
    rw [hprice_eq, ← hε, ← hδ]
    exact hcert0
  have hε0 : 0 ≤ ci.net.ε :=
    div_nonneg (Nat.cast_nonneg _) ci.valid.U_pos.le
  obtain ⟨hfeas, hdual, _⟩ := hcert.sound ci.smooth hε0
  have hy1 : y.1 = 1 := hacc
  rw [if_pos hy1]
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hμpos : 0 < y.2.2.2 := by
    change 0 < Exit.μ (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2
    change 0 < ci.net.U * w.B ^ 120
    exact Nat.mul_pos hUpos (pow_pos hBpos 120)
  have hflen : y.2.1.length = ci.inst.m := by
    change (Exit.flowOut (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2).length = _
    unfold Exit.flowOut
    rw [add_output_len]
    exact hready.static.lower_length
  have hplen : y.2.2.1.length = ci.inst.n := by
    change (Exit.priceOut (wideCheckPrepImpl (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2).length = _
    unfold Exit.priceOut
    rw [List.length_map, hcolEq, List.length_ofFn]
    rfl
  have hflow_match : Output.flow (m := ci.inst.m) (1, y.2.2.2, y.2.1, y.2.2.1) =
      fun e => Exit.flowVal y e.val := by
    funext e
    unfold Output.flow readNumber Exit.flowVal FixedGrid.value FixedGrid.raw Coordinates.read
    rw [List.getD_eq_getElem?_getD]
    rfl
  have hprice_match : Output.price (n := ci.inst.n) (1, y.2.2.2, y.2.1, y.2.2.1) =
      fun v => Exit.priceVal y v.val := by
    funext v
    unfold Output.price readNumber Exit.priceVal FixedGrid.value FixedGrid.raw Coordinates.read
    rw [List.getD_eq_getElem?_getD]
    rfl
  refine ⟨hμpos, hflen, hplen, ?_, ?_⟩
  · rw [hflow_match]; exact hfeas
  · rw [hflow_match, hprice_match]; exact hdual

end BlockFlow.Word.Program.StartupImpl.CheckPrep
