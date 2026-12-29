import BlockFlow.Word.Program.Startup.Tables
import BlockFlow.Word.Program.Startup.CollapseSpec
import BlockFlow.Word.Program.Types
import BlockFlow.Word.Exit

/-! # Shared `Exit.Static`, `Exit.Params`, and `demandBuild` regions & specs

Shared verbatim between Stage 1 (`wideStartup`, with `collapse = List.range k`) and Stage 2
(`wideCheckPrep`, with `collapse = col`), making `ExitStaticMatch` hold by `rfl`! -/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.ExitBuild

open Engine Engine.Library Engine.FixedGrid MachineKit.Control Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program
open BlockFlow.Word.Program.StartupImpl.Collapse
open BlockFlow.Word.Program.StartupImpl.Tables

/-! ## 1. Edge extraction, shifted flow/slack/cap numerators, and demand scatter -/

def rawGraph (x : ParsedCore) : ArcRowsWords.Input :=
  (x.n, x.m, (List.range x.m).map fun e => (Coordinates.read x.edges e).1)

def joinedEdgesOf (x : ParsedCore) (col : List ℕ) : List (ℕ × ℕ) :=
  (List.range x.m).map fun e =>
    let row := Coordinates.read x.edges e
    (Coordinates.read col row.1.1, Coordinates.read col row.1.2)

/-- `(start - lower).toNat` from a `ParsedEdge`. -/
def shiftedStartNum (e : ParsedEdge) : ℕ :=
  (e.2.1.2.2.1 + e.2.1.1.2) - (e.2.1.2.2.2 + e.2.1.1.1)

/-- `(upper - start).toNat` from a `ParsedEdge`. -/
def shiftedSlackNum (e : ParsedEdge) : ℕ :=
  (e.2.1.2.1.1 + e.2.1.2.2.2) - (e.2.1.2.1.2 + e.2.1.2.2.1)

/-- `(upper - lower).toNat` from a `ParsedEdge`. -/
def capRawNum (e : ParsedEdge) : ℕ :=
  (e.2.1.2.1.1 + e.2.1.1.2) - (e.2.1.2.1.2 + e.2.1.1.1)

abbrev DemandIn := ℕ × ℕ × List ParsedEdge × List (ℕ × ℕ) × ℕ

def demandScatterStep (env : DemandIn) (acc : List Parts) (e : ℕ) : List Parts :=
  let uv := Coordinates.read env.2.2.2.1 e
  let s0 := shiftedStartNum (Coordinates.read env.2.2.1 e) * env.2.2.2.2
  let acc1 := acc.set uv.2 (FixedGrid.add (Coordinates.read acc uv.2) (s0, 0))
  acc1.set uv.1 (FixedGrid.sub (Coordinates.read acc1 uv.1) (s0, 0))

def demandBuild (env : DemandIn) : List Parts :=
  (List.range env.2.1).foldl (demandScatterStep env) (List.replicate env.1 (0, 0))

private def demandBuildPlan : Algorithm demandBuild :=
  ((Algorithm.appendRowsDefault Parts (fun env : DemandIn => env.1)).thenDo
    ((Algorithm.rangeFoldKeeping demandScatterStep).prepare
      (fun z : DemandIn × List Parts => (z.1.2.1, z.1, z.2)))).map Prod.snd

def demandBuildFee (env : DemandIn) : ℕ := env.1 + 4 * env.2.1 + 10

private theorem demandBuildPlan_cost (env : DemandIn) :
    demandBuildPlan.cost env ≤ demandBuildFee env := by
  change (env.1 + 1 + (1 + (2 * env.2.1 + 3 + 1))) + 1 ≤ demandBuildFee env
  unfold demandBuildFee
  omega

private local instance : Growth demandBuildFee := by
  unfold demandBuildFee; infer_instance

set_option maxHeartbeats 8000000 in
-- Compiling demand scatter pass into a moving region.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def demandBuildCode := compile_moving_region(demandBuildPlan.kernel)

noncomputable def demandBuildRegion : VerifiedRegion demandBuild :=
  VerifiedRegion.ofBound demandBuildPlan demandBuildCode demandBuildFee demandBuildPlan_cost

theorem demandBuildRegion_cost (env : DemandIn) :
    demandBuildRegion.plan.cost env ≤ env.1 + 4 * env.2.1 + 10 := by
  rw [demandBuildRegion, VerifiedRegion.ofBound_cost]
  rfl

/-! ## 2. Shared `Exit.Static` builder & compiled region -/

abbrev ExitStaticIn := ParsedCore × ℕ × ℕ × List (ℕ × ℕ) × List ℕ

def exitStaticBuild (z : ExitStaticIn) : Exit.Static :=
  let x := z.1
  let B120 := z.2.1
  let k := z.2.2.1
  let jEdges := z.2.2.2.1
  let colOut := z.2.2.2.2
  let grp := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let coeff := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.2
  let cap := (List.range x.m).map fun e => capRawNum (Coordinates.read x.edges e) * B120
  let lo := (List.range x.m).map fun e =>
    FixedGrid.scale B120 (Coordinates.read x.edges e).2.1.1
  let dem := demandBuild (k, x.m, x.edges, jEdges, B120)
  let blkKeys := (List.range x.J).map fun j => Coordinates.read x.blocks j
  let bkt := bucketBuild (x.K, x.J, blkKeys)
  let dir := (List.range x.K).map fun b =>
    (Coordinates.read bkt.2.1 b, Coordinates.read bkt.1 b)
  let zeros := List.replicate x.J (0, 0)
  ((k, x.m, jEdges), grp, coeff, cap, lo, dem, dir, bkt.2.2, colOut, zeros)

private abbrev ExitPreOut :=
  BucketIn ×
  (ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts × List ℕ × List Parts)

private def exitPreFn (z : ExitStaticIn) : ExitPreOut :=
  let x := z.1
  let B120 := z.2.1
  let k := z.2.2.1
  let jEdges := z.2.2.2.1
  let colOut := z.2.2.2.2
  let grp := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.1
  let coeff := (List.range x.m).map fun e => (Coordinates.read x.edges e).2.2.2
  let cap := (List.range x.m).map fun e => capRawNum (Coordinates.read x.edges e) * B120
  let lo := (List.range x.m).map fun e =>
    FixedGrid.scale B120 (Coordinates.read x.edges e).2.1.1
  let dem := demandBuild (k, x.m, x.edges, jEdges, B120)
  let blkKeys := (List.range x.J).map fun j => Coordinates.read x.blocks j
  let zeros := List.replicate x.J (0, 0)
  ((x.K, x.J, blkKeys), ((k, x.m, jEdges), grp, coeff, cap, lo, dem, colOut, zeros))

private def exitPrePlan : Algorithm exitPreFn :=
  let p1 := Algorithm.fillRows (fun z : ExitStaticIn => z.1.m)
    (fun z e => (Coordinates.read z.1.edges e).2.2.1)
  let p2 := Algorithm.fillRows (fun w : ExitStaticIn × List ℕ => w.1.1.m)
    (fun w e => (Coordinates.read w.1.1.edges e).2.2.2)
  let p3 := Algorithm.fillRows (fun w : (ExitStaticIn × List ℕ) × List ℕ => w.1.1.1.m)
    (fun w e => capRawNum (Coordinates.read w.1.1.1.edges e) * w.1.1.2.1)
  let p4 := Algorithm.fillRows (fun w : ((ExitStaticIn × List ℕ) × List ℕ) × List ℕ => w.1.1.1.1.m)
    (fun w e => FixedGrid.scale w.1.1.1.2.1 (Coordinates.read w.1.1.1.1.edges e).2.1.1)
  let p5 := Algorithm.fillRows
    (fun w : (((ExitStaticIn × List ℕ) × List ℕ) × List ℕ) × List Parts => w.1.1.1.1.1.J)
    (fun w j => Coordinates.read w.1.1.1.1.1.blocks j)
  let p6 := Algorithm.appendRowsDefault Parts
    (fun w : ((((ExitStaticIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List ℕ =>
      w.1.1.1.1.1.1.J)
  let p7 := Algorithm.appendRowsDefault Parts
    (fun w : (((((ExitStaticIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List ℕ) × List Parts =>
      w.1.1.1.1.1.1.2.2.1)
  let p8 := (Algorithm.rangeFoldKeeping
    (fun (w : (((((ExitStaticIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List ℕ) × List Parts)
        acc e =>
      let z := w.1.1.1.1.1.1
      demandScatterStep (z.2.2.1, z.1.m, z.1.edges, z.2.2.2.1, z.2.1) acc e)).prepare
    (fun w : ((((((ExitStaticIn × List ℕ) × List ℕ) × List ℕ) × List Parts) × List ℕ) × List Parts) × List Parts =>
      (w.1.1.1.1.1.1.1.1.m, w.1, w.2))
  (((((((p1.thenDo p2).thenDo p3).thenDo p4).thenDo p5).thenDo p6).thenDo p7).thenDo p8).map
    fun w =>
      let z := w.1.1.1.1.1.1.1
      let grp := w.1.1.1.1.1.1.2
      let coeff := w.1.1.1.1.1.2
      let cap := w.1.1.1.1.2
      let lo := w.1.1.1.2
      let blkKeys := w.1.1.2
      let zeros := w.1.2
      ((z.1.K, z.1.J, blkKeys),
       ((z.2.2.1, z.1.m, z.2.2.2.1), grp, coeff, cap, lo, w.2, z.2.2.2.2, zeros))

private def exitPreFee (z : ExitStaticIn) : ℕ :=
  z.2.2.1 + 16 * z.1.m + 4 * z.1.J + 40

private theorem exitPrePlan_cost (z : ExitStaticIn) : exitPrePlan.cost z ≤ exitPreFee z := by
  change (z.1.m + 1 + (2 * z.1.m + 3)) + (z.1.m + 1 + (2 * z.1.m + 3)) +
    (z.1.m + 1 + (2 * z.1.m + 3)) + (z.1.m + 1 + (2 * z.1.m + 3)) +
    (z.1.J + 1 + (2 * z.1.J + 3)) + (z.1.J + 1) + (z.2.2.1 + 1) +
    (1 + (2 * z.1.m + 3 + 1)) + 1 ≤ exitPreFee z
  unfold exitPreFee
  omega

private local instance : Growth exitPreFee := by
  unfold exitPreFee ParsedCore.m ParsedCore.J; infer_instance

set_option maxHeartbeats 8000000 in
-- Compiling the flat edge/demand preparation passes for Exit.Static.
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def exitPreCode := compile_moving_region(exitPrePlan.kernel)

private noncomputable def exitPreRegion : VerifiedRegion exitPreFn :=
  VerifiedRegion.ofBound exitPrePlan exitPreCode exitPreFee exitPrePlan_cost

private abbrev ExitPostIn :=
  BucketOut ×
  (ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts × List ℕ × List Parts)

private def exitPostFn (w : ExitPostIn) : Exit.Static :=
  let dir := (List.range w.1.1.length).map fun b =>
    (Coordinates.read w.1.2.1 b, Coordinates.read w.1.1 b)
  let r := w.2
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, dir, w.1.2.2,
    r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2)

private def exitPostPlan : Algorithm exitPostFn :=
  (Algorithm.fillRows (fun w : ExitPostIn => w.1.1.length)
    (fun w b => (Coordinates.read w.1.2.1 b, Coordinates.read w.1.1 b))).map fun z =>
    let w := z.1
    let r := w.2
    (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, z.2, w.1.2.2,
      r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2)

private def exitPostFee (w : ExitPostIn) : ℕ := 3 * w.1.1.length + 10

private theorem exitPostPlan_cost (w : ExitPostIn) : exitPostPlan.cost w ≤ exitPostFee w := by
  change (w.1.1.length + 1 + (2 * w.1.1.length + 3)) + 1 ≤ exitPostFee w
  unfold exitPostFee
  omega

private local instance : Growth exitPostFee := by
  unfold exitPostFee; infer_instance

set_option maxHeartbeats 4000000 in
-- Compiling the Exit.Static directory assembly pass.
set_option synthInstance.maxHeartbeats 2000000 in
private noncomputable def exitPostCode := compile_moving_region(exitPostPlan.kernel)

private noncomputable def exitPostRegion : VerifiedRegion exitPostFn :=
  VerifiedRegion.ofBound exitPostPlan exitPostCode exitPostFee exitPostPlan_cost

private theorem bucketCounts_len (env : BucketIn) : (bucketCounts env).length = env.1 := by
  suffices h : ∀ r, ((List.range r).foldl (bucketCountStep env) (List.replicate env.1 0)).length = env.1 from
    h env.2.1
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold bucketCountStep
    dsimp only
    split_ifs
    · rw [List.length_set]; exact ih
    · exact ih

noncomputable def exitStaticRegion : VerifiedRegion exitStaticBuild :=
  ((exitPreRegion.thenDo
    (bucketRegion.first
      (ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts × List ℕ × List Parts))).thenDo
    exitPostRegion).congr fun z => by
      unfold exitPostFn exitPreFn exitStaticBuild bucketBuild
      dsimp only
      rw [bucketCounts_len]

theorem exitStaticRegion_cost (z : ExitStaticIn) :
    exitStaticRegion.plan.cost z ≤ z.2.2.1 + 16 * z.1.m + 16 * z.1.J + 15 * z.1.K + 80 := by
  have hcost : exitStaticRegion.plan.cost z =
      exitPreFee z +
        bucketRegion.plan.cost (z.1.K, z.1.J, (List.range z.1.J).map (Coordinates.read z.1.blocks)) +
        exitPostFee (bucketBuild (z.1.K, z.1.J, (List.range z.1.J).map (Coordinates.read z.1.blocks)),
          (exitPreFn z).2) := by
    simp only [exitStaticRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, exitPreRegion, exitPostRegion, VerifiedRegion.ofBound_cost,
      exitPreFn]
  rw [hcost]
  have hb := bucketRegion_cost (z.1.K, z.1.J, (List.range z.1.J).map (Coordinates.read z.1.blocks))
  simp only [List.length_map, List.length_range] at hb
  have hblen : (bucketBuild (z.1.K, z.1.J, (List.range z.1.J).map (Coordinates.read z.1.blocks))).1.length = z.1.K :=
    bucketCounts_len _
  unfold exitPreFee exitPostFee
  rw [hblen]
  omega

/-! ## 3. Shared `Exit.Params` computation (matching `mkExitParams` verbatim) -/

def exitParamsFromBP (x : ParsedCore) (w : WideSeeds) (bp : BPowers) : Exit.Params :=
  let b20 := bp.1.2.2.2
  let b100 := bp.2.1.2.2.1
  let b101 := bp.2.1.2.2.2
  let b120 := bp.2.2.1
  let b161 := bp.2.2.2.1
  let b272 := bp.2.2.2.2.2
  let μ := x.U * b120
  (μ, x.U, w.kappaBits + 161 * w.ell + 1, 2 * w.kappaPow * b161,
   w.widthBase + 125 * w.ell + 4, 4 * μ * b100, 2 * b272,
   b100, x.U, x.eps, x.delta, x.U * b101, 2 * μ * b20)

theorem exitParamsFromBP_eq (x : ParsedCore) (w : WideSeeds) :
    exitParamsFromBP x w (bPowers w.B) =
      let μ := x.U * w.B ^ 120
      (μ, x.U, w.kappaBits + 161 * w.ell + 1, 2 * w.kappaPow * w.B ^ 161,
       w.widthBase + 125 * w.ell + 4, 4 * μ * w.B ^ 100, 2 * w.B ^ 272,
       w.B ^ 100, x.U, x.eps, x.delta, x.U * w.B ^ 101, 2 * μ * w.B ^ 20) := rfl

/-! ## 4. Mathematical correctness lemmas -/

theorem shiftedStartNum_eq {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) (e : Fin ci.net.m) :
    (shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) =
      ci.net.start e - ci.net.lower e := by
  have hlt := (ci.valid.interior e).1
  simp only [CoreInstance.toParsed, ParsedCore.edges, Coordinates.read, List.getElem?_ofFn,
    dif_pos e.isLt, Option.getD_some, shiftedStartNum]
  have hge : (-ci.net.start e).toNat + (ci.net.lower e).toNat ≤
      (ci.net.start e).toNat + (-ci.net.lower e).toNat := by omega
  rw [Nat.cast_sub hge]
  omega

theorem shiftedSlackNum_eq {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) (e : Fin ci.net.m) :
    (shiftedSlackNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) =
      ci.net.upper e - ci.net.start e := by
  have hlt := (ci.valid.interior e).2
  simp only [CoreInstance.toParsed, ParsedCore.edges, Coordinates.read, List.getElem?_ofFn,
    dif_pos e.isLt, Option.getD_some, shiftedSlackNum]
  have hge : (-ci.net.upper e).toNat + (ci.net.start e).toNat ≤
      (ci.net.upper e).toNat + (-ci.net.start e).toNat := by omega
  rw [Nat.cast_sub hge]
  omega

theorem capRawNum_eq {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) (e : Fin ci.net.m) :
    (capRawNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℤ) =
      ci.net.upper e - ci.net.lower e := by
  have h1 := (ci.valid.interior e).1
  have h2 := (ci.valid.interior e).2
  simp only [CoreInstance.toParsed, ParsedCore.edges, Coordinates.read, List.getElem?_ofFn,
    dif_pos e.isLt, Option.getD_some, capRawNum]
  have hge : (-ci.net.upper e).toNat + (ci.net.lower e).toNat ≤
      (ci.net.upper e).toNat + (-ci.net.lower e).toNat := by omega
  rw [Nat.cast_sub hge]
  omega

theorem rawGraph_eq {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) :
    rawGraph (ci.toParsed Rpub) =
      (ci.net.n, ci.net.m, List.ofFn fun e : Fin ci.net.m => ((ci.net.tail e).val, (ci.net.head e).val)) := by
  unfold rawGraph
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.ext_getElem
  · simp [CoreInstance.toParsed, ParsedCore.m]
  · intro i hi hj
    have he : i < ci.net.m := by simpa using hj
    simp [CoreInstance.toParsed, ParsedCore.edges, Coordinates.read, List.getElem?_ofFn, he]

theorem joinedEdgesOf_eq {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (col : List ℕ)
    (hcol : ∀ u : Fin ci.net.n, col.getD u.val 0 = (ci.inst.G.collapseWith num u).val) :
    joinedEdgesOf (ci.toParsed Rpub) col =
      List.ofFn fun e : Fin ci.net.m =>
        (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
         ((ci.inst.joinWith ci.net.startFlow num).G.head e).val) := by
  apply List.ext_getElem
  · simp [joinedEdgesOf, CoreInstance.toParsed, ParsedCore.m]
  · intro i hi hj
    have he : i < ci.net.m := by simpa using hj
    let e : Fin ci.net.m := ⟨i, he⟩
    have hread_col : ∀ u : Fin ci.net.n, Coordinates.read col u.val = (ci.inst.G.collapseWith num u).val := by
      intro u
      simpa [Coordinates.read, List.getD_eq_getElem?_getD] using hcol u
    simp only [joinedEdgesOf, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      CoreInstance.toParsed, ParsedCore.edges, Coordinates.read, List.getElem?_ofFn, dif_pos he,
      Option.getD_some]
    change (Coordinates.read col (ci.net.tail e).val, Coordinates.read col (ci.net.head e).val) = _
    rw [hread_col (ci.net.tail e), hread_col (ci.net.head e)]
    rfl

private theorem canonical_add (a b : Parts) :
    (FixedGrid.add a b).1 = 0 ∨ (FixedGrid.add a b).2 = 0 := by
  unfold FixedGrid.add FixedGrid.normalize
  dsimp only
  omega

private theorem canonical_sub (a b : Parts) :
    (FixedGrid.sub a b).1 = 0 ∨ (FixedGrid.sub a b).2 = 0 := by
  unfold FixedGrid.sub FixedGrid.normalize
  dsimp only
  omega

private theorem mem_set_or {α : Type} (xs : List α) (i : ℕ) (v p : α)
    (hp : p ∈ xs.set i v) : p ∈ xs ∨ p = v := by
  rw [List.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  by_cases hji : j = i
  · right; subst hji; simp [List.getElem_set_self]
  · left
    rw [List.getElem_set_ne (Ne.symm hji)]
    exact List.getElem_mem (by simpa using hj)

private theorem read_parts_set (xs : List Parts) (i j : ℕ) (v : Parts) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) j = if j = i then v else Coordinates.read xs j := by
  unfold Coordinates.read
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

private theorem read_parts_rep0 (k i : ℕ) :
    Coordinates.read (List.replicate k (0, 0)) i = (0, 0) := by
  unfold Coordinates.read
  by_cases h : i < k <;> simp [h] <;> rfl

private theorem raw_eq_integer_cast (p : Parts) :
    FixedGrid.raw p = (FixedGrid.integer p : ℝ) := by
  unfold FixedGrid.raw FixedGrid.integer
  push_cast
  ring

theorem demandBuild_spec {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (scale : ℕ) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
    let dem := demandBuild (k, I.m, (ci.toParsed Rpub).edges, jEdges, scale)
    dem.length = k ∧
    (∀ p ∈ dem, p.1 = 0 ∨ p.2 = 0) ∧
    (∀ v : Fin k,
      integer (Coordinates.read dem v.val) =
        (scale : ℤ) * I.G.inflow (fun e => ci.net.start e - ci.net.lower e) v) ∧
    (∀ v : Fin k,
      (Coordinates.read dem v.val).1 ≤ scale * (I.m * (2 * ci.net.U ^ 2)) ∧
      (Coordinates.read dem v.val).2 ≤ scale * (I.m * (2 * ci.net.U ^ 2))) := by
  intro I jEdges dem
  let env : DemandIn := (k, I.m, (ci.toParsed Rpub).edges, jEdges, scale)
  have hfold : ∀ r ≤ I.m,
      let acc := (List.range r).foldl (demandScatterStep env) (List.replicate k (0, 0))
      acc.length = k ∧
      (∀ p ∈ acc, p.1 = 0 ∨ p.2 = 0) ∧
      (∀ v : Fin k,
        integer (Coordinates.read acc v.val) =
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.m => e.val < r),
            ((if I.G.head e = v then (scale : ℤ) * (ci.net.start e - ci.net.lower e) else 0) -
             (if I.G.tail e = v then (scale : ℤ) * (ci.net.start e - ci.net.lower e) else 0))) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, fun p hp => by simp [List.mem_replicate] at hp; left; rw [hp.2], fun v => ?_⟩
      simp [read_parts_rep0]
    | succ r ih =>
      intro hr
      obtain ⟨hlen, hcan, hint⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (demandScatterStep env) (List.replicate k (0, 0))
      have hr' : r < I.m := Nat.lt_of_succ_le hr
      let er : Fin I.m := ⟨r, hr'⟩
      have huv : Coordinates.read jEdges r = ((I.G.tail er).val, (I.G.head er).val) := by
        simp [jEdges, Coordinates.read, List.getElem?_ofFn, hr', er]
      have hs0 : ((shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges r) * scale : ℕ) : ℤ) =
          (scale : ℤ) * (ci.net.start er - ci.net.lower er) := by
        rw [Nat.cast_mul, shiftedStartNum_eq ci Rpub er, mul_comm]
      unfold demandScatterStep
      dsimp only [env]
      rw [huv]
      set s0 := shiftedStartNum (Coordinates.read (ci.toParsed Rpub).edges r) * scale
      set acc1 := acc.set (I.G.head er).val (FixedGrid.add (Coordinates.read acc (I.G.head er).val) (s0, 0))
      have hlen1 : acc1.length = k := by simp [acc1, hlen]
      refine ⟨by simp [hlen1], ?_, ?_⟩
      · intro p hp
        rcases mem_set_or _ _ _ _ hp with h1 | rfl
        · rcases mem_set_or _ _ _ _ h1 with h2 | rfl
          · exact hcan p h2
          · exact canonical_add _ _
        · exact canonical_sub _ _
      · intro v
        rw [read_parts_set acc1 (I.G.tail er).val v.val _ (by rw [hlen1]; exact (I.G.tail er).isLt)]
        have hread1 : integer (Coordinates.read acc1 v.val) =
            integer (Coordinates.read acc v.val) +
              (if I.G.head er = v then (s0 : ℤ) else 0) := by
          rw [read_parts_set acc (I.G.head er).val v.val _ (by rw [hlen]; exact (I.G.head er).isLt)]
          by_cases hh : v.val = (I.G.head er).val
          · have hh' : I.G.head er = v := Fin.ext hh.symm
            rw [if_pos hh, if_pos hh', integer_add, hh']
            simp [integer]
          · have hh' : I.G.head er ≠ v := fun h => hh (congrArg Fin.val h).symm
            rw [if_neg hh, if_neg hh', add_zero]
        have hread2 : integer (Coordinates.read
              (acc1.set (I.G.tail er).val (FixedGrid.sub (Coordinates.read acc1 (I.G.tail er).val) (s0, 0))) v.val) =
            integer (Coordinates.read acc1 v.val) -
              (if I.G.tail er = v then (s0 : ℤ) else 0) := by
          rw [read_parts_set acc1 (I.G.tail er).val v.val _ (by rw [hlen1]; exact (I.G.tail er).isLt)]
          by_cases ht : v.val = (I.G.tail er).val
          · have ht' : I.G.tail er = v := Fin.ext ht.symm
            rw [if_pos ht, if_pos ht', FixedGrid.integer_sub, ht']
            simp [integer]
          · have ht' : I.G.tail er ≠ v := fun h => ht (congrArg Fin.val h).symm
            rw [if_neg ht, if_neg ht', sub_zero]
        -- Combine
        have hcomb : integer (if v.val = (I.G.tail er).val
              then FixedGrid.sub (Coordinates.read acc1 (I.G.tail er).val) (s0, 0)
              else Coordinates.read acc1 v.val) =
            integer (Coordinates.read acc v.val) +
              ((if I.G.head er = v then (scale : ℤ) * (ci.net.start er - ci.net.lower er) else 0) -
               (if I.G.tail er = v then (scale : ℤ) * (ci.net.start er - ci.net.lower er) else 0)) := by
          have h2' := hread2
          rw [read_parts_set acc1 (I.G.tail er).val v.val _ (by rw [hlen1]; exact (I.G.tail er).isLt)] at h2'
          rw [h2', hread1, ← hs0]
          ring
        rw [hcomb, hint v]
        have hfilt : Finset.univ.filter (fun e : Fin I.m => e.val < r + 1) =
            insert er (Finset.univ.filter (fun e : Fin I.m => e.val < r)) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro he
            by_cases hre : e = er
            · exact Or.inl hre
            · right; have : e.val ≠ r := fun h => hre (Fin.ext h); omega
          · rintro (rfl | he)
            · exact Nat.lt_succ_self _
            · omega
        have hnotmem : er ∉ Finset.univ.filter (fun e : Fin I.m => e.val < r) := by
          simp [er]
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  obtain ⟨hlen, hcan, hint⟩ := hfold I.m le_rfl
  have hint' : ∀ v : Fin k,
      integer (Coordinates.read dem v.val) =
        (scale : ℤ) * I.G.inflow (fun e => ci.net.start e - ci.net.lower e) v := by
    intro v
    have h := hint v
    have hall : Finset.univ.filter (fun e : Fin I.m => e.val < I.m) = Finset.univ := by
      ext e; simp [e.isLt]
    rw [hall] at h
    change integer (Coordinates.read dem v.val) = _ at h
    rw [h]
    unfold Digraph.inflow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hlen' : dem.length = k := hlen
  refine ⟨hlen', hcan, hint', fun v => ?_⟩
  have hmem : Coordinates.read dem v.val ∈ dem := by
    unfold Coordinates.read
    have hv : v.val < dem.length := by rw [hlen']; exact v.isLt
    rw [List.getElem?_eq_getElem hv]
    exact List.getElem_mem hv
  have hcv := hcan _ hmem
  have habs : |integer (Coordinates.read dem v.val)| ≤ ((scale * (I.m * (2 * ci.net.U ^ 2)) : ℕ) : ℤ) := by
    rw [hint' v, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hin : |I.G.inflow (fun e => ci.net.start e - ci.net.lower e) v| ≤
        (I.m : ℤ) * (2 * (ci.net.U : ℤ) ^ 2) := by
      unfold Digraph.inflow
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ e : Fin I.m,
          |(if I.G.head e = v then ci.net.start e - ci.net.lower e else 0) -
           (if I.G.tail e = v then ci.net.start e - ci.net.lower e else 0)| ≤
          2 * (ci.net.U : ℤ) ^ 2 := by
        intro e
        have hlo := (ci.valid.interior e).1
        have hhi := (ci.valid.interior e).2
        have hlo_b : (ci.net.lower e).natAbs ≤ ci.net.U ^ 2 := ci.valid.lower_small e
        have hhi_b : (ci.net.upper e).natAbs ≤ ci.net.U ^ 2 := ci.valid.upper_small e
        have hdiff_pos : 0 ≤ ci.net.start e - ci.net.lower e := by omega
        have hdiff_le : ci.net.start e - ci.net.lower e ≤ 2 * (ci.net.U : ℤ) ^ 2 := by
          have h1 : ci.net.upper e ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) :=
            Int.le_natAbs.trans (by exact_mod_cast hhi_b)
          have h2 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by
            have hna : ((ci.net.lower e).natAbs : ℤ) ≤ ((ci.net.U ^ 2 : ℕ) : ℤ) := by exact_mod_cast hlo_b
            omega
          push_cast at h1 h2
          omega
        split_ifs
        · simp [abs_zero]
        · rw [sub_zero, abs_of_nonneg hdiff_pos]; exact hdiff_le
        · rw [zero_sub, abs_neg, abs_of_nonneg hdiff_pos]; exact hdiff_le
        · simp [abs_zero]
      calc ∑ e : Fin I.m, _
          ≤ ∑ _e : Fin I.m, (2 * (ci.net.U : ℤ) ^ 2) := Finset.sum_le_sum fun e _ => hterm e
        _ = (I.m : ℤ) * (2 * (ci.net.U : ℤ) ^ 2) := by simp
    push_cast
    exact mul_le_mul_of_nonneg_left hin (Int.natCast_nonneg _)
  unfold integer at habs
  rcases hcv with h1 | h2
  · rw [h1] at habs
    have : (Coordinates.read dem v.val).2 ≤ scale * (I.m * (2 * ci.net.U ^ 2)) := by
      have hle : ((Coordinates.read dem v.val).2 : ℤ) ≤
          ((scale * (I.m * (2 * ci.net.U ^ 2)) : ℕ) : ℤ) := by
        simpa [abs_neg] using habs
      exact_mod_cast hle
    omega
  · rw [h2] at habs
    have : (Coordinates.read dem v.val).1 ≤ scale * (I.m * (2 * ci.net.U ^ 2)) := by
      have hle : ((Coordinates.read dem v.val).1 : ℤ) ≤
          ((scale * (I.m * (2 * ci.net.U ^ 2)) : ℕ) : ℤ) := by
        simpa using habs
      exact_mod_cast hle
    omega

theorem demandBuild_value {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) {scale : ℕ} (hscale : 0 < scale) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
    let dem := demandBuild (k, I.m, (ci.toParsed Rpub).edges, jEdges, scale)
    ∀ v : Fin k, FixedGrid.value (ci.net.U * scale) (Coordinates.read dem v.val) = I.shiftedDemand v := by
  intro I jEdges dem v
  have hint := (demandBuild_spec ci Rpub num scale).2.2.1 v
  have hUpos : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  have hspos : (0 : ℝ) < scale := by exact_mod_cast hscale
  unfold FixedGrid.value
  rw [raw_eq_integer_cast, hint]
  push_cast
  have hsd : I.shiftedDemand v =
      (I.G.inflow (fun e => ci.net.start e - ci.net.lower e) v : ℝ) / ci.net.U := by
    unfold BlockInstance.shiftedDemand
    change I.G.inflow ci.net.startFlow v - I.G.inflow I.lower v = _
    unfold Digraph.inflow
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    change ((if I.G.head e = v then (ci.net.start e : ℝ) / ci.net.U else 0) -
            (if I.G.tail e = v then (ci.net.start e : ℝ) / ci.net.U else 0)) -
           ((if I.G.head e = v then (ci.net.lower e : ℝ) / ci.net.U else 0) -
            (if I.G.tail e = v then (ci.net.lower e : ℝ) / ci.net.U else 0)) = _
    split_ifs <;> ring
  rw [hsd]
  have hcast : ((I.G.inflow (fun e => ci.net.start e - ci.net.lower e) v : ℤ) : ℝ) =
      I.G.inflow (fun e => (ci.net.start e : ℝ) - (ci.net.lower e : ℝ)) v := by
    unfold Digraph.inflow
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> push_cast <;> ring
  rw [hcast]
  field_simp [hUpos.ne', hspos.ne']

private theorem read_map_range {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (hi : i < n) :
    Coordinates.read ((List.range n).map f) i = f i := by
  unfold Coordinates.read
  rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_map, List.getElem_range]
  rfl

private theorem read_cast_list (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    Coordinates.read (xs.map (Nat.cast : ℕ → ℝ)) i = ((Coordinates.read xs i : ℕ) : ℝ) := by
  unfold Coordinates.read
  rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_map, List.getElem?_eq_getElem hi]
  rfl

private theorem read_lift_nat (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    Coordinates.read ((xs : List ℝ)) i = ((Coordinates.read xs i : ℕ) : ℝ) := by
  have h : (xs : List ℝ) = xs.map (Nat.cast : ℕ → ℝ) := by
    clear hi
    induction xs with
    | nil => rfl
    | cons a l ih =>
      show (do let x ← a :: l; pure (x : ℝ)) = (a : ℝ) :: l.map Nat.cast
      simp [List.bind_eq_flatMap]
      exact ih
  rw [h]
  exact read_cast_list xs i hi

theorem exitStaticBuild_staticRep {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (Rpub : ℕ) (w : WideSeeds)
    (hB : 0 < w.B) (colOut : List ℕ) (hcolOut : ∀ v ∈ colOut, v < k)
    (params : Exit.Params) (hμ : params.1 = ci.net.U * w.B ^ 120) (hα : params.2.1 = ci.net.U) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
    let static := exitStaticBuild (ci.toParsed Rpub, w.B ^ 120, k, jEdges, colOut)
    Exit.StaticRep I ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩
      (Exit.baseCall static params) := by
  intro I jEdges static
  have hB120 : 0 < w.B ^ 120 := pow_pos hB 120
  have hUpos : (0 : ℝ) < ci.net.U := ci.valid.U_pos
  have hB120R : (0 : ℝ) < (w.B ^ 120 : ℕ) := by exact_mod_cast hB120
  -- Bucket spec for block directory & members
  set blkKeys := (List.range ci.J).map (Coordinates.read (ci.toParsed Rpub).blocks)
  have hblkKeys_read : ∀ (j : ℕ) (hj : j < ci.J), Coordinates.read blkKeys j = (ci.block ⟨j, hj⟩).val := by
    intro j hj
    rw [read_map_range _ hj]
    unfold Coordinates.read
    rw [List.getElem?_eq_getElem (by simp [CoreInstance.toParsed, ParsedCore.blocks, hj])]
    simp [CoreInstance.toParsed, ParsedCore.blocks]
  have hblkKeys_lt : ∀ j < ci.J, Coordinates.read blkKeys j < ci.K := by
    intro j hj
    rw [hblkKeys_read j hj]
    exact (ci.block ⟨j, hj⟩).isLt
  obtain ⟨hcnt_len, hoff_len, hflat_len, hbkt⟩ := bucketBuild_spec ci.K ci.J blkKeys hblkKeys_lt
  have hgraph : Exit.graph (Exit.baseCall static params) =
      ArcRowsWords.sourceInput (Concrete.graphInput I.G) := by
    unfold Exit.graph Exit.baseCall static exitStaticBuild
    unfold ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput Concrete.graphInput
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply List.ext_getElem
    · simp [jEdges]
    · intro i hi hj
      simp [jEdges, Euler.Input.graph]
  have hread_edge : ∀ e : Fin I.m,
      Coordinates.read (ci.toParsed Rpub).edges e.val =
        (((ci.net.tail e).val, (ci.net.head e).val),
         (((ci.net.lower e).toNat, (-ci.net.lower e).toNat),
          ((ci.net.upper e).toNat, (-ci.net.upper e).toNat),
          ((ci.net.start e).toNat, (-ci.net.start e).toNat)),
         (ci.group e).val, ci.coeff e) := by
    intro e
    unfold Coordinates.read
    rw [List.getElem?_eq_getElem (by simp only [CoreInstance.toParsed, ParsedCore.edges, List.length_ofFn]; exact e.isLt)]
    simp [CoreInstance.toParsed, ParsedCore.edges]
  refine
    { graph := ⟨Concrete.graphInput I.G, Concrete.graphInput_eq I.G, hgraph⟩
      group_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      group := fun e => by
        have he : e.val < ci.net.m := e.isLt
        change Coordinates.read ((List.range ci.net.m).map fun e =>
          (Coordinates.read (ci.toParsed Rpub).edges e).2.2.1) e.val = (ci.group e).val
        rw [read_map_range _ he, hread_edge e]
      coeff_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      coeff := fun e => by
        have he : e.val < ci.net.m := e.isLt
        unfold Exit.coeffNum Exit.α Exit.baseCall static exitStaticBuild
        dsimp only
        rw [read_lift_nat _ e.val (by simp [CoreInstance.toParsed, ParsedCore.m, he])]
        rw [read_map_range _ (show e.val < (ci.toParsed Rpub).m from he), hread_edge e, hα]
        rfl
      cap_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      cap := fun e => by
        have he : e.val < ci.net.m := e.isLt
        unfold Exit.capNum Exit.μ Exit.baseCall static exitStaticBuild
        dsimp only
        rw [read_lift_nat _ e.val (by simp [CoreInstance.toParsed, ParsedCore.m, he])]
        rw [read_map_range _ (show e.val < (ci.toParsed Rpub).m from he), hμ]
        have hcap := capRawNum_eq ci Rpub e
        have hcapR : (capRawNum (Coordinates.read (ci.toParsed Rpub).edges e.val) : ℝ) =
            (ci.net.upper e : ℝ) - (ci.net.lower e : ℝ) := by exact_mod_cast hcap
        change ((capRawNum (Coordinates.read (ci.toParsed Rpub).edges e.val) * w.B ^ 120 : ℕ) : ℝ) /
          ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) =
            (ci.net.upper e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U
        push_cast
        rw [hcapR]
        field_simp [hUpos.ne', hB120R.ne']
      lower_length := by
        change ((List.range ci.net.m).map _).length = ci.net.m
        simp
      lower := fun e => by
        have he : e.val < ci.net.m := e.isLt
        change FixedGrid.value params.1 (Coordinates.read ((List.range ci.net.m).map fun e =>
          FixedGrid.scale (w.B ^ 120) (Coordinates.read (ci.toParsed Rpub).edges e).2.1.1) e.val) = I.lower e
        rw [read_map_range _ he, hread_edge e, hμ]
        dsimp only
        unfold FixedGrid.value
        rw [raw_eq_integer_cast, FixedGrid.integer_scale]
        have hlo_int : integer ((ci.net.lower e).toNat, (-ci.net.lower e).toNat) = ci.net.lower e := by
          unfold integer; omega
        rw [hlo_int]
        change ((w.B ^ 120 * ci.net.lower e : ℤ) : ℝ) / ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) =
          (ci.net.lower e : ℝ) / ci.net.U
        push_cast
        field_simp [hUpos.ne', hB120R.ne']
      demand_length := (demandBuild_spec ci Rpub num (w.B ^ 120)).1
      demand := fun v => by
        change FixedGrid.value params.1 _ = I.shiftedDemand v
        rw [hμ]
        exact demandBuild_value ci Rpub num hB120 v
      count := by
        change ((List.range ci.K).map _).length = ci.family.K
        rw [List.length_map, List.length_range, ci.view.count]
        rfl
      blocks := fun B => by
        let B' : Fin ci.K := Fin.cast ci.view.count B
        obtain ⟨hbcnt, _, hbmap⟩ := hbkt B'.val B'.isLt
        have hdir : Coordinates.read (Exit.directory (Exit.baseCall static params)) B.val =
            (Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).2.1 B'.val,
             Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).1 B'.val) := by
          change Coordinates.read ((List.range ci.K).map _) B'.val = _
          exact read_map_range _ B'.isLt
        unfold Exit.blockGroups
        rw [hdir]
        dsimp only
        have hbg : (List.range (Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).1 B'.val)).map
            (fun t => Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).2.2
              (Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).2.1 B'.val + t)) =
            (List.range ci.J).filter (fun i => decide (Coordinates.read blkKeys i = B'.val)) := hbmap
        change (List.range _).map (fun t => Coordinates.read (bucketBuild (ci.K, ci.J, blkKeys)).2.2 _) = _
        rw [hbg, ci.view_asc B]
        have hfinRange_val : (List.finRange ci.J).map Fin.val = List.range ci.J := by
          apply List.ext_getElem <;> simp
        -- Show `(List.range ci.J).filter (blkKeys[i] = B') = List.ofFn (fun t => (member ci.block B' t).val)`.
        have hfilt_eq : (List.range ci.J).filter (fun i => decide (Coordinates.read blkKeys i = B'.val)) =
            ((List.finRange ci.J).filter (fun j => decide (ci.block j = B'))).map Fin.val := by
          rw [← hfinRange_val, List.filter_map]
          congr 1
          apply List.filter_congr
          intro j _
          simp [hblkKeys_read j.val j.isLt, Fin.ext_iff]
        rw [hfilt_eq]
        -- Both are strictly increasing lists of `Fin ci.J` values with the exact same underlying `Finset`!
        have hsorted1 : (((List.finRange ci.J).filter (fun j => decide (ci.block j = B'))).map Fin.val).Pairwise (· < ·) := by
          have hfr : ((List.finRange ci.J).map Fin.val).Pairwise (· < ·) := by
            rw [hfinRange_val]; exact List.pairwise_lt_range
          have hsub : List.Sublist
              (((List.finRange ci.J).filter (fun j => decide (ci.block j = B'))).map Fin.val)
              ((List.finRange ci.J).map Fin.val) := (List.filter_sublist).map _
          exact hfr.sublist hsub
        have hsorted2 : (List.ofFn fun t => (member ci.block B' t).val).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.getElem_ofFn]
          exact ((members ci.block B').orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
        apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
          hsorted1 hsorted2
        apply (List.perm_ext_iff_of_nodup (hsorted1.imp ne_of_lt) (hsorted2.imp ne_of_lt)).mpr
        intro a
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_ofFn]
        constructor
        · rintro ⟨j, hjB, rfl⟩
          have hjmem : j ∈ members ci.block B' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩
          obtain ⟨t, ht⟩ := ((members ci.block B').orderIsoOfFin rfl).surjective ⟨j, hjmem⟩
          exact ⟨t, congrArg (fun x => x.1.val) ht⟩
        · rintro ⟨t, rfl⟩
          have htmem : member ci.block B' t ∈ members ci.block B' :=
            Finset.orderEmbOfFin_mem _ rfl t
          exact ⟨member ci.block B' t, (Finset.mem_filter.mp htmem).2, rfl⟩
      collapse := hcolOut
      zeros := rfl }

theorem exitParams_scalesOK {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (Rpub : ℕ) (hR : d.R = (Rpub : ℝ)) (hε : d.ε = ci.net.ε) (hδ : d.δ = ci.net.δ)
    (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell) (hκ : ci.κ ≤ (2 : ℝ) ^ w.kappaBits)
    (hκp : w.kappaPow = 2 ^ w.kappaBits) (hW0 : w.widthBase = ci.W₀)
    (static : Exit.Static) :
    let params := exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B)
    Exit.ScalesOK d.R d.ε d.δ ci.κ ci.W₀ (Exit.baseCall static params) := by
  intro params
  have hBreal : BlockFlow.Gen.dyadicScale d.R = (w.B : ℝ) := by
    rw [hR]
    change (2 : ℝ) ^ BlockFlow.Gen.scaleBits (Rpub : ℝ) = (w.B : ℝ)
    rw [← hEll, hB]; norm_cast
  have hB2 : (2 : ℝ) ≤ (w.B : ℝ) := by
    rw [← hBreal, hR]
    exact (show (2 : ℝ) ≤ Rpub by exact_mod_cast hR2).trans (BlockFlow.Gen.le_dyadicScale (Rpub : ℝ))
  have hB1 : (1 : ℝ) ≤ (w.B : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (w.B : ℝ) := by linarith
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hUleB : (ci.net.U : ℝ) ≤ (w.B : ℝ) := by
    rw [← hBreal, hR]
    exact (show (ci.net.U : ℝ) ≤ Rpub by exact_mod_cast (show ci.net.U ≤ Rpub by omega)).trans
      (BlockFlow.Gen.le_dyadicScale (Rpub : ℝ))
  have hUR1 : (1 : ℝ) ≤ ci.net.U := by exact_mod_cast hUpos
  refine
    { α_pos := hUpos
      grid := by
        change BlockFlow.Gen.dyadicScale d.R ^ 120 ≤ ((ci.net.U * w.B ^ 120 : ℕ) : ℝ)
        rw [hBreal]; push_cast
        exact le_mul_of_one_le_left (by positivity) hUR1
      bits_pos := by change 1 ≤ w.kappaBits + 161 * w.ell + 1; omega
      scale := by
        change 2 * w.kappaPow * w.B ^ 161 =
          BlockFlow.Applications.Circuit.Precision.scale (w.kappaBits + 161 * w.ell + 1)
        unfold BlockFlow.Applications.Circuit.Precision.scale
        rw [hκp, hB, ← pow_mul, Nat.mul_comm w.ell 161]
        ring
      precision := by
        change ci.κ * BlockFlow.Gen.dyadicScale d.R ^ 161 ≤ (2 : ℝ) ^ (w.kappaBits + 161 * w.ell + 1)
        rw [hBreal, hB]
        push_cast
        rw [← pow_mul, Nat.mul_comm w.ell 161, pow_succ, pow_add]
        have h1 := mul_le_mul_of_nonneg_right hκ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (161 * w.ell))
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w.kappaBits * (2 : ℝ) ^ (161 * w.ell) by positivity]
      width_low := by change ci.W₀ ≤ w.widthBase + 125 * w.ell + 4; omega
      width_high := by
        change (ci.net.U : ℝ) * ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) * BlockFlow.Gen.dyadicScale d.R ^ 3 ≤
          (2 : ℝ) ^ (w.widthBase + 125 * w.ell + 4)
        rw [hBreal]; push_cast
        have h1 : (ci.net.U : ℝ) * ((ci.net.U : ℝ) * (w.B : ℝ) ^ 120) * (w.B : ℝ) ^ 3 ≤
            (w.B : ℝ) ^ 125 := by
          have hU2 : (ci.net.U : ℝ) * ci.net.U ≤ (w.B : ℝ) * w.B :=
            mul_le_mul hUleB hUleB (Nat.cast_nonneg _) hBpos.le
          have hpow : (w.B : ℝ) ^ 125 = ((w.B : ℝ) * w.B) * ((w.B : ℝ) ^ 120 * (w.B : ℝ) ^ 3) := by ring
          rw [hpow, show (ci.net.U : ℝ) * ((ci.net.U : ℝ) * (w.B : ℝ) ^ 120) * (w.B : ℝ) ^ 3 =
            ((ci.net.U : ℝ) * ci.net.U) * ((w.B : ℝ) ^ 120 * (w.B : ℝ) ^ 3) by ring]
          exact mul_le_mul_of_nonneg_right hU2 (by positivity)
        refine h1.trans ?_
        rw [hB]; push_cast; rw [← pow_mul, Nat.mul_comm w.ell 125]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      shift := by
        change 4 * ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) * BlockFlow.Gen.dyadicScale d.R ^ 100 ≤
          ((4 * (ci.net.U * w.B ^ 120) * w.B ^ 100 : ℕ) : ℝ)
        rw [hBreal]; push_cast; exact le_rfl
      inv_error := by
        change w.B ^ 100 = 2 ^ BlockFlow.Ipm.Driver.exitGridBits d.R
        rw [hR]
        unfold BlockFlow.Ipm.Driver.exitGridBits
        change w.B ^ 100 = 2 ^ (100 * BlockFlow.Gen.scaleBits (Rpub : ℝ))
        rw [← hEll, hB, ← pow_mul, Nat.mul_comm]
      U_pos := hUpos
      eps := hε
      delta := hδ
      margin_low := by
        change ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) ≤
          ((ci.net.U * w.B ^ 101 : ℕ) : ℝ) * BlockFlow.Gen.dyadicScale d.R ^ 20
        rw [hBreal]; push_cast
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (Nat.cast_nonneg _)
      margin_high := by
        change ((ci.net.U * w.B ^ 101 : ℕ) : ℝ) * (2 * BlockFlow.Gen.dyadicScale d.R ^ 18) ≤
          ((ci.net.U * w.B ^ 120 : ℕ) : ℝ)
        rw [hBreal]; push_cast
        calc (ci.net.U : ℝ) * (w.B : ℝ) ^ 101 * (2 * (w.B : ℝ) ^ 18)
            = (ci.net.U : ℝ) * (2 * (w.B : ℝ) ^ 119) := by ring
          _ ≤ (ci.net.U : ℝ) * ((w.B : ℝ) * (w.B : ℝ) ^ 119) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB2 (by positivity)) (Nat.cast_nonneg _)
          _ = (ci.net.U : ℝ) * (w.B : ℝ) ^ 120 := by ring
      cap_low := by
        change 2 * ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) * BlockFlow.Gen.dyadicScale d.R ^ 20 ≤
          ((2 * (ci.net.U * w.B ^ 120) * w.B ^ 20 : ℕ) : ℝ)
        rw [hBreal]; push_cast; exact le_rfl
      cap_high := by
        change ((2 * (ci.net.U * w.B ^ 120) * w.B ^ 20 : ℕ) : ℝ) ≤
          ((ci.net.U * w.B ^ 120 : ℕ) : ℝ) * BlockFlow.Gen.dyadicScale d.R ^ 21
        rw [hBreal]; push_cast
        calc 2 * ((ci.net.U : ℝ) * (w.B : ℝ) ^ 120) * (w.B : ℝ) ^ 20
            = (ci.net.U : ℝ) * (w.B : ℝ) ^ 120 * (2 * (w.B : ℝ) ^ 20) := by ring
          _ ≤ (ci.net.U : ℝ) * (w.B : ℝ) ^ 120 * ((w.B : ℝ) * (w.B : ℝ) ^ 20) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB2 (by positivity)) (by positivity)
          _ = (ci.net.U : ℝ) * (w.B : ℝ) ^ 120 * (w.B : ℝ) ^ 21 := by ring }

theorem exitParams_fixed {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k)
    (d : Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num))
    (Rpub : ℕ) (hR : d.R = (Rpub : ℝ)) (hε : d.ε = ci.net.ε) (hδ : d.δ = ci.net.δ)
    (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (w : WideSeeds)
    (hEll : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ))
    (hB : w.B = 2 ^ w.ell) (hκ : ci.κ ≤ (2 : ℝ) ^ w.kappaBits)
    (hκp : w.kappaPow = 2 ^ w.kappaBits) (hW0 : w.widthBase = ci.W₀)
    (colOut : List ℕ) (hcolOut : ∀ v ∈ colOut, v < k) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let jEdges := List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val)
    let static := exitStaticBuild (ci.toParsed Rpub, w.B ^ 120, k, jEdges, colOut)
    let params := exitParamsFromBP (ci.toParsed Rpub) w (bPowers w.B)
    let S := ci.net.U * ci.net.U * w.B ^ 260
    Exit.Fixed d E ci.family
      ⟨ci.view.count, ci.view.member, ci.view.injective, ci.view.covers, ci.view.cost⟩
      ci.κ ci.W₀ ci.queryWork ci.queryExp ci.store static params S := by
  intro I jEdges static params S
  have hBpos : 0 < w.B := by rw [hB]; positivity
  have hUpos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hBreal : BlockFlow.Gen.dyadicScale d.R = (w.B : ℝ) := by
    rw [hR]
    change (2 : ℝ) ^ BlockFlow.Gen.scaleBits (Rpub : ℝ) = (w.B : ℝ)
    rw [← hEll, hB]; norm_cast
  have hKle : (I.K : ℝ) ≤ BlockFlow.Gen.dyadicScale d.R := by
    rw [hR]
    exact (show (ci.K : ℝ) ≤ Rpub by exact_mod_cast (show ci.K ≤ Rpub by omega)).trans
      (BlockFlow.Gen.le_dyadicScale (Rpub : ℝ))
  have hUleB : (ci.net.U : ℝ) ≤ (w.B : ℝ) := by
    rw [← hBreal, hR]
    exact (show (ci.net.U : ℝ) ≤ Rpub by exact_mod_cast (show ci.net.U ≤ Rpub by omega)).trans
      (BlockFlow.Gen.le_dyadicScale (Rpub : ℝ))
  refine
    { blocks_le := hKle
      eval := hE
      rep := exitStaticBuild_staticRep ci num Rpub w hBpos colOut hcolOut params rfl rfl
      scales := exitParams_scalesOK ci num d Rpub hR hε hδ hR2 hRdims w
        hEll hB hκ hκp hW0 static
      grid_pos := Nat.mul_pos (Nat.mul_pos hUpos hUpos) (pow_pos hBpos 260)
      sort := ⟨272 * w.ell + 1, ?_, ?_⟩ }
  · change 2 * w.B ^ 272 = 2 ^ (272 * w.ell + 1)
    rw [hB, ← pow_mul, Nat.mul_comm w.ell 272, pow_succ, mul_comm]
  · rw [hBreal]
    have hpow : (2 : ℝ) ^ (272 * w.ell + 1) = 2 * (w.B : ℝ) ^ 272 := by
      rw [hB]; push_cast; rw [← pow_mul, Nat.mul_comm w.ell 272, pow_succ, mul_comm]
    rw [hpow]
    change 2 * ((ci.net.U * ci.net.U * w.B ^ 260 : ℕ) : ℝ) * (w.B : ℝ) ^ 10 ≤ 2 * (w.B : ℝ) ^ 272
    push_cast
    have hU2 : (ci.net.U : ℝ) * ci.net.U ≤ (w.B : ℝ) * w.B :=
      mul_le_mul hUleB hUleB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc 2 * ((ci.net.U : ℝ) * ci.net.U * (w.B : ℝ) ^ 260) * (w.B : ℝ) ^ 10
        = ((ci.net.U : ℝ) * ci.net.U) * (2 * (w.B : ℝ) ^ 270) := by ring
      _ ≤ ((w.B : ℝ) * w.B) * (2 * (w.B : ℝ) ^ 270) :=
          mul_le_mul_of_nonneg_right hU2 (by positivity)
      _ = 2 * (w.B : ℝ) ^ 272 := by ring

end BlockFlow.Word.Program.StartupImpl.ExitBuild
