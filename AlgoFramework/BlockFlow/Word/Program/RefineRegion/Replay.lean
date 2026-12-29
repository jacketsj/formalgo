import BlockFlow.Word.Program.RefineRegion.ReplayStep
import BlockFlow.Word.Program.RefineRegion.RefineCost
import BlockFlow.Word.Program.RefineRegion.ExtraCfg
import BlockFlow.Word.Program.RefineRegion.HierPoly
import BlockFlow.Word.Program.RefineRegion.StageBounds
import BlockFlow.Word.Program.RefineRegion.ReplayHelpers
import BlockFlow.Word.StageRegion

/-!
# WP6 helper: good-trajectory replay, `Loop.Fits`, and `StageRegion.stageLoop_region` cost bound

Proves `stageLoop_good_replay_and_cost_proof` (matching `RefineRegion.stageLoop_good_replay_and_cost`
verbatim):
1. Structural bounds: `connected_n_le_two_m`, `cfgLen_le`, `exitStatic_members_len`,
   `exitStatic_work_bounds`.
2. `loopReply_metric_le`: explicit polynomial `inputMetric` bound on every `LoopReply` along a
   good trajectory (both continuing and accepting replies).
3. `good_step_facts` and `good_trajectory_replay`: simultaneous induction proving `Loop.Fits`,
   exact bit-for-bit replay (`dec.1 = 2`, `Exit.flag dec.2.1 = 1`, Stage 2 idempotence witness),
   and step preservation of `Inv`.
4. `good_stepBodyBound_le`: per-step `Loop.stepBodyBound` bound combining `refine_cost_core`,
   `Exit.exitWork`, `Trim.work_source_le`, `Boundary.overhead_source`, `copyExtraRegion_cost`,
   `measureExtraRegion_cost`, `cloneWork_loopConcrete_le`, and `rawMetricWork_loopConcrete_le`.
5. `stageLoop_good_replay_and_cost_proof`: assembles `StageLoop.Contract.counted` +
   `StageRegion.stageLoop_region` + `good_trajectory_replay`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.Replay

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm BlockFlow.Ipm.Driver
open BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx
open BlockFlow.Word.Program.RefineRegion.ExtraCfg
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.SetupValid
open BlockFlow.Word.Program.RefineRegion.BillBounds
open BlockFlow.Word.Program.RefineRegion.HierPoly
open BlockFlow.Word.Program.RefineRegion.FineValid
open BlockFlow.Word.Program.RefineRegion.RefineCostCore
open BlockFlow.Word.Program.RefineRegion.RefineCost
open BlockFlow.Word.Program.RefineRegion.StageBounds
open BlockFlow.Word.Program.RefineRegion.ReplayHelpers
open BlockFlow.Word.Program.RefineRegion.ReplayStep
open scoped ENNReal

/-! ## 1. Connected-graph vertex bound, `cfgLen`, and `Exit.Static` work bounds -/

/-- In any connected digraph with `1 ≤ m`, every vertex is incident to at least one edge when
`n ≥ 2`, giving `n ≤ 2 * m`. -/
theorem connected_n_le_two_m {n m : ℕ} (G : Digraph n m) (hconn : G.Connected) (hm : 1 ≤ m) :
    n ≤ 2 * m := by
  by_cases hn : n ≤ 1
  · omega
  · have h2 : 2 ≤ n := by omega
    let f : Fin m ⊕ Fin m → Fin n := fun x => match x with | .inl e => G.tail e | .inr e => G.head e
    have hsurj : Function.Surjective f := by
      intro v
      let w : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hvw : v ≠ w := by
        intro h
        have hv : v.val = w.val := congrArg Fin.val h
        by_cases h0 : v.val = 0
        · simp [w, h0] at hv
        · simp [w, h0] at hv
      rcases Relation.ReflTransGen.cases_head (hconn v w) with heq | ⟨_, hadj, _⟩
      · exact (hvw heq).elim
      · rcases hadj with ⟨e, ⟨ht, _⟩ | ⟨_, hh⟩⟩
        · exact ⟨.inl e, ht⟩
        · exact ⟨.inr e, hh⟩
    have hcard := Fintype.card_le_of_surjective f hsurj
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega

/-- `cfgLen cfg` is strictly linear in `I.n + I.m + I.J + I.K + 1`. -/
theorem cfgLen_le {Store : Type} (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier : ℕ) (w : WideSeeds)
    {num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg) :
    let I := ci.inst.joinWith ci.net.startFlow num
    cfgLen cfg ≤ 10 * (I.n + I.m + I.J + 1) := by
  intro I
  have h1 : cfg.hierGraph.2.2.length = I.m := by
    rw [hcfg.hierGraph]
    simp [I, NaturalIncidence.Endpoint.finiteInput]
  have h2 : cfg.setupStatic.2.1.length = I.m := by
    rw [hcfg.static_ends]; simp [I]
  have h3 : cfg.setupStatic.2.2.1.length = I.J := by
    rw [hcfg.static_blocks]; simp [I]
  have h4 : cfg.setupStatic.2.2.2.1.1.length = I.n := hcfg.static_inc_length
  have h5 : cfg.setupStatic.2.2.2.1.2.length ≤ 2 * I.m := hcfg.static_inc_flat_len
  have h6 : cfg.setupStatic.2.2.2.2.2.1.length = I.m := hcfg.static_coeff.1
  have h7 : cfg.setupStatic.2.2.2.2.2.2.1.length = I.n := hcfg.static_demand.1
  have h8 : cfg.setupStatic.2.2.2.2.2.2.2.length = I.m := hcfg.static_cap.1
  have h9 : cfg.readoutStatic.2.length = I.m := by
    rw [hcfg.readoutStatic]; simp [I, StageRegion.Readout.sourceStatic]
  unfold cfgLen setupStaticLen
  omega

/-- From `ExitStaticMatch static (wideCheckPrep ...).2.1`, the flat block-members list
`static.2.2.2.2.2.2.2.1` has exact length `ci.J`. -/
theorem exitStatic_members_len {Store : Type} (ci : CoreInstance Store) (Rpub : ℕ) (w : WideSeeds)
    (static : Exit.Static)
    (hMatch : ExitStaticMatch static (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1) :
    static.2.2.2.2.2.2.2.1.length = ci.J := by
  have heq : static.2.2.2.2.2.2.2.1 =
      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1.2.2.2.2.2.2.2.1 :=
    hMatch.2.2.2.2.2.2.2.1
  rw [heq]
  set blkKeys := (List.range ci.J).map (Coordinates.read (ci.toParsed Rpub).blocks)
  have hblkKeys_lt : ∀ j < ci.J, Coordinates.read blkKeys j < ci.K := by
    intro j hj
    have hread : Coordinates.read blkKeys j = (ci.block ⟨j, hj⟩).val := by
      unfold blkKeys Coordinates.read
      rw [List.getElem?_eq_getElem (by simp [hj])]
      simp only [Option.getD_some, List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem (by simp [CoreInstance.toParsed, ParsedCore.blocks, hj])]
      simp [CoreInstance.toParsed, ParsedCore.blocks]
    rw [hread]
    exact (ci.block ⟨j, hj⟩).isLt
  obtain ⟨_, _, hflat_len, _⟩ := StartupImpl.Tables.bucketBuild_spec ci.K ci.J blkKeys hblkKeys_lt
  exact hflat_len

/-- Explicit linear/polylog bounds on `ClonePlan.work (static, params)`,
`RawMetricPlan.work (static, params)`, and `Exit.exitWork`. -/
theorem exitStatic_work_bounds {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store)
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    {num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
    (static : Exit.Static) (params : Exit.Params) (A_exit T_q : ℕ)
    (hFix : Exit.Fixed (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) E ci.family
      (joinedBlockView ci num) ci.κ ci.W₀ ci.queryWork ci.queryExp ci.store static params
      (pointGrid (ci.toParsed Rpub) w))
    (hColId : Exit.collapse (Exit.baseCall static params) =
      List.range (ci.inst.joinWith ci.net.startFlow num).n)
    (hMatch : ExitStaticMatch static (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1)
    (hParMk : params = mkExitParams (ci.toParsed Rpub) w)
    (hTq : ∀ W b, W ≤ 200 * w.smallSum → b ≤ 200 * w.smallSum → ci.queryWork W b ≤ T_q) :
    let I := ci.inst.joinWith ci.net.startFlow num
    ClonePlan.work (static, params) ≤ 70 * (I.n + I.m + I.J + I.K + 1) + 100 ∧
    RawMetricPlan.work (static, params) ≤ 10 * (I.n + I.m + I.J + I.K + 1) + 100 ∧
    Exit.exitWork A_exit ci.queryWork (Exit.baseCall static params) ≤
      (A_exit + 1) * 5000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by
  intro I
  have hrep := hFix.rep
  have hgraph_len : static.1.2.2.length = I.m := by
    obtain ⟨g, _, hg⟩ := hrep.graph
    have h1 : static.1 = ArcRowsWords.sourceInput g := hg
    rw [h1]; simp [I, ArcRowsWords.sourceInput, NaturalIncidence.Endpoint.finiteInput]
  have hgraph_n : static.1.1 = I.n := by
    obtain ⟨g, _, hg⟩ := hrep.graph
    have h1 : static.1 = ArcRowsWords.sourceInput g := hg
    rw [h1]; rfl
  have hgraph_m : static.1.2.1 = I.m := by
    obtain ⟨g, _, hg⟩ := hrep.graph
    have h1 : static.1 = ArcRowsWords.sourceInput g := hg
    rw [h1]; rfl
  have hgrp : static.2.1.length = I.m := hrep.group_length
  have hcoeff : static.2.2.1.length = I.m := hrep.coeff_length
  have hcap : static.2.2.2.1.length = I.m := hrep.cap_length
  have hlow : static.2.2.2.2.1.length = I.m := hrep.lower_length
  have hdem : static.2.2.2.2.2.1.length = I.n := hrep.demand_length
  have hdir : static.2.2.2.2.2.2.1.length = I.K := by
    have h1 : static.2.2.2.2.2.2.1.length = ci.family.K := hrep.count
    exact h1.trans ci.view.count
  have hmem : static.2.2.2.2.2.2.2.1.length = I.J := exitStatic_members_len ci Rpub w static hMatch
  have hcol : static.2.2.2.2.2.2.2.2.1.length = I.n := by
    change (Exit.collapse (Exit.baseCall static params)).length = I.n
    rw [hColId, List.length_range]
  have hzer : static.2.2.2.2.2.2.2.2.2.length = I.J := by
    have h1 : Exit.zeros (Exit.baseCall static params) = List.replicate I.J (0, 0) := hrep.zeros
    change (Exit.zeros (Exit.baseCall static params)).length = I.J
    rw [h1, List.length_replicate]
  refine ⟨?_, ?_, ?_⟩
  · rw [cloneWork_exitStatic_params, hgraph_len, hgrp, hcoeff, hcap, hlow, hdem, hdir, hmem,
      hcol, hzer]
    omega
  · rw [rawMetricWork_exitStatic_params, hgraph_len, hgrp, hcoeff, hcap, hlow, hdem, hdir, hmem,
      hcol, hzer]
    omega
  · -- Bound `Exit.exitWork A_exit ci.queryWork (Exit.baseCall static params)`
    have hJ_le_m : I.J ≤ I.m := by
      simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
    have hR_le_B : Rpub ≤ 2 ^ w.ell := by
      have h1 : (Rpub : ℝ) ≤ (2 : ℝ) ^ w.ell := by rw [hw.ell_eq]; exact le_dyadicScale (Rpub : ℝ)
      exact_mod_cast h1
    have hIn_le : I.n ≤ 2 ^ w.ell := by
      have h1 : (I.n : ℝ) + I.m ≤ Rpub := (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).size
      have h2 : I.n ≤ Rpub := by exact_mod_cast (show (I.n : ℝ) ≤ Rpub by linarith)
      exact h2.trans hR_le_B
    have hIm_le : I.m ≤ 2 ^ w.ell := (show I.m ≤ Rpub by change ci.net.m ≤ Rpub; omega).trans hR_le_B
    have hU_le : ci.net.U ≤ 2 ^ w.ell := (show ci.net.U ≤ Rpub by omega).trans hR_le_B
    have hlog_le : ∀ x k, x ≤ 2 ^ k → x.log2 ≤ k := fun x k hx => by
      by_contra hlt
      have hge : k + 1 ≤ x.log2 := by omega
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hge
      have h2 : 2 ^ x.log2 ≤ x := Nat.log2_self_le hx0
      have h3 : 2 ^ (k + 1) ≤ 2 ^ x.log2 := Nat.pow_le_pow_right two_pos hge
      have h4 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)
      omega
    have hlog_n : I.n.log2 ≤ w.ell := hlog_le I.n w.ell hIn_le
    have hlog_m : I.m.log2 ≤ w.ell := hlog_le I.m w.ell hIm_le
    have hbits_eq : Exit.bits (Exit.baseCall static params) = w.kappaBits + 161 * w.ell + 1 := by
      change params.2.2.1 = _; rw [hParMk]; rfl
    have hwidth_eq : Exit.width (Exit.baseCall static params) = w.widthBase + 125 * w.ell + 4 := by
      change params.2.2.2.2.1 = _; rw [hParMk]; rfl
    have hbits_le : Exit.bits (Exit.baseCall static params) ≤ 200 * w.smallSum := by
      rw [hbits_eq]; unfold WideSeeds.smallSum; omega
    have hwidth_le : Exit.width (Exit.baseCall static params) ≤ 200 * w.smallSum := by
      rw [hwidth_eq]; unfold WideSeeds.smallSum; omega
    have hZ_le_pow : Exit.Z (Exit.baseCall static params) ≤ 2 ^ (221 * w.ell + 2) := by
      change params.2.2.2.2.2.1 ≤ _
      rw [hParMk]
      change 4 * (ci.net.U * w.B ^ 120) * w.B ^ 100 ≤ 2 ^ (221 * w.ell + 2)
      rw [hw.B_eq, ← pow_mul, ← pow_mul]
      calc 4 * (ci.net.U * 2 ^ (w.ell * 120)) * 2 ^ (w.ell * 100)
          ≤ 2 ^ 2 * (2 ^ w.ell * 2 ^ (w.ell * 120)) * 2 ^ (w.ell * 100) := by
            have : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hU_le))
        _ = 2 ^ (221 * w.ell + 2) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hlog_Z : (Exit.Z (Exit.baseCall static params)).log2 ≤ 221 * w.ell + 2 :=
      hlog_le _ _ hZ_le_pow
    have hsort_le_pow : Exit.sortCap (Exit.baseCall static params) ≤ 2 ^ (272 * w.ell + 1) := by
      change params.2.2.2.2.2.2.1 ≤ _
      rw [hParMk]
      change 2 * w.B ^ 272 ≤ 2 ^ (272 * w.ell + 1)
      rw [hw.B_eq, ← pow_mul, pow_succ', mul_comm w.ell 272]
    have hlog_sort : (Exit.sortCap (Exit.baseCall static params)).log2 ≤ 272 * w.ell + 1 :=
      hlog_le _ _ hsort_le_pow
    have hlog_sum :
        (Exit.sortCap (Exit.baseCall static params)).log2 +
          (Exit.graph (Exit.baseCall static params)).1.log2 +
          (Exit.edges (Exit.baseCall static params)).log2 +
          (Exit.Z (Exit.baseCall static params)).log2 +
          Exit.bits (Exit.baseCall static params) +
          Exit.width (Exit.baseCall static params) + 1 ≤ 1000 * w.smallSum := by
      have hg1 : (Exit.graph (Exit.baseCall static params)).1 = I.n := hgraph_n
      have hg2 : Exit.edges (Exit.baseCall static params) = I.m := hgraph_m
      rw [hg1, hg2]
      have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      have hS1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      omega
    have hdim_sum :
        (Exit.graph (Exit.baseCall static params)).1 +
          Exit.edges (Exit.baseCall static params) +
          (Exit.zeros (Exit.baseCall static params)).length +
          Exit.blockCount (Exit.baseCall static params) +
          (Exit.collapse (Exit.baseCall static params)).length + 1 ≤
        3 * (I.n + I.m + I.K * (1 + T_q) + 1) := by
      have hg1 : (Exit.graph (Exit.baseCall static params)).1 = I.n := hgraph_n
      have hg2 : Exit.edges (Exit.baseCall static params) = I.m := hgraph_m
      have hg3 : (Exit.zeros (Exit.baseCall static params)).length = I.J := hzer
      have hg4 : Exit.blockCount (Exit.baseCall static params) = I.K := hdir
      have hg5 : (Exit.collapse (Exit.baseCall static params)).length = I.n := hcol
      have hK_le : I.K ≤ I.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
      rw [hg1, hg2, hg3, hg4, hg5]
      omega
    have hq_le : Exit.blockCount (Exit.baseCall static params) *
        ci.queryWork (Exit.width (Exit.baseCall static params))
          (Exit.bits (Exit.baseCall static params)) ≤ I.K * T_q := by
      have hg4 : Exit.blockCount (Exit.baseCall static params) = I.K := hdir
      rw [hg4]
      exact Nat.mul_le_mul_left _ (hTq _ _ hwidth_le hbits_le)
    have hS1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
    have hKTq : I.K * T_q ≤ (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by
      have h1 : I.K * T_q ≤ I.K * (1 + T_q) := Nat.mul_le_mul_left _ (by omega)
      have h2 : I.K * T_q ≤ I.n + I.m + I.K * (1 + T_q) + 1 := by omega
      exact h2.trans (Nat.le_mul_of_pos_right _ hS1)
    unfold Exit.exitWork
    have hterm1 : A_exit *
        ((Exit.graph (Exit.baseCall static params)).1 +
          Exit.edges (Exit.baseCall static params) +
          (Exit.zeros (Exit.baseCall static params)).length +
          Exit.blockCount (Exit.baseCall static params) +
          (Exit.collapse (Exit.baseCall static params)).length + 1) *
        ((Exit.sortCap (Exit.baseCall static params)).log2 +
          (Exit.graph (Exit.baseCall static params)).1.log2 +
          (Exit.edges (Exit.baseCall static params)).log2 +
          (Exit.Z (Exit.baseCall static params)).log2 +
          Exit.bits (Exit.baseCall static params) +
          Exit.width (Exit.baseCall static params) + 1) ≤
        (A_exit + 1) * 3000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by
      calc A_exit * _ * _
          ≤ (A_exit + 1) * (3 * (I.n + I.m + I.K * (1 + T_q) + 1)) * (1000 * w.smallSum) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) hdim_sum) hlog_sum
        _ = (A_exit + 1) * 3000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by ring
    have hterm2 : I.K * T_q ≤
        (A_exit + 1) * 2000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by
      calc I.K * T_q ≤ 1 * ((I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum) := by
            rw [Nat.one_mul]; exact hKTq
        _ ≤ ((A_exit + 1) * 2000) * ((I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (A_exit + 1) * 2000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by ring
    have hsum : (A_exit + 1) * 3000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum +
        (A_exit + 1) * 2000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum =
        (A_exit + 1) * 5000 * (I.n + I.m + I.K * (1 + T_q) + 1) * w.smallSum := by ring
    omega

/-! ## 2. `inputMetric` polynomial bound for every good-trajectory `LoopReply` -/

/-- `w.unit` is at least `max (10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1)) (300 * w.ell + 100)`
whenever `cwMin A_setup A_p ≤ C_w`. -/
theorem unit_dominates_scales {a A_setup A_p C_w Rpub W₀ : ℕ} {κ : ℝ} {w : WideSeeds}
    (hw : SeedsValid a A_setup C_w Rpub κ W₀ w) (hCw : cwMin A_setup A_p ≤ C_w) :
    10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1) ≤ w.unit ∧
    300 * w.ell + 100 ≤ w.unit := by
  have h1 := unit_ge_sizeUnit hw hCw
  have h2 : wData A_setup A_p (cutDegree a) w.ell W₀ ≤
      BlockStep.sizeUnit (Rpub : ℝ) (cutDegree a) (wData A_setup A_p (cutDegree a) w.ell W₀)
        w.kappaBits := by
    unfold BlockStep.sizeUnit
    calc wData A_setup A_p (cutDegree a) w.ell W₀
        ≤ wData A_setup A_p (cutDegree a) w.ell W₀ + scaleBits (Rpub : ℝ) + w.kappaBits + 1 := by
          omega
      _ ≤ (cutDegree a + 1) * _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h3 : 10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1) ≤
      wData A_setup A_p (cutDegree a) w.ell W₀ := by
    unfold wData
    have hcoeff : 10000000 ≤ 10000000 + 25 * A_p + 1000 := by omega
    have hmul := Nat.mul_le_mul_right (w.ell + 1)
      (Nat.mul_le_mul_right (cutDegree a + 1) (Nat.mul_le_mul_right (A_setup + 100) hcoeff))
    exact (hmul.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have h4 : 300 * w.ell + 100 ≤ 10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1) := by
    have ha : 300 ≤ 10000000 * (A_setup + 100) * (cutDegree a + 1) := by
      calc 300 ≤ 10000000 * 100 * 1 := by norm_num
        _ ≤ 10000000 * (A_setup + 100) * (cutDegree a + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hmul := Nat.mul_le_mul_right (w.ell + 1) ha
    omega
  have h3_le : 10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1) ≤ w.unit :=
    (h3.trans h2).trans ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10000)).trans h1)
  exact ⟨h3_le, h4.trans h3_le⟩

/-- Bounds `inputMetric` of a continuing or accepting `LoopReply` by a fixed polynomial in
`B_in := inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale`. -/
theorem loopReply_metric_le {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (rc : ReplayCtx Store) (A_p : ℕ)
    (hCw : cwMin rc.A_setup A_p ≤ rc.C_w)
    (hFix : Exit.Fixed rc.d E rc.ci.family (joinedBlockView rc.ci rc.num)
      rc.ci.κ rc.ci.W₀ rc.ci.queryWork rc.ci.queryExp rc.ci.store rc.static rc.params rc.S)
    (hColId : Exit.collapse (Exit.baseCall rc.static rc.params) = List.range rc.I.n)
    (C_st e_st C_tn e_tn : ℕ) (xs : List ℕ)
    (hSt0 : inputMetric (Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store rc.c0 xs 0) ≤
      C_st * (inputMetric (rc.ci.toParsed rc.Rpub, rc.ci.store, xs) + rc.w.baseScale) ^ e_st)
    (c : BlockCursor rc.I) (j : ℕ)
    (hc : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
    (hcan : c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase)
    (hj : j ≤ C_tn * (rc.w.reps + 1) * (rc.I.n + rc.I.m * rc.ci.arity + rc.I.K + 1) *
      (((rc.ci.Lnum + rc.ci.Lden - 1) / rc.ci.Lden) * (Nat.sqrt (rc.ci.net.U / rc.ci.net.eps) + 1)) *
      rc.w.smallSum ^ e_tn) :
    let B_in := inputMetric (rc.ci.toParsed rc.Rpub, rc.ci.store, xs) + rc.w.baseScale
    let s := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store c xs j
    let C_fit := 200 * (C_st + 200) ^ 3 + 100 * C_tn + 10000
    let e_fit := 3 * max e_st 2 + e_tn + 5
    inputMetric ((0, emptyReply, s) : LoopReply SolverCfg Store) ≤ C_fit * B_in ^ e_fit ∧
    (∀ k, c.phase = .objective k → c.left = 0 →
      let y := (Exit.exitRun E (rc.ci.store, Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2
      inputMetric ((2, y, s) : LoopReply SolverCfg Store) ≤ C_fit * B_in ^ e_fit) := by
  intro B_in s C_fit e_fit
  have hτ := startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
  have hell : rc.w.ell = scaleBits rc.d.R := rc.hw.ell_eq
  have hB_ge2 : 2 ≤ B_in := by
    have : 2 ≤ rc.w.baseScale := by unfold WideSeeds.baseScale; omega
    omega
  have hB_ge1 : 1 ≤ B_in := by omega
  have hbase_le_B : rc.w.baseScale ≤ B_in := Nat.le_add_left _ _
  have hZ_le_B : rc.w.Z ≤ B_in :=
    (by unfold WideSeeds.baseScale; omega : rc.w.Z ≤ rc.w.baseScale).trans hbase_le_B
  have hBsc_le_B : rc.w.B ≤ B_in :=
    (by unfold WideSeeds.baseScale; omega : rc.w.B ≤ rc.w.baseScale).trans hbase_le_B
  have hSsm_le_B : rc.w.smallSum ≤ B_in :=
    (by unfold WideSeeds.baseScale; omega : rc.w.smallSum ≤ rc.w.baseScale).trans hbase_le_B
  have hreps_le_B : rc.w.reps + 1 ≤ B_in :=
    (by unfold WideSeeds.baseScale; omega : rc.w.reps + 1 ≤ rc.w.baseScale).trans hbase_le_B
  have hR_le_B : rc.Rpub ≤ rc.w.B := by
    rw [rc.hw.B_eq]
    have h1 : (rc.Rpub : ℝ) ≤ (2 : ℝ) ^ rc.w.ell := by
      rw [rc.hw.ell_eq]; exact le_dyadicScale (rc.Rpub : ℝ)
    exact_mod_cast h1
  have hIn_le_B : rc.I.n ≤ B_in := by
    have h1 : (rc.I.n : ℝ) + rc.I.m ≤ rc.Rpub := rc.d.size
    have h2 : rc.I.n ≤ rc.Rpub := by exact_mod_cast (show (rc.I.n : ℝ) ≤ rc.Rpub by linarith)
    exact (h2.trans hR_le_B).trans hBsc_le_B
  have hRdims := rc.hRdims
  have hIm_le_B : rc.I.m ≤ B_in :=
    ((show rc.I.m ≤ rc.Rpub by change rc.ci.net.m ≤ rc.Rpub; omega).trans hR_le_B).trans hBsc_le_B
  have hIJ_le_B : rc.I.J ≤ B_in :=
    ((by simpa using Fintype.card_le_of_surjective rc.I.group rc.I.group_nonempty :
      rc.I.J ≤ rc.I.m).trans hIm_le_B)
  have hIK_le_B : rc.I.K ≤ B_in :=
    ((show rc.I.K ≤ rc.Rpub by change rc.ci.K ≤ rc.Rpub; omega).trans hR_le_B).trans hBsc_le_B
  have har_le_B : rc.ci.arity ≤ B_in :=
    ((ci_arity_le_m rc.ci rc.hm rc.num).trans hIm_le_B)
  have hU_le_B : rc.ci.net.U ≤ rc.w.B := (show rc.ci.net.U ≤ rc.Rpub by omega).trans hR_le_B
  -- Exponential scale comparisons vs `w.Z`
  obtain ⟨hunit_C, hunit_300⟩ := unit_dominates_scales rc.hw hCw
  have hCpr_le_Z : rc.C_price ≤ rc.w.Z := by
    rw [rc.hw.Z_eq]
    exact (priceReserveCap_le rc.A_setup (cutDegree rc.a) rc.w.ell).trans
      (Nat.pow_le_pow_right two_pos hunit_C)
  have hB26_le_Z : 2 ^ (26 * rc.w.ell) ≤ rc.w.Z := by
    rw [rc.hw.Z_eq]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hSt_le_Z : 2 ^ (60 * rc.w.ell + 60) ≤ rc.w.Z := by
    rw [rc.hw.Z_eq]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hprimal_le_Z : 2 ^ (10 * rc.w.ell) * rc.S ≤ rc.w.Z := by
    rw [rc.hw.Z_eq]
    have hS_le : rc.S ≤ 2 ^ (262 * rc.w.ell) := by
      change rc.ci.net.U * rc.ci.net.U * rc.w.B ^ 260 ≤ 2 ^ (262 * rc.w.ell)
      rw [rc.hw.B_eq, ← pow_mul]
      calc rc.ci.net.U * rc.ci.net.U * 2 ^ (rc.w.ell * 260)
          ≤ 2 ^ rc.w.ell * 2 ^ rc.w.ell * 2 ^ (rc.w.ell * 260) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (rc.hw.B_eq ▸ hU_le_B) (rc.hw.B_eq ▸ hU_le_B))
        _ = 2 ^ (262 * rc.w.ell) := by rw [← pow_add, ← pow_add]; congr 1; ring
    calc 2 ^ (10 * rc.w.ell) * rc.S ≤ 2 ^ (10 * rc.w.ell) * 2 ^ (262 * rc.w.ell) :=
          Nat.mul_le_mul_left _ hS_le
      _ = 2 ^ (272 * rc.w.ell) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ rc.w.unit := Nat.pow_le_pow_right two_pos (by omega)
  have hpa_le : priceAllowance (scheduleAt rc.d rc.τ) rc.C_price c.phase c.left ≤ B_in ^ 2 := by
    have h1 := priceAllowance_le rc.d rc.τ rc.C_price c.phase c.left hc.shape.valid
      hc.active.refinements_le
    rw [← hell] at h1
    calc priceAllowance (scheduleAt rc.d rc.τ) rc.C_price c.phase c.left
        ≤ 2 ^ (26 * rc.w.ell) * rc.C_price := h1
      _ ≤ rc.w.Z * rc.w.Z := Nat.mul_le_mul hB26_le_Z hCpr_le_Z
      _ ≤ B_in * B_in := Nat.mul_le_mul hZ_le_B hZ_le_B
      _ = B_in ^ 2 := (sq B_in).symm
  have hp_valid : match c.phase with
      | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
    have hv := hc.shape.valid
    cases hph : c.phase with
    | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
    | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
  have hst_bnd : StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) := by
    rw [hcan]; exact canonicalStage_bounded rc.hStage0 c.phase hp_valid
  have hB_le_B2 : B_in ≤ B_in ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ hB_ge1
  have hS_pos : 0 < rc.S := by
    have hpos : (0 : ℝ) < dyadicScale rc.d.R ^ 260 := pow_pos (pow_pos two_pos _) 260
    have h1 : (0 : ℝ) < (rc.S : ℝ) := lt_of_lt_of_le hpos rc.S_ge_B260
    exact_mod_cast h1
  have hM_cur : inputMetric (encodeBlockCursor c) ≤ 2500 * B_in ^ 2 := by
    have hlive_pp := live_primal_and_price_le hτ hS_pos hc
    have hph_M : match c.phase with | .penalty k => k ≤ 200 * B_in ^ 2 | .objective k => k ≤ 200 * B_in ^ 2 := by
      have hell_B : rc.w.ell ≤ B_in :=
        (by unfold WideSeeds.smallSum; omega : rc.w.ell ≤ rc.w.smallSum).trans hSsm_le_B
      cases hph : c.phase with
      | penalty k => rw [hph] at hp_valid; omega
      | objective k => rw [hph] at hp_valid; omega
    have hleft_M : c.left ≤ 200 * B_in ^ 2 := by
      have h1 : c.left ≤ 169 * rc.w.ell := by
        have := hc.active.refinements_le
        change c.left ≤ 169 * scaleBits rc.d.R at this; omega
      have hell_B : rc.w.ell ≤ B_in :=
        (by unfold WideSeeds.smallSum; omega : rc.w.ell ≤ rc.w.smallSum).trans hSsm_le_B
      omega
    have hpr_M : ∀ i, primalRead c.point i ≤ 200 * B_in ^ 2 := fun i => by
      have h1 := hlive_pp.1 i
      rw [← hell] at h1
      have h2 := h1.trans (hprimal_le_Z.trans (hZ_le_B.trans hB_le_B2))
      omega
    have hpi_M : ∀ i, (priceRead c.point i).1 ≤ 200 * B_in ^ 2 ∧
        (priceRead c.point i).2 ≤ 200 * B_in ^ 2 := fun i => by
      have h1 := hlive_pp.2 i
      exact ⟨(h1.1.trans hpa_le).trans (by omega), (h1.2.trans hpa_le).trans (by omega)⟩
    have hst_M : StageWordsBounded c.stage (200 * B_in ^ 2) :=
      stageWordsBounded_mono (by
        have := hSt_le_Z.trans (hZ_le_B.trans hB_le_B2); omega) hst_bnd
    have hcur := inputMetric_blockCursor_le c (200 * B_in ^ 2) hph_M hleft_M hpr_M hpi_M hst_M
    have h1 : 1 ≤ B_in ^ 2 := Nat.one_le_pow 2 _ hB_ge1
    omega
  -- Extract bounds on unchanged `xs`, tail, `static`, and `params.1` from `hSt0`
  set s0 := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store rc.c0 xs 0
  have hxs_le : inputMetric xs ≤ C_st * B_in ^ e_st :=
    ((inputMetric_fst_le xs 0).trans
      ((inputMetric_fst_le (xs, 0) _).trans (inputMetric_snd_le _ _))).trans hSt0
  have htail_le : inputMetric (Trim.sourceStatic rc.base,
      ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg, rc.ci.store) ≤ C_st * B_in ^ e_st :=
    ((inputMetric_snd_le (xs, 0) _).trans (inputMetric_snd_le _ _)).trans hSt0
  have hstat_le : inputMetric rc.static ≤ C_st * B_in ^ e_st := by
    have h1 : inputMetric rc.static ≤ inputMetric (rc.static, rc.params) := inputMetric_fst_le _ _
    have h2 : inputMetric (rc.static, rc.params) ≤
        inputMetric ((rc.w.ell, rc.S), rc.static, rc.params) := inputMetric_snd_le _ _
    have h3 : inputMetric ((rc.w.ell, rc.S), rc.static, rc.params) ≤
        inputMetric (Trim.sourceStatic rc.base,
          ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg, rc.ci.store) :=
      (inputMetric_fst_le _ _).trans (inputMetric_snd_le _ _)
    exact h1.trans (h2.trans (h3.trans htail_le))
  have hpar1_le : rc.params.1 ≤ C_st * B_in ^ e_st := by
    have h0 : rc.params.1 ≤ inputMetric rc.params.1 := by rw [inputMetric_nat]; omega
    have h1 : inputMetric rc.params.1 ≤ inputMetric rc.params := inputMetric_fst_le _ _
    have h2 : inputMetric rc.params ≤ inputMetric (rc.static, rc.params) := inputMetric_snd_le _ _
    have h3 : inputMetric (rc.static, rc.params) ≤
        inputMetric ((rc.w.ell, rc.S), rc.static, rc.params) := inputMetric_snd_le _ _
    have h4 : inputMetric ((rc.w.ell, rc.S), rc.static, rc.params) ≤
        inputMetric (Trim.sourceStatic rc.base,
          ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg, rc.ci.store) :=
      (inputMetric_fst_le _ _).trans (inputMetric_snd_le _ _)
    exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans htail_le))))
  -- Bound `j` by `16 * C_tn * B_in ^ (e_tn + 5)`
  have hj_le_B : j ≤ 16 * C_tn * B_in ^ (e_tn + 5) := by
    have hdim : rc.I.n + rc.I.m * rc.ci.arity + rc.I.K + 1 ≤ 4 * B_in ^ 2 := by
      have hma : rc.I.m * rc.ci.arity ≤ B_in ^ 2 := by rw [sq]; exact Nat.mul_le_mul hIm_le_B har_le_B
      have h1 : 1 ≤ B_in ^ 2 := Nat.one_le_pow 2 _ hB_ge1
      omega
    have hLrat : ((rc.ci.Lnum + rc.ci.Lden - 1) / rc.ci.Lden) *
        (Nat.sqrt (rc.ci.net.U / rc.ci.net.eps) + 1) ≤ 4 * B_in ^ 2 := by
      have h1 : (rc.ci.Lnum + rc.ci.Lden - 1) / rc.ci.Lden ≤ rc.Rpub + 1 := by
        have hden : 0 < rc.ci.Lden := rc.ci.Lden_pos
        have hdenR : (0 : ℝ) < rc.ci.Lden := by exact_mod_cast hden
        have hnum_le : rc.ci.Lnum ≤ rc.Rpub * rc.ci.Lden := by
          exact_mod_cast (div_le_iff₀ hdenR).mp rc.hRcurv
        exact Nat.div_le_of_le_mul (by
          have : rc.ci.Lden * (rc.Rpub + 1) = rc.Rpub * rc.ci.Lden + rc.ci.Lden := by ring
          omega)
      have h2 : Nat.sqrt (rc.ci.net.U / rc.ci.net.eps) + 1 ≤ rc.Rpub + 1 := by
        have hsq := Nat.sqrt_le_self (rc.ci.net.U / rc.ci.net.eps)
        have hdiv := Nat.div_le_self rc.ci.net.U rc.ci.net.eps
        omega
      have hR1 : rc.Rpub + 1 ≤ 2 * B_in := by
        have := hR_le_B.trans hBsc_le_B; omega
      calc ((rc.ci.Lnum + rc.ci.Lden - 1) / rc.ci.Lden) *
            (Nat.sqrt (rc.ci.net.U / rc.ci.net.eps) + 1)
          ≤ (2 * B_in) * (2 * B_in) := Nat.mul_le_mul (h1.trans hR1) (h2.trans hR1)
        _ = 4 * B_in ^ 2 := by rw [sq]; ring
    have hSsm_pow : rc.w.smallSum ^ e_tn ≤ B_in ^ e_tn := Nat.pow_le_pow_left hSsm_le_B e_tn
    calc j ≤ C_tn * (rc.w.reps + 1) * (rc.I.n + rc.I.m * rc.ci.arity + rc.I.K + 1) *
              (((rc.ci.Lnum + rc.ci.Lden - 1) / rc.ci.Lden) *
                (Nat.sqrt (rc.ci.net.U / rc.ci.net.eps) + 1)) * rc.w.smallSum ^ e_tn := hj
      _ ≤ C_tn * B_in * (4 * B_in ^ 2) * (4 * B_in ^ 2) * B_in ^ e_tn :=
          Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ hreps_le_B) hdim)
              hLrat)
            hSsm_pow
      _ = 16 * C_tn * B_in ^ (e_tn + 5) := by ring
  -- Bound `inputMetric s`
  have hs_le : inputMetric s ≤
      2500 * B_in ^ 2 + 2 * C_st * B_in ^ e_st + 16 * C_tn * B_in ^ (e_tn + 5) + 10 := by
    have h1 := inputMetric_prod_le (encodeBlockCursor c)
      ((xs, j), Trim.sourceStatic rc.base, ((rc.w.ell, rc.S), rc.static, rc.params),
        rc.cfg, rc.ci.store)
    have h2 := inputMetric_prod_le (xs, j)
      (Trim.sourceStatic rc.base, ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg, rc.ci.store)
    have h3 := inputMetric_prod_le xs j
    have h4 : inputMetric j ≤ j + 1 := by rw [inputMetric_nat]; omega
    have h2C : C_st * B_in ^ e_st + C_st * B_in ^ e_st = 2 * C_st * B_in ^ e_st := by ring
    change inputMetric (encodeBlockCursor c, (xs, j),
      Trim.sourceStatic rc.base, ((rc.w.ell, rc.S), rc.static, rc.params), rc.cfg, rc.ci.store) ≤ _
    omega
  -- Helper power monotonicity into `B_in ^ e_fit`
  have hpow_le : ∀ k, k ≤ e_fit → B_in ^ k ≤ B_in ^ e_fit := fun k hk =>
    Nat.pow_le_pow_right hB_ge1 hk
  have h1_le_ef : 1 ≤ B_in ^ e_fit := Nat.one_le_pow _ _ hB_ge1
  have h2_le_ef : B_in ^ 2 ≤ B_in ^ e_fit := hpow_le 2 (by unfold e_fit; omega)
  have hest_le_ef : B_in ^ e_st ≤ B_in ^ e_fit := hpow_le e_st (by unfold e_fit; omega)
  have hetn_le_ef : B_in ^ (e_tn + 5) ≤ B_in ^ e_fit := hpow_le (e_tn + 5) (by unfold e_fit; omega)
  have hs_ef : inputMetric s ≤ (2500 + 2 * C_st + 16 * C_tn + 10) * B_in ^ e_fit := by
    have h1 : 2500 * B_in ^ 2 ≤ 2500 * B_in ^ e_fit := Nat.mul_le_mul_left _ h2_le_ef
    have h2 : 2 * C_st * B_in ^ e_st ≤ 2 * C_st * B_in ^ e_fit := Nat.mul_le_mul_left _ hest_le_ef
    have h3 : 16 * C_tn * B_in ^ (e_tn + 5) ≤ 16 * C_tn * B_in ^ e_fit :=
      Nat.mul_le_mul_left _ hetn_le_ef
    have h4 : 10 ≤ 10 * B_in ^ e_fit := by omega
    have hsum : (2500 + 2 * C_st + 16 * C_tn + 10) * B_in ^ e_fit =
        2500 * B_in ^ e_fit + 2 * C_st * B_in ^ e_fit + 16 * C_tn * B_in ^ e_fit +
        10 * B_in ^ e_fit := by ring
    omega
  constructor
  · -- Continuing reply `(0, emptyReply, s)`
    have h1 := inputMetric_prod_le (0 : ℕ) (emptyReply, s)
    have h2 := inputMetric_prod_le emptyReply s
    have h0 : inputMetric (0 : ℕ) = 1 := by rw [inputMetric_nat]; simp
    have hemp : inputMetric emptyReply ≤ 20 := by
      have h14 := inputMetric_exitReply_le emptyReply 1 (by simp [emptyReply]) (by simp [emptyReply])
        (by simp [emptyReply]) (by simp [emptyReply])
      have h14' : inputMetric emptyReply ≤ 14 := by simpa [emptyReply] using h14
      omega
    have hcoeff : 2500 + 2 * C_st + 16 * C_tn + 40 ≤ C_fit := by
      unfold C_fit
      have hcube : C_st ≤ (C_st + 200) ^ 3 := by
        calc C_st ≤ C_st + 200 := by omega
          _ ≤ (C_st + 200) ^ 3 := Nat.le_self_pow (by norm_num) _
      omega
    calc inputMetric ((0, emptyReply, s) : LoopReply SolverCfg Store)
        ≤ 21 + inputMetric s := by omega
      _ ≤ 21 * B_in ^ e_fit + (2500 + 2 * C_st + 16 * C_tn + 10) * B_in ^ e_fit := by
          have : 21 ≤ 21 * B_in ^ e_fit := by omega
          omega
      _ = (2500 + 2 * C_st + 16 * C_tn + 31) * B_in ^ e_fit := by ring
      _ ≤ C_fit * B_in ^ e_fit := Nat.mul_le_mul_right _ (by omega)
  · -- Accepting reply `(2, y, s)`
    intro k hkph hleft y
    have hc_obj : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S ⟨.objective k, 0, c.point, c.stage⟩ := by
      rcases c with ⟨ph, lf, pt, st⟩
      dsimp only at hkph hleft
      subst hkph; subst hleft; exact hc
    have hLive_ex := hFix.live hτ hc_obj
    set M_ex := C_st * B_in ^ e_st + 200 * B_in ^ 2
    have hSized : Exit.Sized (2 * M_ex) (Exit.mkCall rc.static rc.params rc.S c.point c.stage) :=
      exit_sized_of_state rc.static rc.params c M_ex
        (by omega) (by omega) (by omega)
        (stageWordsBounded_mono (by
          have := hSt_le_Z.trans (hZ_le_B.trans hB_le_B2); omega) hst_bnd)
        hc
    obtain ⟨hfl_len, hpr_len, hmu_eq, hfl_mag, hpr_mag⟩ := Exit.exit_width hLive_ex hSized
    have hy1_le : y.1 ≤ 1 := by
      have := Exit.exit_flag E (rc.ci.store, Exit.mkCall rc.static rc.params rc.S c.point c.stage)
      rcases this with h | h <;> change y.1 = _ at h <;> omega
    have hM_ex_le : M_ex ≤ (C_st + 200) * B_in ^ max e_st 2 := by
      have h1 : B_in ^ e_st ≤ B_in ^ max e_st 2 := Nat.pow_le_pow_right hB_ge1 (le_max_left _ _)
      have h2 : B_in ^ 2 ≤ B_in ^ max e_st 2 := Nat.pow_le_pow_right hB_ge1 (le_max_right _ _)
      calc M_ex = C_st * B_in ^ e_st + 200 * B_in ^ 2 := rfl
        _ ≤ C_st * B_in ^ max e_st 2 + 200 * B_in ^ max e_st 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = (C_st + 200) * B_in ^ max e_st 2 := by ring
    have hM_ex_pos : 1 ≤ M_ex := by
      have : 1 ≤ B_in ^ 2 := Nat.one_le_pow 2 _ hB_ge1
      omega
    have hM_le_cube : M_ex ≤ M_ex ^ 3 := Nat.le_self_pow (by norm_num) M_ex
    have hy_metric : inputMetric y ≤ 2 * rc.I.m + 2 * rc.I.n + 4 * (16 * M_ex ^ 3 + 1) + 10 := by
      have hcol_len : (Exit.collapse (Exit.mkCall rc.static rc.params rc.S c.point c.stage)).length =
          rc.I.n := by
        change (Exit.collapse (Exit.baseCall rc.static rc.params)).length = rc.I.n
        rw [hColId, List.length_range]
      have h1 := inputMetric_exitReply_le y (16 * M_ex ^ 3 + 1)
        (fun p hp => by
          have hm := hfl_mag p hp
          unfold magnitude at hm; omega)
        (fun p hp => by
          have hm := hpr_mag p hp
          have hpow : 2 * (2 * M_ex) ^ 3 + 1 = 16 * M_ex ^ 3 + 1 := by ring
          unfold magnitude at hm; omega)
        (by omega)
        (by
          rw [hmu_eq]
          have hmu_le : Exit.μ (Exit.mkCall rc.static rc.params rc.S c.point c.stage) ≤ M_ex := by
            change rc.params.1 ≤ M_ex; omega
          omega)
      rw [hfl_len, hpr_len, hcol_len] at h1
      exact h1
    have hM3_ef : M_ex ^ 3 ≤ (C_st + 200) ^ 3 * B_in ^ e_fit := by
      calc M_ex ^ 3 ≤ ((C_st + 200) * B_in ^ max e_st 2) ^ 3 := Nat.pow_le_pow_left hM_ex_le 3
        _ = (C_st + 200) ^ 3 * B_in ^ (3 * max e_st 2) := by
            rw [mul_pow, ← pow_mul, mul_comm (max e_st 2) 3]
        _ ≤ (C_st + 200) ^ 3 * B_in ^ e_fit :=
            Nat.mul_le_mul_left _ (hpow_le (3 * max e_st 2) (by unfold e_fit; omega))
    have h1 := inputMetric_prod_le (2 : ℕ) (y, s)
    have h2 := inputMetric_prod_le y s
    have h0 : inputMetric (2 : ℕ) = 2 := by rw [inputMetric_nat]; simp
    have hB_le_ef : B_in ≤ B_in ^ e_fit := by
      calc B_in = B_in ^ 1 := (pow_one B_in).symm
        _ ≤ B_in ^ e_fit := hpow_le 1 (by unfold e_fit; omega)
    have hCst_le_cube : 2 * C_st ≤ 2 * (C_st + 200) ^ 3 := by
      have : C_st ≤ (C_st + 200) ^ 3 :=
        (by omega : C_st ≤ C_st + 200).trans (Nat.le_self_pow (by norm_num) _)
      omega
    have hy_ef : inputMetric y ≤ (64 * (C_st + 200) ^ 3 + 20) * B_in ^ e_fit := by
      have ha : 2 * rc.I.m ≤ 2 * B_in ^ e_fit := Nat.mul_le_mul_left _ (hIm_le_B.trans hB_le_ef)
      have hb : 2 * rc.I.n ≤ 2 * B_in ^ e_fit := Nat.mul_le_mul_left _ (hIn_le_B.trans hB_le_ef)
      have hc' : 64 * M_ex ^ 3 ≤ 64 * (C_st + 200) ^ 3 * B_in ^ e_fit := by
        calc 64 * M_ex ^ 3 ≤ 64 * ((C_st + 200) ^ 3 * B_in ^ e_fit) := Nat.mul_le_mul_left _ hM3_ef
          _ = 64 * (C_st + 200) ^ 3 * B_in ^ e_fit := by ring
      have hd' : 14 ≤ 14 * B_in ^ e_fit := by omega
      have hsum : (64 * (C_st + 200) ^ 3 + 20) * B_in ^ e_fit =
          64 * (C_st + 200) ^ 3 * B_in ^ e_fit + 20 * B_in ^ e_fit := by ring
      omega
    calc inputMetric ((2, y, s) : LoopReply SolverCfg Store)
        ≤ 2 + inputMetric y + inputMetric s := by omega
      _ ≤ 2 * B_in ^ e_fit + (64 * (C_st + 200) ^ 3 + 20) * B_in ^ e_fit +
            (2500 + 2 * C_st + 16 * C_tn + 10) * B_in ^ e_fit := by
          have : 2 ≤ 2 * B_in ^ e_fit := by omega
          omega
      _ = (64 * (C_st + 200) ^ 3 + 2 * C_st + 16 * C_tn + 2532) * B_in ^ e_fit := by ring
      _ ≤ C_fit * B_in ^ e_fit := Nat.mul_le_mul_right _ (by unfold C_fit; omega)

/-! ## 3. Good-trajectory single-step lemma and simultaneous replay / `Fits` induction -/

/-- One step along a good binary tape `bits`:
- If `c.left = 0` and `Exit` accepts, `Loop.action` returns `(2, y, s)` with `Exit.flag y = 1`
  and `y = (Exit.exitRun E (ci.store, Exit.mkCall static params S c.point c.stage)).2`.
- Otherwise, `Loop.action` returns `(0, emptyReply, sourceState ... c' xs j')` with preserved
  `Live`, `canonicalStage`, good remaining suffix `(meterLoop ... k' c') j' ≠ none`, and
  `j' + k' * stepBits ≤ tapeNeed`. -/
theorem good_step_facts {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store) (A_exit : ℕ)
    (hSn : rc.static.1.1 = rc.I.n) (hSm : rc.static.1.2.1 = rc.I.m)
    (hFix : Exit.Fixed rc.d E rc.ci.family (joinedBlockView rc.ci rc.num)
      rc.ci.κ rc.ci.W₀ rc.ci.queryWork rc.ci.queryExp rc.ci.store rc.static rc.params rc.S)
    (A_p : ℕ) (hAp_le : A_p ≤ rc.A_setup)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (maxHeadWidth : ℕ)
    (hW : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m)),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) →
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      ((setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2).width ≤ maxHeadWidth)
    (hStoreEq : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (_hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      head.ctx.1.1 = rc.ci.store ∧
      0 < pOut.n ∧
      (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
      (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2))
    (bits : List (Fin 2)) (k' : ℕ) (c : BlockCursor rc.I) (i tapeNeed : ℕ)
    (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
    (hcan : c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase)
    (hGood : (BinaryReplay.run (bits.map Fin.val)
      (meterLoop (blockStep rc.base rc.S rc.w.ell (idealRefine E setupBuild rc)
        (Exit.blockExitWords E rc.ci.store rc.static rc.params rc.S A_exit rc.ci.queryWork))
        none (k' + 1) c) i).1.value ≠ none)
    (hoff : i + (k' + 1) * (Tape.Installed.installedHierarchyBudget rc.d rc.a +
        (2 * rc.w.reps) * maxHeadWidth) ≤ tapeNeed) :
    let xs := bits.map Fin.val
    let step := blockStep rc.base rc.S rc.w.ell (idealRefine E setupBuild rc)
      (Exit.blockExitWords E rc.ci.store rc.static rc.params rc.S A_exit rc.ci.queryWork)
    let s := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store c xs i
    let y := Loop.action E (compiledRefine' E setupBuild) s
    let stepBits := Tape.Installed.installedHierarchyBudget rc.d rc.a +
      (2 * rc.w.reps) * maxHeadWidth
    (∃ k_obj, c.phase = .objective k_obj ∧ c.left = 0 ∧
      let rep := (Exit.exitRun E (rc.ci.store,
        Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2
      Exit.flag rep = 1 ∧ y = (2, rep, s)) ∨
    (∃ (c' : BlockCursor rc.I) (j' : ℕ),
      y = (0, emptyReply, Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store c' xs j') ∧
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c' ∧
      c'.stage = canonicalStage rc.c0.stage rc.w.ell c'.phase ∧
      (BinaryReplay.run xs (meterLoop step none k' c') j').1.value ≠ none ∧
      j' + k' * stepBits ≤ tapeNeed) := by
  intro xs step s y stepBits
  have hτ := startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv
  have hell : rc.w.ell = scaleBits rc.d.R := rc.hw.ell_eq
  let exit := Exit.blockExitWords (I := rc.I) E rc.ci.store rc.static rc.params rc.S A_exit
    rc.ci.queryWork
  cases hl : c.left with
  | zero =>
    have h0 : s.1.1.2.2 = 0 := hl
    have hy_eq : y = Loop.boundaryReply E s := by
      unfold y Loop.action; rw [if_pos h0]
    have hb_out := Boundary.source_output E rc.ci.store rc.static rc.params hSn hSm rc.w.ell rc.S
      A_exit rc.ci.queryWork c
    have hy_enc : y =
        (let r := Boundary.encodeMove ((rc.w.ell, rc.S), rc.static, rc.params) rc.ci.store c
            (boundaryPlan rc.w.ell exit c).value
         (r.1, r.2.2.1, (r.2.1, (xs, i), Trim.sourceStatic rc.base, r.2.2.2.1, rc.cfg,
           r.2.2.2.2))) := by
      rw [hy_eq]; unfold Loop.boundaryReply Loop.boundaryCallInput
      change (let r := Boundary.output E (encodeBlockCursor c, ((rc.w.ell, rc.S), rc.static,
          rc.params), rc.ci.store)
        (r.1, r.2.2.1, (r.2.1, (xs, i), Trim.sourceStatic rc.base, r.2.2.2.1, rc.cfg,
          r.2.2.2.2))) = _
      rw [hb_out]
    have hbc := boundary_correct (A := Exit.Reply) (exit := exit) rc.d rc.τ hτ hell
      (Exit.blockExitWords_correct hτ hFix) c hl hLive
    have hp_bnd : match c.phase with
        | .penalty k => k ≤ 8 * rc.w.ell | .objective k => k ≤ 12 * rc.w.ell := by
      have hv := hLive.shape.valid
      cases hph : c.phase with
      | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
      | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
    have hcan_next := boundaryPlan_canonicalStage rc.c0.stage rc.w.ell exit c hp_bnd hcan
    have hstep_run : BinaryReplay.run xs (step c) i =
        (⟨(boundaryPlan rc.w.ell exit c).value, ⟨1, 0, (boundaryPlan rc.w.ell exit c).cost⟩⟩, i) := by
      simp [step, blockStep, hl, exit]
      rfl
    have hrun_pure : ∀ {α : Type} (a : α) (pos : ℕ), BinaryReplay.run xs (pure a) pos = (a, pos) :=
      fun _ _ => rfl
    have hGood' : (BinaryReplay.run xs (meterLoop step none (k' + 1) c) i).1.value ≠ none := hGood
    rw [meterLoop, BinaryReplay.run_bind, hstep_run] at hGood'
    dsimp only at hGood'
    cases hbv : (boundaryPlan rc.w.ell exit c).value with
    | inl c' =>
      rw [hbv] at hy_enc hbc hcan_next hGood'
      right
      refine ⟨c', i, hy_enc, hbc.1, hcan_next, ?_, ?_⟩
      · simpa only [BinaryReplay.run_bind, hrun_pure, FiniteMeter.prepend] using hGood'
      · calc i + k' * stepBits ≤ i + (k' + 1) * stepBits :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
          _ ≤ tapeNeed := hoff
    | inr o =>
      cases o with
      | none =>
        rw [hbv] at hGood'
        rw [hrun_pure] at hGood'
        exact (hGood' rfl).elim
      | some rep =>
        rw [hbv] at hy_enc
        left
        cases hph : c.phase with
        | penalty kp =>
          exfalso
          unfold boundaryPlan at hbv
          rw [hph] at hbv
          by_cases hk : kp < 8 * rc.w.ell <;> simp [hk] at hbv
        | objective ko =>
          unfold boundaryPlan at hbv
          rw [hph] at hbv
          simp only [Charged.thenDo_value] at hbv
          have hex_val : (exit c.point c.stage).value =
              (if Exit.flag (Exit.exitRun E (rc.ci.store,
                Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2 = 1
              then some (Exit.exitRun E (rc.ci.store,
                Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2 else none) := rfl
          rw [hex_val] at hbv
          by_cases hf : Exit.flag (Exit.exitRun E (rc.ci.store,
              Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2 = 1
          · rw [if_pos hf] at hbv
            simp only [Charged.pay_value] at hbv
            obtain rfl := Option.some.inj (Sum.inr.inj hbv)
            exact ⟨ko, rfl, rfl, hf, hy_enc⟩
          · rw [if_neg hf] at hbv
            dsimp only at hbv
            by_cases hk : ko < 12 * rc.w.ell <;> simp [hk] at hbv
  | succ r =>
    obtain ⟨q, hq, hTrim⟩ := blockTrim_ready rc.d rc.τ rc.base hτ hell rc.S_ge_sharpGrid
      rc.hLay c hLive
    have hrun_pure : ∀ {α : Type} (a : α) (pos : ℕ), BinaryReplay.run xs (pure a) pos = (a, pos) :=
      fun _ _ => rfl
    have hGood' : (BinaryReplay.run xs (meterLoop step none (k' + 1) c) i).1.value ≠ none := hGood
    rw [meterLoop, BinaryReplay.run_bind] at hGood'
    have hstep_run : BinaryReplay.run xs (step c) i =
        let res := BinaryReplay.run xs (idealRefine E setupBuild rc c q) i
        (FiniteMeter.prepend
          ⟨2, 0, (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).cost⟩
          (FiniteMeter.map
            (fun out => match out with | none => Sum.inr none | some p => Sum.inl (c.advance r p))
            res.1),
         res.2) := by
      simp only [step, blockStep, hl, hq, BinaryReplay.run_bind, hrun_pure]
      congr 3; funext out; cases out <;> rfl
    rw [hstep_run] at hGood'
    generalize href : BinaryReplay.run xs (idealRefine E setupBuild rc c q) i = res at hGood'
    rcases res with ⟨z, nextOff⟩
    cases hz : z.value with
    | none =>
      simp only [hz, FiniteMeter.prepend, FiniteMeter.map, hrun_pure] at hGood'
      exact (hGood' rfl).elim
    | some p =>
      have hGood_next : (BinaryReplay.run xs (meterLoop step none k' (c.advance r p)) nextOff).1.value ≠
          none := by
        simpa only [hz, FiniteMeter.prepend, FiniteMeter.map, BinaryReplay.run_bind,
          hrun_pure] using hGood'
      have hwithin := idealRefine_within E setupBuild rc maxHeadWidth hW c q
      have hcnt := (BinaryReplay.run_count xs (idealRefine E setupBuild rc c q) i stepBits hwithin).2
      rw [href] at hcnt
      dsimp only at hcnt
      have hrep_good := idealRefine_replay_good E setupBuild rc A_p hAp_le hParBnd hStoreEq
        c q r hl hLive hTrim hcan bits i p (by rw [href, hz])
      obtain ⟨_, hLive_next, hcan_next, hcomp_eq⟩ := hrep_good
      rw [href] at hcomp_eq
      dsimp only at hcomp_eq
      have h0 : s.1.1.2.2 ≠ 0 := by change c.left ≠ 0; omega
      have hy_eq : y = (0, emptyReply, Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S
          rc.cfg rc.ci.store (c.advance r p) xs nextOff) := by
        unfold y Loop.action
        rw [if_neg h0]
        unfold Loop.activeReply
        have htr : Loop.trimCallInput s = Trim.sourceInput rc.base rc.S (75 * rc.w.ell + 3) c.point := rfl
        rw [htr, Trim.source_output, hq]
        dsimp only [Trim.encodeReply]
        have hst : Loop.withPoint (Loop.withTrimStatic s (Trim.sourceStatic rc.base))
            (StageWords.encodePoint q) =
            Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store
              { c with point := q } xs i := rfl
        rw [if_pos rfl, hst, hcomp_eq]
        unfold Loop.afterRefine Loop.withLeft Loop.sourceState
        simp only [if_true, encodeBlockCursor, BlockCursor.advance, hl, Nat.add_sub_cancel]
        rfl
      right
      refine ⟨c.advance r p, nextOff, hy_eq, hLive_next, hcan_next, hGood_next, ?_⟩
      calc nextOff + k' * stepBits ≤ i + stepBits + k' * stepBits := Nat.add_le_add_right hcnt _
        _ = i + (k' + 1) * stepBits := by ring
        _ ≤ tapeNeed := hoff

/-- Simultaneous induction on `k` proving `Loop.Fits`, `r.1 = 2`, `Exit.flag r.2.1 = 1`, and
the exact `Exit.exitRun` witness on any good binary tape! -/
theorem good_trajectory_replay {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (rc : ReplayCtx Store) (A_exit : ℕ)
    (hSn : rc.static.1.1 = rc.I.n) (hSm : rc.static.1.2.1 = rc.I.m)
    (hFix : Exit.Fixed rc.d E rc.ci.family (joinedBlockView rc.ci rc.num)
      rc.ci.κ rc.ci.W₀ rc.ci.queryWork rc.ci.queryExp rc.ci.store rc.static rc.params rc.S)
    (A_p : ℕ) (hAp_le : A_p ≤ rc.A_setup)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (maxHeadWidth : ℕ)
    (hW : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m)),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) →
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      ((setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2).width ≤ maxHeadWidth)
    (hStoreEq : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (_hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      head.ctx.1.1 = rc.ci.store ∧
      0 < pOut.n ∧
      (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
      (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2))
    (bits : List (Fin 2)) (tapeNeed : ℕ)
    (hFitAll : ∀ (c : BlockCursor rc.I) (j : ℕ),
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      j ≤ tapeNeed →
      let s := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store c
        (bits.map Fin.val) j
      inputMetric ((0, emptyReply, s) : LoopReply SolverCfg Store) ≤ rc.w.metricCap ∧
      (∀ k_obj, c.phase = .objective k_obj → c.left = 0 →
        let rep := (Exit.exitRun E (rc.ci.store,
          Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2
        inputMetric ((2, rep, s) : LoopReply SolverCfg Store) ≤ rc.w.metricCap)) :
    let xs := bits.map Fin.val
    let step := blockStep rc.base rc.S rc.w.ell (idealRefine E setupBuild rc)
      (Exit.blockExitWords E rc.ci.store rc.static rc.params rc.S A_exit rc.ci.queryWork)
    let stepBits := Tape.Installed.installedHierarchyBudget rc.d rc.a +
      (2 * rc.w.reps) * maxHeadWidth
    ∀ (k : ℕ) (c : BlockCursor rc.I) (i : ℕ),
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      (BinaryReplay.run xs (meterLoop step none k c) i).1.value ≠ none →
      i + k * stepBits ≤ tapeNeed →
      let s := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store c xs i
      Loop.Fits E (compiledRefine' E setupBuild) rc.w.metricCap k s ∧
      let r := Loop.runStages E (compiledRefine' E setupBuild) k s
      r.1 = 2 ∧ Exit.flag r.2.1 = 1 ∧
      ∃ c_end : BlockCursor rc.I,
        r.2.1 = (Exit.exitRun E (rc.ci.store,
          Exit.mkCall rc.static rc.params rc.S c_end.point c_end.stage)).2 := by
  intro xs step stepBits k
  induction k with
  | zero =>
    intro c i _ _ hGood _
    exact (hGood rfl).elim
  | succ k' ih =>
    intro c i hLive hcan hGood hoff
    have hstep := good_step_facts E setupBuild rc A_exit hSn hSm hFix A_p hAp_le hParBnd
      maxHeadWidth hW hStoreEq bits k' c i tapeNeed hLive hcan hGood hoff
    dsimp only at hstep ⊢
    rcases hstep with ⟨k_obj, hkph, hleft, hflag, hy_eq⟩ | ⟨c', j', hy_eq, hLive', hcan', hGood', hoff'⟩
    · have hmet := (hFitAll c i hLive hcan (by omega)).2 k_obj hkph hleft
      rw [Loop.Fits, Loop.runStages]
      change (let z := Loop.action E (compiledRefine' E setupBuild) _;
          inputMetric z ≤ rc.w.metricCap ∧ (z.1 = 0 → Loop.Fits E (compiledRefine' E setupBuild) rc.w.metricCap k' z.2.2)) ∧
        (let r := (let z := Loop.action E (compiledRefine' E setupBuild) _;
          if z.1 = 0 then Loop.runStages E (compiledRefine' E setupBuild) k' z.2.2 else z);
          r.1 = 2 ∧ Exit.flag r.2.1 = 1 ∧ ∃ c_end, r.2.1 = _)
      rw [hy_eq]
      refine ⟨⟨hmet, fun h20 => by simp at h20⟩, ?_⟩
      simp only [show (2 : ℕ) ≠ 0 by decide, if_false]
      exact ⟨trivial, hflag, c, rfl⟩
    · have hmet := (hFitAll c' j' hLive' hcan' (by omega)).1
      have hih := ih c' j' hLive' hcan' hGood' hoff'
      rw [Loop.Fits, Loop.runStages]
      change (let z := Loop.action E (compiledRefine' E setupBuild) _;
          inputMetric z ≤ rc.w.metricCap ∧ (z.1 = 0 → Loop.Fits E (compiledRefine' E setupBuild) rc.w.metricCap k' z.2.2)) ∧
        (let r := (let z := Loop.action E (compiledRefine' E setupBuild) _;
          if z.1 = 0 then Loop.runStages E (compiledRefine' E setupBuild) k' z.2.2 else z);
          r.1 = 2 ∧ Exit.flag r.2.1 = 1 ∧ ∃ c_end, r.2.1 = _)
      rw [hy_eq]
      refine ⟨⟨hmet, fun _ => hih.1⟩, ?_⟩
      simp only [if_true]
      exact hih.2

/-! ## 4. Main theorem matching `RefineRegion.stageLoop_good_replay_and_cost` verbatim -/

/-- Extract `wideStartup (x, w, s, xs)` from `wideStartup (x, w, s, [])` without duplicating
the existential witnesses across different tapes `xs`. -/
theorem wideStartup_tape_eq {Store : Type}
    {I : BlockInstance} {L : ℕ}
    (x : ParsedCore) (w : WideSeeds) (store : Store)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : SolverCfg) (c0 : BlockCursor I)
    (h0 : wideStartup (x, w, store, []) =
      ((w.fuel, w.metricCap), Loop.sourceState base static params ell S cfg store c0 [] 0))
    (xs : List ℕ) :
    wideStartup (x, w, store, xs) =
      ((w.fuel, w.metricCap), Loop.sourceState base static params ell S cfg store c0 xs 0) := by
  unfold wideStartup StartupImpl.WideStartup.wideStartupImpl Loop.sourceState at h0 ⊢
  have h1 := congrArg (fun z => z.2.1) h0
  have h2 := congrArg (fun z => z.2.2.2.1) h0
  have h3 := congrArg (fun z => z.2.2.2.2.1) h0
  have h4 := congrArg (fun z => z.2.2.2.2.2.1) h0
  dsimp only at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

set_option maxHeartbeats 1600000 in
/-- Complete proof of `RefineRegion.stageLoop_good_replay_and_cost` (matching the frozen signature
verbatim). -/
theorem stageLoop_good_replay_and_cost_proof {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s))) :
    ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
      (R_loop : VerifiedRegion (Loop.output E (compiledRefine' E setupBuild)))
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
                  let dec := Loop.output E (compiledRefine' E setupBuild) inp
                  dec.1 = 2 ∧
                  Exit.flag dec.2.1 = 1 ∧
                  (∃ x1 : Exit.Call,
                    dec.2.1 = (Exit.exitRun E (ci.store, x1)).2 ∧
                    ExitStaticMatch x1.1
                      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
                    x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
                    Exit.collapse x1 = List.range x1.1.1.1) ∧
                  R_loop.plan.cost inp ≤ T_bound T_q + C_loop * w.fuel * (xs.length + 1)) := by
  -- Obtain all frozen sub-regions and universal constants
  obtain ⟨setupBuild, setupReg, A_s, e_s, hSetup⟩ := Setup.setup_region E
  obtain ⟨paramsReg, A_p, e_p, hParams⟩ := Params.params_region
  obtain ⟨readoutReg, hReadout⟩ := StageRegion.readout_region
  obtain ⟨liftProv, solve, A_g, e_g, A_b, e_b, hsolve, hlift_empty, hlift_gb⟩ :=
    guardEmptyLiftProvider E
  obtain ⟨C_K, e_K, hCK⟩ := callPlan_K_and_fuel_poly
  obtain ⟨C_st, e_st, hStMet⟩ := wideStartup_metric_le (Store := Store)
  obtain ⟨C_hb, e_hb, hHB⟩ := installedHierarchyBudget_joint_poly
  obtain ⟨C_W, e_W, _, _, hTW⟩ := trial_width_and_cost E copyStore liftProv solve A_g e_g A_b e_b
    hsolve hlift_empty hlift_gb
  let resReg : VerifiedRegion (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)) :=
    (Residual.Region.fullRegion E).congr (fun _ => rfl)
  let copyCtx := copyFullCtxRegion copyStore
  let R_ref := compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg
  obtain ⟨R_loop, X_exit, A_exit, C_step, hExitCost, hLoopCost⟩ :=
    StageRegion.stageLoop_region E (copyExtraRegion copyStore) (measureExtraRegion measureStore)
      (compiledRefine' E setupBuild) R_ref
  let A_setup := max (max A_s 1) (A_p + 1)
  let C_w := cwMin A_setup A_p
  let C_V := 4 * (A_s + 1) * (C_K + 4 * e_K + 3000) + 100
  obtain ⟨hCV1, hBundle⟩ := validCall_bundle E setupBuild setupReg A_s e_s hSetup A_p
    (fun x => (hParams x).2) C_K e_K hCK
  obtain ⟨C_ref, e_ref, hCref4, hCore⟩ := refine_cost_core E copyStore setupBuild setupReg A_s e_s
    liftProv solve A_g e_g A_b e_b hsolve hlift_empty hlift_gb paramsReg A_p e_p
    (fun x => (hParams x).1) readoutReg hReadout A_setup C_V hCV1
  -- Assemble universal `(C_loop, e_loop)` covering `tapeNeed`, `metricCap`, `T_q`, and `R_loop.plan.cost`
  let C_tn := 4096 * (C_hb * 3 ^ e_hb + 6 * C_W * C_V + 1)
  let e_tn := max e_hb e_W + 2
  let C_fit := 200 * (C_st + 200) ^ 3 + 100 * C_tn + 10000
  let e_fit := 3 * max e_st 2 + e_tn + 5
  let C_body := C_ref + (A_exit + 1) * 5000 + 2 * C_step + 40000
  let C_loop := max (max C_tn C_fit) (max (4096 * C_body + 2 * C_step + 200) (max C_ref 200))
  let e_loop := max (max e_tn e_fit) (e_ref + 3)
  refine ⟨setupBuild, R_loop, A_setup, C_w, C_loop, e_loop, ?_⟩
  intro a ci hm Rpub hR2 hRdims hRcurv hE w hw g num hcol I d T_bound
  have hτ := startTau_of_core ci num hm Rpub hR2 hRdims hRcurv
  have hell : w.ell = scaleBits d.R := hw.ell_eq
  have hell1 : 1 ≤ w.ell := by rw [hell]; exact scaleBits_pos d.data.two_le
  have hS1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hAp_le : A_p ≤ A_setup := by unfold A_setup; omega
  have hCw_le : cwMin A_setup A_p ≤ C_w := le_rfl
  -- Instantiate `wideStartup_spec` once on `xs = []` to obtain the canonical `(base, static, params, cfg, c0)`
  obtain ⟨base, static, params, cfg, c0, hEq0, hLay, hcfg, hFix, hColId, hMatch, hParMk, hPar2,
      hLive0, hStage0, hRank0, hSn, hSm⟩ :=
    wideStartup_spec E ci hm Rpub hR2 hRdims hRcurv hE a A_setup C_w w hw [] num hcol
  let rc : ReplayCtx Store :=
    { ci := ci, hm := hm, Rpub := Rpub, hR2 := hR2, hRdims := hRdims, hRcurv := hRcurv,
      a := a, A_setup := A_setup, C_w := C_w, w := w, hw := hw, num := num,
      base := base, static := static, params := params, cfg := cfg, c0 := c0,
      hLay := hLay, hcfg := hcfg, hStage0 := hStage0, hLive0 := hLive0, hRank0 := hRank0 }
  -- Define `maxHeadWidth`, `stepBits`, `tapeNeed`, `step`, `goodTape`
  let L_rat := ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)
  have hLrat_ge1 : 1 ≤ L_rat :=
    Nat.mul_pos (ratio_L_sqrtEps_le ci hm Rpub hR2 hRdims hRcurv num).2 (Nat.succ_pos _)
  let maxHeadWidth := C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W
  let stepBits := Tape.Installed.installedHierarchyBudget d a + (2 * w.reps) * maxHeadWidth
  let tapeNeed := w.fuel * stepBits
  let step := blockStep rc.base rc.S rc.w.ell (idealRefine E setupBuild rc)
    (Exit.blockExitWords E rc.ci.store rc.static rc.params rc.S A_exit rc.ci.queryWork)
  let goodTape : List (Fin 2) → Prop := fun bits =>
    (BinaryReplay.run (bits.map Fin.val) (meterLoop step none w.fuel c0) 0).1.value ≠ none
  -- Prove the 3 call-bundle facts (`hW`, `hStoreEq`, `hMountBundle`) once from `hBundle`!
  have hCpr_le : rc.C_price ≤
      2 ^ (10000000 * (A_setup + 100) * (cutDegree a + 1) * (w.ell + 1)) :=
    priceReserveCap_le A_setup (cutDegree a) w.ell
  have hCallInfo : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (_hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let head := (setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a hτ rc.C_price rc.S hLive hTrim
        (Tape.Installed.familyCuts (some f)) hsg
      head.width ≤ maxHeadWidth ∧
      head.ctx.1.1 = rc.ci.store ∧
      ∃ m : BlockFlow.Word.Mount rc.d (Setup.FullCtx Store) call (ci_blockWidth rc.ci rc.num),
        m.n = pOut.n ∧
        head = Trial.headOf m.ctx (m.mounted (Residual.residualF E)) m.slot ∧
        m.Valid (Residual.residualF E) ∧
        Trial.Reads (Setup.liftProvider E) head m.oracle ∧
        m.layout.tail = rc.I.G.tail ∧
        m.layout.head = rc.I.G.head ∧
        (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
        (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
        (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2) := by
    intro c q r f hr hLive hTrim hsg hnodup hStB
    obtain ⟨V, m, hMeets, hm_ctx, hm_n, hm_slot, hhead_eq, hmValid, hreads, hresFine,
      _, _, hm_tail, hm_head, hm_inc, _, _, halpha_p, hh_p, hV1, hV_le, hn_le,
      hsc1, hsc2, hsc3, hsc4, hr1, hr2, hr3, hr4, hr5, hr6, _, _,
      hP_le, htab_le, hfuelP_le, hcw_le, hcbits, hlh, hlH, hcut, hprB, hU, hQM, hrate, hov⟩ :=
      hBundle ci hm Rpub hR2 hRdims hRcurv hE a w hw base static params cfg rc.C_price
        c q r [] 0 f hcfg hCpr_le hStB hr hLive hTrim hsg hnodup
    -- Finite grid max for dummy `T_q` to extract `head.width` from `hTW`!
    let T_dum : ℕ :=
      ((List.range (4 * w.smallSum + 1)).flatMap fun W =>
        (List.range (4 * w.smallSum + 1)).map fun b => ci.queryWork W b).foldl max 0
    have hT_dum : ∀ W b, W ≤ 4 * w.smallSum → b ≤ 4 * w.smallSum → ci.queryWork W b ≤ T_dum := by
      have hfold : ∀ (l : List ℕ) (acc a : ℕ), a ∈ l → a ≤ l.foldl max acc := by
        intro l
        induction l with
        | nil => intro _ _ ha; cases ha
        | cons x xs ih =>
          intro acc a ha
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp ha with rfl | hmem
          · have hmono : ∀ (ys : List ℕ) (z : ℕ), z ≤ ys.foldl max z := by
              intro ys; induction ys with
              | nil => intro z; exact le_rfl
              | cons u us ihu => intro z; simp only [List.foldl_cons]; exact (le_max_left z u).trans (ihu _)
            exact (le_max_right acc a).trans (hmono xs _)
          · exact ih _ a hmem
      intro W b hW' hb'
      refine hfold _ 0 _ ?_
      rw [List.mem_flatMap]
      refine ⟨W, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      exact ⟨b, List.mem_range.mpr (by omega), rfl⟩
    have hwidth_le := (hTW ci hm Rpub hR2 hRdims hRcurv hE a A_setup C_w w hw _ A_s (cutDegree a)
      (wData A_setup A_p (cutDegree a) w.ell ci.W₀) V _ _ m rfl hMeets hm_ctx hm_n hm_slot
      hhead_eq hmValid hreads hresFine C_V hCV1 hV1 hV_le hn_le hsc1 hsc2 hsc3 hsc4
      hr1 hr2 hr3 hr4 hr5 hr6 hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut hprB hU hQM
      hrate hov T_dum hT_dum).1
    exact ⟨hwidth_le, hMeets.1, m, hm_n, hhead_eq, hmValid, hreads, hm_tail, hm_head, hm_inc,
      halpha_p, hh_p⟩
  have hStageOfCan : ∀ (c : BlockCursor rc.I),
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) := fun c hc hcan => by
    rw [hcan]
    refine canonicalStage_bounded rc.hStage0 c.phase ?_
    have hv := hc.shape.valid
    have hell_rc : rc.w.ell = scaleBits rc.d.R := rc.hw.ell_eq
    cases hph : c.phase with
    | penalty k => rw [hph] at hv; change k ≤ 8 * scaleBits rc.d.R at hv; omega
    | objective k => rw [hph] at hv; change k ≤ 12 * scaleBits rc.d.R at hv; omega
  have hW_fn : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m)),
      c.left = r + 1 →
      BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
      BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q →
      CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R) →
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      ((setupBuild (rc.ci.store, mkSetupWords' st cw pOut)).2).width ≤ maxHeadWidth :=
    fun c q r f hr hLive hTrim hsg hnd hcan =>
      (hCallInfo c q r f hr hLive hTrim hsg hnd (hStageOfCan c hLive hcan)).1
  have hStoreEq_fn : ∀ (c : BlockCursor rc.I) (q : PointData rc.I.n rc.I.m rc.I.J) (r : ℕ)
      (f : Impl.Sampling.Family (rc.I.n + rc.I.m))
      (_hr : c.left = r + 1)
      (hLive : BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c)
      (hTrim : BlockFlow.Word.TrimReady rc.d rc.τ rc.C_price rc.S c q)
      (hsg : CutCoords.SparseGuarantee (splitGraph rc.I.G) (splitWeights rc.I (q.primal rc.S))
        (Tape.Installed.familyCuts (some f)) (cutQuality rc.d.R rc.a) (cutOverlap rc.d.R)),
      (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
      StageWordsBounded c.stage (2 ^ (60 * rc.w.ell + 60)) →
      let cw := Impl.Hierarchy.DriverWords.familyWords f
      let pOut := Params.params (mkParamsInput' rc.cfg cw.1.length c.left)
      let st := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg
        rc.ci.store { c with point := q } [] 0
      let sWords := mkSetupWords' st cw pOut
      let head := (setupBuild (rc.ci.store, sWords)).2
      let call := BlockFlow.Word.liveCall rc.d rc.a
        (startTau_of_core rc.ci rc.num rc.hm rc.Rpub rc.hR2 rc.hRdims rc.hRcurv)
        rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
      head.ctx.1.1 = rc.ci.store ∧
      0 < pOut.n ∧
      (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
      (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2) := by
    intro c q r f hr hLive hTrim hsg hnd hStB
    obtain ⟨_, hst, m, hm_n, _, _, _, _, _, _, halpha, hh⟩ :=
      hCallInfo c q r f hr hLive hTrim hsg hnd hStB
    have hn_pos : 0 < (Params.params (mkParamsInput' rc.cfg
        (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left)).n := by
      rw [← hm_n]
      exact lt_of_lt_of_le (Nat.pow_pos two_pos) m.enough
    exact ⟨hst, hn_pos, halpha, hh⟩
  have hPar3 : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size) := by
    intro x y a ha
    refine (hParams x).2 a ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl <;> simp only [y, true_or, or_true]
  -- Bound `tapeNeed` using `C_tn, e_tn`
  have hTape_tn : tapeNeed ≤ C_tn * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
      w.smallSum ^ e_tn := by
    have hIn_2m : I.n ≤ 2 * I.m := connected_n_le_two_m I.G d.connected hm
    have har1 : 1 ≤ ci.arity := (ci_blockWidth ci num).1
    have hfuel_le : w.fuel ≤ 4096 * w.smallSum ^ 2 := by
      rw [hw.fuel_eq]
      have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      have h1 : 8 * w.ell + 12 * w.ell + 1 ≤ 21 * w.smallSum := by omega
      have h2 : 169 * w.ell + 1 ≤ 170 * w.smallSum := by omega
      have h3 : (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1) ≤ 3570 * w.smallSum ^ 2 := by
        calc (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1)
            ≤ (21 * w.smallSum) * (170 * w.smallSum) := Nat.mul_le_mul h1 h2
          _ = 3570 * w.smallSum ^ 2 := by rw [sq]; ring
      have h4 : w.smallSum ≤ w.smallSum ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hS1
      have h5 : 1 ≤ w.smallSum ^ 2 := Nat.one_le_pow 2 _ hS1
      omega
    have ha_le_S : a ≤ w.smallSum := by
      have h1 : cutDegree a + 1 ≤ w.unit := by
        calc cutDegree a + 1 ≤ (cutDegree a + 1) * 1 := by omega
          _ ≤ (cutDegree a + 1) *
              (C_w * (cutDegree a + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
                w.ell + w.kappaBits + ci.W₀ + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ w.unit := hw.unit_ge
      have h2 : a ≤ cutDegree a := by unfold cutDegree; omega
      unfold WideSeeds.smallSum; omega
    have hhb : Tape.Installed.installedHierarchyBudget d a ≤
        C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W := by
      have h1 := hHB d a
      have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      have h2 : scaleBits d.R + a + 1 ≤ 3 * w.smallSum := by
        rw [← hell]; omega
      have h3 : (scaleBits d.R + a + 1) ^ e_hb ≤ 3 ^ e_hb * w.smallSum ^ max e_hb e_W := by
        calc (scaleBits d.R + a + 1) ^ e_hb ≤ (3 * w.smallSum) ^ e_hb := Nat.pow_le_pow_left h2 _
          _ = 3 ^ e_hb * w.smallSum ^ e_hb := mul_pow _ _ _
          _ ≤ 3 ^ e_hb * w.smallSum ^ max e_hb e_W :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ _))
      have h4 : I.n + I.m + 1 ≤ I.n + I.m * ci.arity + I.K + 1 := by
        have : I.m ≤ I.m * ci.arity := Nat.le_mul_of_pos_right _ har1
        omega
      calc Tape.Installed.installedHierarchyBudget d a
          ≤ C_hb * (I.n + I.m + 1) * (scaleBits d.R + a + 1) ^ e_hb := h1
        _ ≤ C_hb * (I.n + I.m * ci.arity + I.K + 1) * (3 ^ e_hb * w.smallSum ^ max e_hb e_W) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h3
        _ = C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * w.smallSum ^ max e_hb e_W := by ring
        _ ≤ C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W := by
            have : C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) ≤
                C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat :=
              Nat.le_mul_of_pos_right _ hLrat_ge1
            exact Nat.mul_le_mul_right _ this
    have hmw : (2 * w.reps) * maxHeadWidth ≤
        6 * C_W * C_V * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
          w.smallSum ^ max e_hb e_W := by
      have hnm : (I.n + I.m) * ci.arity ≤ 3 * (I.n + I.m * ci.arity + I.K + 1) := by
        have : I.n + I.m ≤ 3 * I.m := by omega
        calc (I.n + I.m) * ci.arity ≤ (3 * I.m) * ci.arity := Nat.mul_le_mul_right _ this
          _ = 3 * (I.m * ci.arity) := by ring
          _ ≤ 3 * (I.n + I.m * ci.arity + I.K + 1) := by omega
      have hpw : w.smallSum ^ e_W ≤ w.smallSum ^ max e_hb e_W :=
        Nat.pow_le_pow_right hS1 (le_max_right _ _)
      calc (2 * w.reps) * (C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W)
          = 2 * C_W * C_V * w.reps * ((I.n + I.m) * ci.arity) * L_rat * w.smallSum ^ e_W := by ring
        _ ≤ 2 * C_W * C_V * (w.reps + 1) * (3 * (I.n + I.m * ci.arity + I.K + 1)) * L_rat *
              w.smallSum ^ max e_hb e_W :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right L_rat
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) hnm))
              hpw
        _ = 6 * C_W * C_V * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
              w.smallSum ^ max e_hb e_W := by ring
    have hsb : stepBits ≤ (C_hb * 3 ^ e_hb + 6 * C_W * C_V + 1) * (w.reps + 1) *
        (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W := by
      have hhb' : Tape.Installed.installedHierarchyBudget d a ≤
          C_hb * 3 ^ e_hb * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
            w.smallSum ^ max e_hb e_W := by
        calc Tape.Installed.installedHierarchyBudget d a
            ≤ C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
                w.smallSum ^ max e_hb e_W := hhb
          _ = (C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
                w.smallSum ^ max e_hb e_W) * 1 := (Nat.mul_one _).symm
          _ ≤ (C_hb * 3 ^ e_hb * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
                w.smallSum ^ max e_hb e_W) * (w.reps + 1) :=
              Nat.mul_le_mul_left _ (Nat.succ_pos _)
          _ = C_hb * 3 ^ e_hb * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
                w.smallSum ^ max e_hb e_W := by ring
      have hsum : (C_hb * 3 ^ e_hb + 6 * C_W * C_V + 1) * (w.reps + 1) *
          (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W =
          C_hb * 3 ^ e_hb * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
            w.smallSum ^ max e_hb e_W +
          6 * C_W * C_V * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
            w.smallSum ^ max e_hb e_W +
          (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W := by
        ring
      change Tape.Installed.installedHierarchyBudget d a + (2 * w.reps) * maxHeadWidth ≤ _
      omega
    calc tapeNeed = w.fuel * stepBits := rfl
      _ ≤ (4096 * w.smallSum ^ 2) *
            ((C_hb * 3 ^ e_hb + 6 * C_W * C_V + 1) * (w.reps + 1) *
              (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ max e_hb e_W) :=
          Nat.mul_le_mul hfuel_le hsb
      _ = C_tn * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat *
            w.smallSum ^ e_tn := by
          unfold C_tn e_tn; rw [pow_add]; ring
  refine ⟨tapeNeed, goodTape, ?_, ?_, ?_⟩
  · -- Goal 1: `tapeNeed` bound
    have hrew : C_loop * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) *
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
        (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e_loop =
        C_loop * (w.reps + 1) * (I.n + I.m * ci.arity + I.K + 1) * L_rat * w.smallSum ^ e_loop := by
      dsimp only [L_rat, WideSeeds.smallSum]; ring
    rw [hrew]
    refine hTape_tn.trans ?_
    have hC : C_tn ≤ C_loop := (le_max_left _ _).trans (le_max_left _ _)
    have he : e_tn ≤ e_loop := (le_max_left _ _).trans (le_max_left _ _)
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_right L_rat
        (Nat.mul_le_mul_right (I.n + I.m * ci.arity + I.K + 1)
          (Nat.mul_le_mul_right (w.reps + 1) hC)))
      (Nat.pow_le_pow_right hS1 he)
  · -- Goal 2: `tapeFraction` bound via `idealLoop_contract` + `StageLoop.Contract.counted`
    intro N hN
    obtain ⟨_, hContract⟩ := idealLoop_contract E setupBuild copyCtx liftProv resReg rc A_exit
      hFix maxHeadWidth hW_fn A_p hAp_le hPar3
      (fun c q r f hr hLive hTrim hsg hnd hStB =>
        (hCallInfo c q r f hr hLive hTrim hsg hnd hStB).2.2)
    have hcan0 : c0.stage = canonicalStage c0.stage w.ell c0.phase := by
      rw [rc.c0_initial.1]; rfl
    have hcounted := hContract.counted w.fuel N c0 ⟨(hLive0 rc.C_price).shape, hcan0⟩
      ⟨hLive0 rc.C_price, hcan0⟩ (le_of_eq hRank0) hN
    have hrisk := risk_total_le a A_setup C_w Rpub ci.κ ci.W₀ w hR2 hw
    have hev : (fun bs : List Bool => ¬ goodTape (bs.map fun b => if b then 1 else 0)) =
        (fun bs : List Bool =>
          (StoredTape.replay (meterLoop step none w.fuel c0) bs).1.value = none) := by
      funext bs
      have hmap : (bs.map fun b : Bool => if b then (1 : Fin 2) else 0).map Fin.val =
          bs.map Bool.toNat := by
        rw [List.map_map]
        refine List.map_congr_left fun b _ => ?_
        cases b <;> rfl
      simp only [goodTape, hmap, not_not, StoredTape.replay]
    rw [hev]
    exact hcounted.trans hrisk
  · -- Goal 3: good-trajectory replay, Stage 2 witness, and `R_loop.plan.cost`
    intro bits _ hGood T_q hTq xs inp hCap
    have hinp_eq : inp = ((w.fuel, w.metricCap),
        Loop.sourceState base static params w.ell rc.S cfg ci.store c0 xs 0) :=
      wideStartup_tape_eq (ci.toParsed Rpub) w ci.store base static params w.ell rc.S cfg c0 hEq0 xs
    have hcan0 : c0.stage = canonicalStage c0.stage w.ell c0.phase := by
      rw [rc.c0_initial.1]; rfl
    -- Metric cap check for `good_trajectory_replay`
    have hSt0_met : inputMetric (Loop.sourceState base static params w.ell rc.S cfg ci.store c0 xs 0) ≤
        C_st * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e_st := by
      have h := hStMet (ci.toParsed Rpub, w, ci.store, xs)
      dsimp only at h
      rw [show wideStartup (ci.toParsed Rpub, w, ci.store, xs) = inp from rfl, hinp_eq] at h
      exact h
    have hFit_le_cap : C_fit *
        (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e_fit ≤ w.metricCap := by
      have hB1 : 1 ≤ inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale := by
        have : 2 ≤ w.baseScale := by unfold WideSeeds.baseScale; omega
        omega
      have hCf : C_fit ≤ C_loop := (le_max_right _ _).trans (le_max_left _ _)
      have hef : e_fit ≤ e_loop := (le_max_right _ _).trans (le_max_left _ _)
      exact (Nat.mul_le_mul hCf (Nat.pow_le_pow_right hB1 hef)).trans hCap
    have hFitAll : ∀ (c : BlockCursor rc.I) (j : ℕ),
        BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c →
        c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase →
        j ≤ tapeNeed →
        let s := Loop.sourceState rc.base rc.static rc.params rc.w.ell rc.S rc.cfg rc.ci.store c xs j
        inputMetric ((0, emptyReply, s) : LoopReply SolverCfg Store) ≤ rc.w.metricCap ∧
        (∀ k_obj, c.phase = .objective k_obj → c.left = 0 →
          let rep := (Exit.exitRun E (rc.ci.store,
            Exit.mkCall rc.static rc.params rc.S c.point c.stage)).2
          inputMetric ((2, rep, s) : LoopReply SolverCfg Store) ≤ rc.w.metricCap) := by
      intro c j hc hcan hj
      have hlm := loopReply_metric_le E rc A_p hCw_le hFix hColId C_st e_st C_tn e_tn xs hSt0_met
        c j hc hcan (hj.trans hTape_tn)
      exact ⟨hlm.1.trans hFit_le_cap, fun k_obj hkph hleft => (hlm.2 k_obj hkph hleft).trans hFit_le_cap⟩
    -- Run simultaneous replay & `Fits` induction!
    have hRep := good_trajectory_replay E setupBuild rc A_exit hSn hSm hFix A_p hAp_le
      hPar3 maxHeadWidth hW_fn hStoreEq_fn bits tapeNeed hFitAll
      w.fuel c0 0 (hLive0 rc.C_price) hcan0 hGood (by rw [zero_add])
    have hdec_eq : Loop.output E (compiledRefine' E setupBuild) inp =
        Loop.decision (Loop.runStages E (compiledRefine' E setupBuild) w.fuel
          (Loop.sourceState base static params w.ell rc.S cfg ci.store c0 xs 0)) := by
      rw [hinp_eq]
      exact Loop.output_eq E (compiledRefine' E setupBuild) _ hRep.1
    obtain ⟨hr2, hflag1, c_end, hrend⟩ := hRep.2
    have hdec_val : Loop.output E (compiledRefine' E setupBuild) inp =
        (2, (Loop.runStages E (compiledRefine' E setupBuild) w.fuel
          (Loop.sourceState base static params w.ell rc.S cfg ci.store c0 xs 0)).2.1,
          (Loop.runStages E (compiledRefine' E setupBuild) w.fuel
          (Loop.sourceState base static params w.ell rc.S cfg ci.store c0 xs 0)).2.2.2.1.2) := by
      rw [hdec_eq]; unfold Loop.decision; rw [if_pos hr2]
    -- Now prove the all-path cost bound via `hLoopCost`!
    let Inv : LoopState SolverCfg Store → Prop := fun s =>
      ∃ (k : ℕ) (c : BlockCursor rc.I) (i : ℕ),
        s = Loop.sourceState base static params w.ell rc.S cfg ci.store c xs i ∧
        BlockFlow.Word.Live rc.d rc.τ rc.C_price rc.S c ∧
        c.stage = canonicalStage rc.c0.stage rc.w.ell c.phase ∧
        (BinaryReplay.run xs (meterLoop step none k c) i).1.value ≠ none ∧
        i + k * stepBits ≤ tapeNeed
    have hInv0 : Inv inp.2 := by
      rw [hinp_eq]
      exact ⟨w.fuel, c0, 0, rfl, hLive0 rc.C_price, hcan0, hGood, by simp [tapeNeed, stepBits]⟩
    have hInvStep : ∀ s, Inv s → (Loop.action E (compiledRefine' E setupBuild) s).1 = 0 →
        Inv (Loop.action E (compiledRefine' E setupBuild) s).2.2 := by
      intro s ⟨k, c, i, hs, hLive, hcan, hGk, hoff⟩ hcont
      cases k with
      | zero => exact (hGk rfl).elim
      | succ k' =>
        rw [hs] at hcont ⊢
        rcases good_step_facts E setupBuild rc A_exit hSn hSm hFix A_p hAp_le
            hPar3 maxHeadWidth hW_fn hStoreEq_fn bits k' c i tapeNeed
            hLive hcan hGk hoff with
          ⟨_, _, _, _, hy_eq⟩ | ⟨c', j', hy_eq, hLive', hcan', hG', hoff'⟩
        · rw [hy_eq] at hcont; simp at hcont
        · rw [hy_eq]; exact ⟨k', c', j', rfl, hLive', hcan', hG', hoff'⟩
    -- Per-step body bound `B`
    have h200_Cloop : 200 ≤ C_loop :=
      (le_max_right C_ref 200).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hTq_200 : ∀ W b, W ≤ 200 * w.smallSum → b ≤ 200 * w.smallSum → ci.queryWork W b ≤ T_q :=
      fun W b hW' hb' => hTq W b
        (hW'.trans (Nat.mul_le_mul_right _ h200_Cloop))
        (hb'.trans (Nat.mul_le_mul_right _ h200_Cloop))
    have hTq_4 : ∀ W b, W ≤ 4 * w.smallSum → b ≤ 4 * w.smallSum → ci.queryWork W b ≤ T_q :=
      fun W b hW' hb' => hTq_200 W b (by omega) (by omega)
    obtain ⟨hClSt, hRmSt, hExWork⟩ := exitStatic_work_bounds E ci hm Rpub hR2 hRdims hRcurv
      a A_setup C_w w hw static params A_exit T_q hFix hColId hMatch hParMk hTq_200
    have hcfg_len : cfgLen cfg ≤ 10 * (I.n + I.m + I.J + 1) :=
      cfgLen_le ci hm Rpub hR2 hRdims hRcurv a w hcfg
    have hJ_le_m : I.J ≤ I.m := by
      simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
    have har1 : 1 ≤ ci.arity := (ci_blockWidth ci num).1
    let D_core := I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1
    let M_core := copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
      D_core * L_rat + 1
    have hdims_le_M : I.n + I.m + I.J + I.K + 1 ≤ 3 * M_core := by
      have hm_le : I.m ≤ I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
        have h1 : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
          Nat.mul_pos (Nat.pow_pos har1) (by have := Nat.pow_pos (n := 2) har1; omega)
        calc I.m = I.m * 1 := (Nat.mul_one _).symm
          _ ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := Nat.mul_le_mul_left _ h1
          _ = I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by ring
      have hK_le : I.K ≤ I.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
      have hD_le : D_core ≤ D_core * L_rat := Nat.le_mul_of_pos_right _ hLrat_ge1
      omega
    let B_core := C_body * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)
    let B := B_core + 8 * xs.length
    have hStepBnd : ∀ s, Inv s →
        Loop.stepBodyBound E X_exit (compiledRefine' E setupBuild) R_ref
          (copyExtraRegion copyStore) (measureExtraRegion measureStore) C_step s ≤ B := by
      intro s ⟨k, c, i, hs, hLive, hcan, hGk, hoff⟩
      cases k with
      | zero => exact (hGk rfl).elim
      | succ k' =>
        subst hs
        set s0 := Loop.sourceState base static params w.ell rc.S cfg ci.store c xs i
        set y := Loop.action E (compiledRefine' E setupBuild) s0
        have hcopy : (copyExtraRegion copyStore).plan.cost (cfg, ci.store) ≤
            300 * cfgLen cfg + copyStore.plan.cost ci.store + 2 :=
          copyExtraRegion_cost copyStore (cfg, ci.store)
        have hcl_r : ClonePlan.work (loopConcrete ((0, emptyReply, s0) : LoopReply SolverCfg Store)) ≤
            7 * xs.length + 70 * (I.n + I.m + I.J + 1) + ClonePlan.work (static, params) + 200 := by
          have h1 := cloneWork_loopConcrete_le base static params w.ell rc.S cfg ci.store c xs i
            0 emptyReply hLay.members
          simpa only [emptyReply, List.length_nil, zero_add] using h1
        -- Bound `y`'s store, reply lengths, `measureExtra`, and `RawMetricPlan.work (loopConcrete y)`!
        have hy_common :
            (measureExtraRegion measureStore).plan.cost y.2.2.2.2.2.2 +
              RawMetricPlan.work (loopConcrete y) ≤
            500 * cfgLen cfg + measureStore.plan.cost ci.store + 4 +
              (I.m + I.n + xs.length + 20 * (I.n + I.m + I.J + 1) +
                RawMetricPlan.work (static, params) + 100) := by
          rcases good_step_facts E setupBuild rc A_exit hSn hSm hFix A_p hAp_le
              hPar3 maxHeadWidth hW_fn hStoreEq_fn bits k' c i tapeNeed
              hLive hcan hGk hoff with
            ⟨k_obj, hkph, hleft, _, hy_eq⟩ | ⟨c', j', hy_eq, _, _, _, _⟩
          · have hmeas := measureExtraRegion_cost measureStore (cfg, ci.store)
            have hrm := rawMetricWork_loopConcrete_le base static params w.ell rc.S cfg ci.store
              c xs i 2
              (Exit.exitRun E (ci.store, Exit.mkCall static params rc.S c.point c.stage)).2
              hLay.members
            have hfl_len : (Exit.exitRun E (ci.store,
                Exit.mkCall static params rc.S c.point c.stage)).2.2.1.length = I.m := by
              simp only [Exit.exitRun, Exit.flowOut, ForestWords.Add.output, List.length_map,
                List.length_range]
              exact hFix.rep.lower_length
            have hpr_len : (Exit.exitRun E (ci.store,
                Exit.mkCall static params rc.S c.point c.stage)).2.2.2.1.length = I.n := by
              change (Exit.priceOut (Exit.mkCall static params rc.S c.point c.stage)).length = I.n
              simp only [Exit.priceOut, List.length_map]
              change (Exit.collapse (Exit.baseCall static params)).length = I.n
              rw [hColId, List.length_range]
            dsimp only at hmeas
            change RawMetricPlan.work (loopConcrete (2, _, s0)) ≤
              (Exit.exitRun E (ci.store, Exit.mkCall static params rc.S c.point c.stage)).2.2.1.length +
                (Exit.exitRun E (ci.store, Exit.mkCall static params rc.S c.point c.stage)).2.2.2.1.length +
                xs.length + 20 * (I.n + I.m + I.J + 1) + RawMetricPlan.work (static, params) + 100 at hrm
            change (measureExtraRegion measureStore).plan.cost
                (Loop.action E (compiledRefine' E setupBuild) s0).2.2.2.2.2.2 +
              RawMetricPlan.work (loopConcrete (Loop.action E (compiledRefine' E setupBuild) s0)) ≤ _
            rw [hy_eq]
            rw [hfl_len, hpr_len] at hrm
            exact Nat.add_le_add hmeas hrm
          · have hmeas := measureExtraRegion_cost measureStore (cfg, ci.store)
            have hrm := rawMetricWork_loopConcrete_le base static params w.ell rc.S cfg ci.store
              c' xs j' 0 emptyReply hLay.members
            dsimp only at hmeas
            change RawMetricPlan.work (loopConcrete (0, emptyReply,
                Loop.sourceState base static params w.ell rc.S cfg ci.store c' xs j')) ≤
              0 + 0 + xs.length + 20 * (I.n + I.m + I.J + 1) +
                RawMetricPlan.work (static, params) + 100 at hrm
            change (measureExtraRegion measureStore).plan.cost
                (Loop.action E (compiledRefine' E setupBuild) s0).2.2.2.2.2.2 +
              RawMetricPlan.work (loopConcrete (Loop.action E (compiledRefine' E setupBuild) s0)) ≤ _
            rw [hy_eq]
            exact Nat.add_le_add hmeas (hrm.trans (by omega))
        -- Bound `Loop.actionBound`!
        have hact_bnd : Loop.actionBound E X_exit (compiledRefine' E setupBuild) R_ref C_step s0 ≤
            C_ref * (w.reps + 1) * M_core * w.smallSum ^ e_ref +
            (A_exit + 1) * 5000 * M_core * w.smallSum +
            2000 * M_core * w.smallSum + C_step + 1000 := by
          unfold Loop.actionBound
          cases hl : c.left with
          | zero =>
            have h0 : s0.1.1.2.2 = 0 := hl
            rw [if_pos h0]
            have hov := Boundary.overhead_source static params hSn hSm w.ell rc.S ci.store c
            have hcall_eq : Boundary.exitCall (Loop.boundaryCallInput s0) =
                Exit.mkCall static params rc.S c.point c.stage :=
              Boundary.source_exitCall static params hSn hSm w.ell rc.S ci.store c
            have hex_cost : (if s0.1.1.1 = 0 then 0
                else X_exit.plan.cost (ci.store, Boundary.exitCall (Loop.boundaryCallInput s0)) +
                  ClonePlan.work (static, params)) ≤
                Exit.exitWork A_exit ci.queryWork (Exit.baseCall static params) +
                  ClonePlan.work (static, params) := by
              split_ifs
              · exact Nat.zero_le _
              · rw [hcall_eq]
                exact Nat.add_le_add_right
                  (hExitCost I d ci.family (joinedBlockView ci num) ci.κ ci.W₀ ci.queryWork
                    ci.queryExp ci.store _ (hFix.ready c.point c.stage)) _
            have hEx_M : Exit.exitWork A_exit ci.queryWork (Exit.baseCall static params) ≤
                (A_exit + 1) * 5000 * M_core * w.smallSum := by
              have h1 : I.n + I.m + I.K * (1 + T_q) + 1 ≤ M_core := by
                have hm_le : I.m ≤ I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
                  have h1 : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
                    Nat.mul_pos (Nat.pow_pos har1) (by have := Nat.pow_pos (n := 2) har1; omega)
                  calc I.m = I.m * 1 := (Nat.mul_one _).symm
                    _ ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := Nat.mul_le_mul_left _ h1
                    _ = I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by ring
                have hD_le : D_core ≤ D_core * L_rat := Nat.le_mul_of_pos_right _ hLrat_ge1
                omega
              exact hExWork.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))
            have hCl_M : ClonePlan.work (static, params) +
                Boundary.overhead (Loop.boundaryCallInput s0) ≤
                2000 * M_core * w.smallSum + 1000 := by
              change ClonePlan.work (static, params) +
                Boundary.overhead (encodeBlockCursor c, ((w.ell, rc.S), static, params), ci.store) ≤ _
              change Boundary.overhead (encodeBlockCursor c, ((w.ell, rc.S), static, params), ci.store) =
                6 * I.n + 15 * I.m + 6 * I.J + 200 at hov
              rw [hov]
              have hClSt' : ClonePlan.work (static, params) ≤ 70 * (I.n + I.m + I.J + I.K + 1) + 100 :=
                hClSt
              have h2000 : 2000 * M_core ≤ 2000 * M_core * w.smallSum := Nat.le_mul_of_pos_right _ hS1
              omega
            change (if s0.1.1.1 = 0 then 0
              else X_exit.plan.cost (ci.store, Boundary.exitCall (Loop.boundaryCallInput s0)) +
                ClonePlan.work (static, params)) +
              Boundary.overhead (Loop.boundaryCallInput s0) + C_step ≤ _
            omega
          | succ r =>
            have h0 : s0.1.1.2.2 ≠ 0 := by change c.left ≠ 0; omega
            rw [if_neg h0]
            obtain ⟨q, hq, hTrim⟩ := blockTrim_ready rc.d rc.τ rc.base hτ hell rc.S_ge_sharpGrid
              rc.hLay c hLive
            have htr_in : Loop.trimCallInput s0 =
                Trim.sourceInput base rc.S (75 * w.ell + 3) c.point := rfl
            have htr_out : Trim.output (Loop.trimCallInput s0) =
                (Trim.sourceStatic base, Trim.encodeReply c.point (some q)) := by
              rw [htr_in, Trim.source_output, hq]
            have htr_work : Trim.work (Loop.trimCallInput s0) ≤
                1125 * I.m * w.ell + 108 * I.m + 100 := by
              rw [htr_in]; exact Trim.work_source_le base hLay.members rc.S w.ell c.point
            have htr_M : Trim.work (Loop.trimCallInput s0) ≤ 2000 * M_core * w.smallSum + 1000 := by
              have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
              have h1 : I.m ≤ 3 * M_core := by omega
              have h2 : I.m * w.ell ≤ 3 * M_core * w.smallSum := Nat.mul_le_mul h1 hell_S
              have h3 : I.m ≤ 3 * M_core * w.smallSum := h1.trans (Nat.le_mul_of_pos_right _ hS1)
              have h4 : 1125 * I.m * w.ell = 1125 * (I.m * w.ell) := by ring
              -- Wait: `1125 * 3 = 3375 > 2000`! Let's bound `I.m ≤ M_core` directly!
              have hm_M : I.m ≤ M_core := by
                have h1' : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
                  Nat.mul_pos (Nat.pow_pos har1) (by have := Nat.pow_pos (n := 2) har1; omega)
                have hm_le : I.m ≤ I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
                  calc I.m = I.m * 1 := (Nat.mul_one _).symm
                    _ ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := Nat.mul_le_mul_left _ h1'
                    _ = I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by ring
                have hD_le : D_core ≤ D_core * L_rat := Nat.le_mul_of_pos_right _ hLrat_ge1
                omega
              have h5 : 1125 * I.m * w.ell ≤ 1125 * M_core * w.smallSum := by
                have h := Nat.mul_le_mul_left 1125 (Nat.mul_le_mul hm_M hell_S)
                rw [show 1125 * (I.m * w.ell) = 1125 * I.m * w.ell by ring,
                  show 1125 * (M_core * w.smallSum) = 1125 * M_core * w.smallSum by ring] at h
                exact h
              have h6 : I.m ≤ M_core * w.smallSum := hm_M.trans (Nat.le_mul_of_pos_right _ hS1)
              have hsum' : 1125 * M_core * w.smallSum + 108 * (M_core * w.smallSum) ≤
                  2000 * M_core * w.smallSum := by
                have : 1125 * M_core * w.smallSum + 108 * (M_core * w.smallSum) =
                    1233 * (M_core * w.smallSum) := by ring
                have : 2000 * M_core * w.smallSum = 2000 * (M_core * w.smallSum) := by ring
                omega
              omega
            -- Recover `f`, `SparseGuarantee`, and `Prepare.invoke` cuts match from `hGk`!
            have hrun_pure : ∀ {α : Type} (a : α) (pos : ℕ), BinaryReplay.run xs (pure a) pos = (a, pos) :=
              fun _ _ => rfl
            have hGk' : (BinaryReplay.run xs (meterLoop step none (k' + 1) c) i).1.value ≠ none := hGk
            rw [meterLoop, BinaryReplay.run_bind] at hGk'
            have hstep_run : BinaryReplay.run xs (step c) i =
                let res := BinaryReplay.run xs (idealRefine E setupBuild rc c q) i
                (FiniteMeter.prepend
                  ⟨2, 0, (blockTrimPlan c.point rc.base rc.S (75 * rc.w.ell + 3)).cost⟩
                  (FiniteMeter.map
                    (fun out => match out with | none => Sum.inr none | some p => Sum.inl (c.advance r p))
                    res.1),
                 res.2) := by
              unfold step blockStep
              rw [hl]
              dsimp only
              rw [hq]
              simp only [BinaryReplay.run_bind, hrun_pure]
              congr 3; funext out; cases out <;> rfl
            rw [hstep_run] at hGk'
            generalize href : BinaryReplay.run xs (idealRefine E setupBuild rc c q) i = res at hGk'
            rcases res with ⟨z, nextOff⟩
            cases hz : z.value with
            | none =>
              simp only [hz, FiniteMeter.prepend, FiniteMeter.map, hrun_pure] at hGk'
              exact (hGk' rfl).elim
            | some p =>
              obtain ⟨⟨f, hsg, hcuts_eq⟩, _, _, _⟩ := idealRefine_replay_good E setupBuild rc
                A_p hAp_le hPar3 hStoreEq_fn c q r hl hLive hTrim hcan bits i
                p (by rw [href, hz])
              -- Now apply `hCore` (via `hBundle`)!
              have hnodup : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
                have hInR : InRange I d.R (q.primal rc.S) :=
                  BlockFlow.Word.trimReady_inRange d rc.τ hτ hl hLive hTrim
                obtain ⟨f', j', _, hf'_inv, hf'_nd, _⟩ :=
                  invoke_flag_and_nodup d a (q.primal rc.S) hInR xs i
                have hB25_eq : ((w.B ^ 25 : ℕ) : ℝ) = dyadicScale d.R ^ 25 := by
                  push_cast; rw [hw.B_eq]; unfold dyadicScale
                  change ((2 ^ w.ell : ℕ) : ℝ) ^ 25 = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 25
                  rw [hw.ell_eq]; push_cast; rfl
                have hsplit_eq : splitNumerators' I.m rc.S cfg.B25
                    (Loop.sourceState base static params w.ell rc.S cfg ci.store
                      { c with point := q } xs i).1.2.1.1 =
                    List.ofFn (Native.Hierarchy.numerators d (q.primal rc.S)) := by
                  have hS_pos : 0 < rc.S := by
                    have hpos : (0 : ℝ) < dyadicScale rc.d.R ^ 260 := pow_pos (pow_pos two_pos _) 260
                    have h1 : (0 : ℝ) < (rc.S : ℝ) := lt_of_lt_of_le hpos rc.S_ge_B260
                    exact_mod_cast h1
                  change splitNumerators' I.m rc.S cfg.B25 (StageWords.encodePoint q).1 = _
                  rw [hcfg.B25]
                  exact splitNumerators_eq_ofFn d hS_pos hB25_eq q
                have hfeq : Impl.Hierarchy.DriverWords.familyWords f' =
                    Impl.Hierarchy.DriverWords.familyWords f := by
                  have h1 : (Prepare.invoke (cfg.hierControls, cfg.hierGraph,
                      splitNumerators' I.m rc.S cfg.B25
                        (Loop.sourceState base static params w.ell rc.S cfg ci.store
                          { c with point := q } xs i).1.2.1.1, xs, i)).1.2.1 =
                      Impl.Hierarchy.DriverWords.familyWords f' := by
                    rw [hsplit_eq, hcfg.hierControls, hcfg.hierGraph]
                    change Prepare.invoke
                      (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a + 1),
                          scaleBits (Rpub : ℝ), Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
                          2 ^ Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a + 1)),
                        Tape.Installed.installedHierarchyBudget d a),
                       NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
                       List.ofFn (Native.Hierarchy.numerators d (q.primal rc.S)), xs, i) =
                      ((1, Impl.Hierarchy.DriverWords.familyWords f', j'),
                       ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a + 1),
                          scaleBits (Rpub : ℝ), Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
                          2 ^ Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a + 1)),
                        Tape.Installed.installedHierarchyBudget d a),
                       NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
                       List.ofFn (Native.Hierarchy.numerators d (q.primal rc.S)), xs, i) at hf'_inv
                    have h2 : Prepare.invoke
                        (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a + 1), w.ell,
                            Native.Hierarchy.inputDenom w.ell,
                            2 ^ Native.Hierarchy.width w.ell (a + 1)),
                          Tape.Installed.installedHierarchyBudget d a),
                         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
                         List.ofFn (Native.Hierarchy.numerators d (q.primal rc.S)), xs, i) =
                        ((1, Impl.Hierarchy.DriverWords.familyWords f', j'),
                         ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a + 1), w.ell,
                            Native.Hierarchy.inputDenom w.ell,
                            2 ^ Native.Hierarchy.width w.ell (a + 1)),
                          Tape.Installed.installedHierarchyBudget d a),
                         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
                         List.ofFn (Native.Hierarchy.numerators d (q.primal rc.S)), xs, i) := by
                      simpa only [hw.ell_eq] using hf'_inv
                    rw [h2]
                  exact h1.symm.trans hcuts_eq
                intro k
                have hlen : f'.count = f.count := by
                  have h1 := congrArg (fun z : Setup.CutWords => z.1.length) hfeq
                  have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
                    intro b ls; induction ls generalizing b with
                    | nil => rfl | cons _ _ ih => simp [Segments.endsFrom, ih]
                  simp only [Impl.Hierarchy.DriverWords.familyWords, Segments.encode, hends,
                    List.length_ofFn] at h1
                  exact h1
                have hrow : (Buckets.row f.rows k).map Fin.val =
                    Segments.slice (Impl.Hierarchy.DriverWords.familyWords f') k.val := by
                  have h1 := congrArg (fun z : Setup.CutWords => Segments.slice z k.val) hfeq
                  have hs2 : Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) k.val =
                      (Buckets.row f.rows k).map Fin.val := by
                    unfold Impl.Hierarchy.DriverWords.familyWords
                    rw [Segments.slice_encode (by simp [k.isLt])]; simp
                  rw [hs2] at h1; exact h1.symm
                exact List.Nodup.of_map Fin.val (hrow ▸ hf'_nd ⟨k.val, hlen.symm ▸ k.isLt⟩)
              have hStB := hStageOfCan c hLive hcan
              obtain ⟨V, m, hMeets, hm_ctx, hm_n, hm_slot, hhead_eq, hmValid, hreads, hresFine,
                _, _, _, _, _, _, hsetup_cost, halpha_p, hh_p, hV1, hV_le, hn_le,
                hsc1, hsc2, hsc3, hsc4, hr1, hr2, hr3, hr4, hr5, hr6, hf1, hf2,
                hP_le, htab_le, hfuelP_le, hcw_le, hcbits, hlh, hlH, hcut, hprB, hU, hQM, hrate, hov⟩ :=
                hBundle ci hm Rpub hR2 hRdims hRcurv hE a w hw base static params cfg rc.C_price
                  c q r xs i f hcfg hCpr_le hStB hl hLive hTrim hsg hnodup
              have hhIn_eq : hierInputOf (Loop.sourceState base static params w.ell rc.S cfg
                  ci.store { c with point := q } xs i) =
                  (cfg.hierControls, cfg.hierGraph,
                    splitNumerators' I.m rc.S cfg.B25
                      (Loop.sourceState base static params w.ell rc.S cfg ci.store
                        { c with point := q } xs i).1.2.1.1, xs, i) := by
                unfold hierInputOf
                have hm_st : cfg.setupStatic.1.2.1 = I.m := by rw [hcfg.static_dims]
                change (cfg.hierControls, cfg.hierGraph,
                  splitNumerators' cfg.setupStatic.1.2.1 rc.S cfg.B25 _, xs, i) = _
                rw [hm_st]
              have href_cost := hCore ci hm Rpub hR2 hRdims hRcurv hE a C_w w hw base static params
                cfg rc.C_price c q r xs i f hcfg hCpr_le hl hLive hTrim hsg (hhIn_eq ▸ hcuts_eq)
                (liveCall d a hτ rc.C_price rc.S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg)
                (wData A_setup A_p (cutDegree a) w.ell ci.W₀) V m
                hMeets hm_ctx hm_n hm_slot hhead_eq hmValid hreads hresFine hsetup_cost
                ⟨halpha_p.1, hh_p.1⟩ hV1 hV_le hn_le hsc1 hsc2 hsc3 hsc4 hr1 hr2 hr3 hr4 hr5 hr6
                hf1 hf2 hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut hprB hU hQM hrate hov
                T_q hTq_4
              have href_M : R_ref.plan.cost (Loop.sourceState base static params w.ell rc.S cfg
                  ci.store { c with point := q } xs i) ≤
                  C_ref * (w.reps + 1) * M_core * w.smallSum ^ e_ref := by
                have hassoc : D_core * ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                    (Nat.sqrt (ci.net.U / ci.net.eps) + 1) = D_core * L_rat := by
                  dsimp only [L_rat]; ring
                change R_ref.plan.cost _ ≤ C_ref * (w.reps + 1) *
                  (copyStore.plan.cost ci.store +
                    D_core * ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                      (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) * w.smallSum ^ e_ref at href_cost
                rw [hassoc] at href_cost
                exact href_cost.trans (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (by dsimp only [M_core]; omega)))
              have hst_eq : Loop.withPoint (Loop.withTrimStatic s0 (Trim.sourceStatic base))
                  (StageWords.encodePoint q) =
                  Loop.sourceState base static params w.ell rc.S cfg ci.store
                    { c with point := q } xs i := rfl
              rw [htr_out]
              dsimp only [Trim.encodeReply]
              rw [if_pos rfl, hst_eq]
              omega
        -- Combine all 5 terms of `Loop.stepBodyBound` into `B = B_core + 8 * xs.length`!
        unfold Loop.stepBodyBound
        change Loop.actionBound E X_exit (compiledRefine' E setupBuild) R_ref C_step s0 +
          (copyExtraRegion copyStore).plan.cost (cfg, ci.store) +
          ClonePlan.work (loopConcrete ((0, emptyReply, s0) : LoopReply SolverCfg Store)) +
          (measureExtraRegion measureStore).plan.cost y.2.2.2.2.2.2 +
          RawMetricPlan.work (loopConcrete y) + C_step ≤ B_core + 8 * xs.length
        have hpow_ref : w.smallSum ^ e_ref ≤ w.smallSum ^ (e_ref + 1) :=
          Nat.pow_le_pow_right hS1 (Nat.le_succ _)
        have hpow_1 : w.smallSum ≤ w.smallSum ^ (e_ref + 1) := by
          calc w.smallSum = w.smallSum ^ 1 := (pow_one _).symm
            _ ≤ w.smallSum ^ (e_ref + 1) := Nat.pow_le_pow_right hS1 (by omega)
        have hpow_0 : 1 ≤ w.smallSum ^ (e_ref + 1) := Nat.one_le_pow _ _ hS1
        have hM1 : 1 ≤ M_core := by omega
        have hM_le_prod : M_core ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1) := by
          calc M_core = 1 * M_core * 1 := by ring
            _ ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_pos _)) hpow_0
        have hMS_le_prod : M_core * w.smallSum ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1) := by
          calc M_core * w.smallSum = 1 * M_core * w.smallSum := by ring
            _ ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.succ_pos _)) hpow_1
        have h1_le_prod : 1 ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1) := hM1.trans hM_le_prod
        have hterm_ref : C_ref * (w.reps + 1) * M_core * w.smallSum ^ e_ref ≤
            C_ref * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) := by
          calc C_ref * (w.reps + 1) * M_core * w.smallSum ^ e_ref
              = C_ref * ((w.reps + 1) * M_core * w.smallSum ^ e_ref) := by ring
            _ ≤ C_ref * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_ref)
        have hterm_ex : (A_exit + 1) * 5000 * M_core * w.smallSum ≤
            ((A_exit + 1) * 5000) * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) := by
          calc (A_exit + 1) * 5000 * M_core * w.smallSum
              = ((A_exit + 1) * 5000) * (M_core * w.smallSum) := by ring
            _ ≤ ((A_exit + 1) * 5000) * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
                Nat.mul_le_mul_left _ hMS_le_prod
        have hterm_cs : 2 * C_step ≤ 2 * C_step * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
          Nat.le_mul_of_pos_right _ h1_le_prod
        have hterm_rest :
            2000 * M_core * w.smallSum + 800 * cfgLen cfg +
              copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
              90 * (I.n + I.m + I.J + 1) + I.m + I.n +
              ClonePlan.work (static, params) + RawMetricPlan.work (static, params) + 1510 ≤
            40000 * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) := by
          have hClSt' : ClonePlan.work (static, params) ≤ 70 * (I.n + I.m + I.J + I.K + 1) + 100 := hClSt
          have hRmSt' : RawMetricPlan.work (static, params) ≤ 10 * (I.n + I.m + I.J + I.K + 1) + 100 := hRmSt
          have hcm : copyStore.plan.cost ci.store + measureStore.plan.cost ci.store ≤ M_core := by omega
          have h2000 : 2000 * M_core * w.smallSum ≤
              2000 * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) := by
            calc 2000 * M_core * w.smallSum = 2000 * (M_core * w.smallSum) := by ring
              _ ≤ 2000 * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
                  Nat.mul_le_mul_left _ hMS_le_prod
          have h38000 : 38000 * M_core ≤
              38000 * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
            Nat.mul_le_mul_left _ hM_le_prod
          omega
        have hBcore_eq : B_core =
            C_ref * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) +
            ((A_exit + 1) * 5000) * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) +
            2 * C_step * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) +
            40000 * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) := by
          unfold B_core C_body; ring
        have hcl_r' : ClonePlan.work (loopConcrete ((0, emptyReply, s0) : LoopReply SolverCfg Store)) ≤
            7 * xs.length + 70 * (I.n + I.m + I.J + 1) + ClonePlan.work (static, params) + 200 := hcl_r
        have hcopy' : (copyExtraRegion copyStore).plan.cost (cfg, ci.store) ≤
            300 * cfgLen cfg + copyStore.plan.cost ci.store + 2 := hcopy
        omega
    have hCost_raw := hLoopCost Inv B inp hInv0 hInvStep hStepBnd
    have hCost_final : R_loop.plan.cost inp ≤ T_bound T_q + C_loop * w.fuel * (xs.length + 1) := by
      have hfuel_eq : inp.1.1 = w.fuel := by rw [hinp_eq]
      rw [hfuel_eq] at hCost_raw
      have hfuel_le : w.fuel ≤ 4096 * w.smallSum ^ 2 := by
        rw [hw.fuel_eq]
        have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
        have h1 : 8 * w.ell + 12 * w.ell + 1 ≤ 21 * w.smallSum := by omega
        have h2 : 169 * w.ell + 1 ≤ 170 * w.smallSum := by omega
        have h3 : (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1) ≤ 3570 * w.smallSum ^ 2 := by
          calc (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1)
              ≤ (21 * w.smallSum) * (170 * w.smallSum) := Nat.mul_le_mul h1 h2
            _ = 3570 * w.smallSum ^ 2 := by rw [sq]; ring
        have h4 : w.smallSum ≤ w.smallSum ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hS1
        have h5 : 1 ≤ w.smallSum ^ 2 := Nat.one_le_pow 2 _ hS1
        omega
      have h1 : w.fuel * B_core + C_step ≤ T_bound T_q := by
        have hM1 : 1 ≤ M_core := by omega
        have hpw : w.smallSum ^ (e_ref + 3) ≤ w.smallSum ^ e_loop :=
          Nat.pow_le_pow_right hS1 (le_max_right _ _)
        have hC1 : 4096 * C_body + 2 * C_step ≤ C_loop :=
          (Nat.le_add_right _ 200).trans ((le_max_left _ _).trans (le_max_right _ _))
        have hfb : w.fuel * B_core ≤
            (4096 * C_body) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by
          calc w.fuel * B_core
              ≤ (4096 * w.smallSum ^ 2) *
                  (C_body * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 1)) :=
                Nat.mul_le_mul_right _ hfuel_le
            _ = (4096 * C_body) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by
                rw [show e_ref + 3 = (e_ref + 1) + 2 by omega, pow_add]; ring
        have hcs : C_step ≤ (2 * C_step) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by
          have h1' : 1 ≤ (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hM1) (Nat.pow_pos hS1)
          calc C_step ≤ 2 * C_step := by omega
            _ = (2 * C_step) * 1 := (Nat.mul_one _).symm
            _ ≤ (2 * C_step) * ((w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3)) :=
                Nat.mul_le_mul_left _ h1'
            _ = (2 * C_step) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by ring
        calc w.fuel * B_core + C_step
            ≤ (4096 * C_body + 2 * C_step) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by
              have hsum : (4096 * C_body + 2 * C_step) * (w.reps + 1) * M_core *
                  w.smallSum ^ (e_ref + 3) =
                  (4096 * C_body) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) +
                  (2 * C_step) * (w.reps + 1) * M_core * w.smallSum ^ (e_ref + 3) := by ring
              omega
          _ ≤ C_loop * (w.reps + 1) * M_core * w.smallSum ^ e_loop :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_right M_core (Nat.mul_le_mul_right (w.reps + 1) hC1))
                hpw
          _ = T_bound T_q := by
              dsimp only [T_bound, M_core, D_core, L_rat, WideSeeds.smallSum]; ring
      have h2 : w.fuel * (8 * xs.length + 2) ≤ C_loop * w.fuel * (xs.length + 1) := by
        have hC8 : 8 ≤ C_loop := (by norm_num : 8 ≤ 200).trans h200_Cloop
        calc w.fuel * (8 * xs.length + 2) ≤ w.fuel * (8 * (xs.length + 1)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 8 * w.fuel * (xs.length + 1) := by ring
          _ ≤ C_loop * w.fuel * (xs.length + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC8)
      have hdist : w.fuel * (B + 2) + C_step =
          (w.fuel * B_core + C_step) + w.fuel * (8 * xs.length + 2) := by
        dsimp only [B]; ring
      omega
    -- Assemble the 4 conjuncts of Goal 3!
    refine ⟨?_, ?_, ?_, hCost_final⟩
    · rw [hdec_val]
    · rw [hdec_val]; exact hflag1
    · refine ⟨Exit.mkCall static params rc.S c_end.point c_end.stage, ?_, hMatch, hPar2, ?_⟩
      · rw [hdec_val]; exact hrend
      · change Exit.collapse (Exit.baseCall static params) = List.range static.1.1
        rw [hColId, hSn]

end BlockFlow.Word.Program.RefineRegion.Replay
