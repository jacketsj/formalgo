import BlockFlow.Word.Program.Types
import BlockFlow.Word.Program.Startup.EmptyEdge
import BlockFlow.Word.Program.Startup.CostBlocks
import BlockFlow.Word.Program.Startup.CollapseRegion
import BlockFlow.Word.Program.Startup.CollapseSpec
import BlockFlow.Word.Program.Startup.ExitBuild
import BlockFlow.Word.Program.Startup.CheckPrep
import BlockFlow.Word.Program.Startup.WideStartupRegion
import BlockFlow.Word.Program.Startup.WideStartupSpec

/-!
# WP6: startup, component joining, exact grid lifting, and `m = 0` handler

Constructs all static solver tables and initial cursor words from `(ParsedCore, WideSeeds)`
using only polynomial operations on the pre-seeded wide scale words (`w.B = 2 ^ ell`,
`w.Z = 2 ^ U_unit`, `w.kappaPow = 2 ^ a_κ`, etc.), never computing `2 ^ b` from a small
parameter inside a `VerifiedRegion` (Protocol Rule 6):

1. **Direct `m = 0` handler** (`emptyEdgeOutput`, `emptyEdge_region`, `emptyEdge_accepts`):
   emits `(1, 1, [], List.replicate n (0, 0))` in `O(n + 1)` work without invoking the IPM.
2. **Computable connected-component collapse** (`collapseGraph`, `collapse_region`,
   `collapseHubEquiv`): maps component minimum roots to hub `0` and non-roots bijectively to
   `1, ..., k - 1`, giving an explicit `G.Hub ≃ Fin k` via `Digraph.hubEquivOf` (D78).
3. **Joined `Problem` and certified `StartTau`** (`joinedProblem`, `startTau_of_core`):
   builds `Problem (ci.inst.joinWith ci.net.startFlow num)` directly at scale `R = (Rpub : ℝ)`
   with `τ₀ = certTau L U = 1 / (10 * L * (1 + U))`.
4. **Exact grid start & static tables** (`wideStartup`, `wideStartup_region`,
   `wideCheckPrep`, `wideCheckPrep_region`):
   - `S = U^2 * B^260` (divisible by `U^2`, `B^260 ≤ S`, `sharpGrid d.R ≤ S`),
   - lifted start point `(flow, slack, load)` exact on grid `S`, zero prices, exact
     initial `BlockStage` penalties,
   - `TrimStatic`, `Exit.Static` (for Stage 1 joined prices and Stage 2 restored prices),
     `Exit.Params` meeting `Exit.Fixed` and `Exit.ScalesOK`,
   - `Setup.StaticWords` and `SolverCfg` meeting `Params.Reads`, `Setup.Represents`,
     `Setup.Fine` (including D79's strengthened `2 * 2 ^ (A * (j + 1) * ell) ≤ n` and
     `4 * decode x.fine.2.1 ≤ 1 / n`), `BlockStep.WordsFine`, and `Residual.Fine`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Start BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion

/-! ## 1. Direct `m = 0` handler -/

/-- Output on zero-edge instances: flag `1`, denominator `1`, empty flows, zero prices. -/
def emptyEdgeOutput (n : ℕ) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  (1, 1, [], List.replicate n (0, 0))

/-- Compiled `VerifiedRegion` for `m = 0`, costing `O(n + 1)`. -/
theorem emptyEdge_region :
    ∃ (R : VerifiedRegion emptyEdgeOutput) (C : ℕ),
      ∀ n : ℕ, R.plan.cost n ≤ C * (n + 1) :=
  ⟨StartupImpl.EmptyEdge.region, 10, StartupImpl.EmptyEdge.region_cost⟩

/-- On `m = 0`, `emptyEdgeOutput` certifies `AcceptsDual` directly via `empty_certified`. -/
theorem emptyEdge_accepts {Store : Type} (ci : CoreInstance Store) (hm : ci.net.m = 0) :
    AcceptsDual ci.inst ci.net.ε ci.net.δ (emptyEdgeOutput ci.net.n) := by
  have hm' : ci.inst.m = 0 := hm
  haveI : IsEmpty (Fin ci.net.m) := ⟨fun e => by have := e.isLt; omega⟩
  haveI : IsEmpty (Fin ci.inst.m) := ⟨fun e => by have := e.isLt; omega⟩
  have hε : 0 < ci.net.ε := div_pos (by exact_mod_cast ci.valid.eps_pos) ci.valid.U_pos
  have hδ : 0 < ci.net.δ := div_pos (by exact_mod_cast ci.valid.delta_pos) ci.valid.U_pos
  have hf0 : ci.inst.StrictlyFeasible ci.net.startFlow :=
    ⟨fun e => IsEmpty.elim ‹IsEmpty (Fin ci.inst.m)› e, fun v => by
      change ci.net.graph.inflow (fun e => ci.net.val (ci.net.start e)) v =
        ci.net.val (ci.net.demand v)
      have hb := ci.valid.balance v
      have hz : ci.net.graph.inflow ci.net.start v = 0 := by
        simp [Digraph.inflow]
      have hd : ci.net.demand v = 0 := hb.symm.trans hz
      simp [Digraph.inflow, NetData.val, hd]⟩
  have hcert := BlockInstance.empty_certified hf0 (by omega : ¬ 1 ≤ ci.inst.m) hε hδ
  obtain ⟨hfeas, hdual, _⟩ := hcert.sound ci.smooth hε.le
  refine ⟨Nat.one_pos, by simp [emptyEdgeOutput, CoreInstance.inst, NetData.problem, hm],
    by simp [emptyEdgeOutput, CoreInstance.inst, NetData.problem], ?_, ?_⟩
  · have hfeq : (emptyEdgeOutput ci.net.n).flow (m := ci.inst.m) = ci.net.startFlow :=
      funext fun e => IsEmpty.elim ‹IsEmpty (Fin ci.inst.m)› e
    rw [hfeq]
    exact hfeas
  · have hfeq : (emptyEdgeOutput ci.net.n).flow (m := ci.inst.m) = ci.net.startFlow :=
      funext fun e => IsEmpty.elim ‹IsEmpty (Fin ci.inst.m)› e
    have hpeq : (emptyEdgeOutput ci.net.n).price (n := ci.inst.n) = 0 := by
      funext v
      simp [Output.price, emptyEdgeOutput, readNumber]
    rw [hfeq, hpeq]
    exact hdual

/-! ## 2. Computable connected-component collapse (`Digraph.hubEquivOf`, D78) -/

/-- Specification of the computable collapse pass: given `(n, m, [(tail, head)])`,
returns `(k, collapse)` where `k` is the joined vertex count (`1 ≤ k ≤ n` when `m ≥ 1`),
`collapse.length = n`, component minimum roots map to `0`, and non-roots map bijectively
to `1, ..., k - 1` in ascending order. -/
noncomputable def collapseGraph (g : ArcRowsWords.Input) : ℕ × List ℕ := by
  classical
  exact
    if h : 1 ≤ g.1 ∧ 1 ≤ g.2.1 then
      let n := g.1
      let m := g.2.1
      let G : Digraph n m :=
        ⟨fun e => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩,
         fun e => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩⟩
      let nonRoots := (List.finRange n).filter (fun u => decide (G.root u ≠ u))
      (nonRoots.length + 1,
        List.ofFn fun u : Fin n =>
          if G.root u = u then 0 else nonRoots.idxOf u + 1)
    else
      (g.1, List.range g.1)

/-- Compiled `O(n + m + 1)` region computing `collapseGraph` via BFS/DFS from vertices
`0, 1, ..., n - 1` in ascending order. -/
theorem collapse_region :
    ∃ (R : VerifiedRegion collapseGraph) (C : ℕ),
      ∀ g : ArcRowsWords.Input, R.plan.cost g ≤ C * (g.1 + g.2.1 + g.2.2.length + 1) :=
  ⟨StartupImpl.Collapse.collapseRegion.congr StartupImpl.Collapse.collapseRun_eq, 40,
    StartupImpl.Collapse.collapseRegion_cost⟩

/-- On any `Digraph n m` with `m ≥ 1`, `collapseGraph` induces a concrete `G.Hub ≃ Fin k`
whose `G.collapseWith` matches the returned collapse list entrywise. -/
theorem collapse_spec {n m : ℕ} (G : Digraph n m) (hm : 1 ≤ m) :
    let g : ArcRowsWords.Input :=
      (n, m, List.ofFn fun e : Fin m => ((G.tail e).val, (G.head e).val))
    let res := collapseGraph g
    ∃ (hk : 1 ≤ res.1) (hkn : res.1 ≤ n) (num : G.Hub ≃ Fin res.1),
      res.2.length = n ∧
      (∀ u : Fin n, res.2.getD u.val 0 = (G.collapseWith num u).val) ∧
      num none = ⟨0, hk⟩ :=
  StartupImpl.Collapse.collapse_spec_aux G hm

/-! ## 3. Joined `Problem` and certified `StartTau` -/

/-- Build `Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num)` directly at the
public scale `R = (Rpub : ℝ)`. Every `DataBounds` inequality holds from `R_two`,
`R_dims`, `R_curv`, and `ci.valid`. -/
noncomputable def joinedProblem {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub) :
    Nonlinear.Problem (ci.inst.joinWith ci.net.startFlow num) where
  f0 := ci.net.startFlow
  L := ci.L
  ε := ci.net.ε
  δ := ci.net.δ
  R := (Rpub : ℝ)
  feasible := ⟨fun e => ⟨div_lt_div_of_pos_right (by exact_mod_cast (ci.valid.interior e).1)
      ci.valid.U_pos,
    div_lt_div_of_pos_right (by exact_mod_cast (ci.valid.interior e).2) ci.valid.U_pos⟩,
    fun _ => rfl⟩
  curvature := ci.smooth.total
  connected := ci.inst.G.joinedWith_connected num hm
  edges := by change 1 ≤ (ci.net.m : ℝ); exact_mod_cast hm
  eps_pos := div_pos (by exact_mod_cast ci.valid.eps_pos) ci.valid.U_pos
  eps_le := (div_le_one ci.valid.U_pos).mpr (by exact_mod_cast ci.valid.eps_le)
  delta_pos := div_pos (by exact_mod_cast ci.valid.delta_pos) ci.valid.U_pos
  size := by
    have hk : k ≤ ci.net.n := ci.inst.G.joinedWith_size num hm
    change (k + ci.net.m : ℝ) ≤ Rpub
    exact_mod_cast (show k + ci.net.m ≤ Rpub by omega)
  data := by
    have hUpos : (0 : ℝ) < ci.net.U := ci.valid.U_pos
    have hUle : (ci.net.U : ℝ) ≤ Rpub := by exact_mod_cast (show ci.net.U ≤ Rpub by omega)
    have h2Ule : 2 * (ci.net.U : ℝ) ≤ Rpub := by
      exact_mod_cast (show 2 * ci.net.U ≤ Rpub by omega)
    have hepsInv : ci.net.ε⁻¹ ≤ Rpub := by
      unfold NetData.ε
      rw [inv_div]
      refine le_trans (div_le_self hUpos.le (by exact_mod_cast ci.valid.eps_pos)) hUle
    have hdeltaInv : ci.net.δ⁻¹ ≤ Rpub := by
      unfold NetData.δ
      rw [inv_div]
      refine le_trans (div_le_self hUpos.le (by exact_mod_cast ci.valid.delta_pos)) hUle
    refine
      { two_le := by exact_mod_cast hR2
        edges_le := by change (ci.net.m : ℝ) ≤ Rpub; exact_mod_cast (show ci.net.m ≤ Rpub by omega)
        curvature_le := hRcurv
        inv_eps_le := hepsInv
        inv_delta_le := hdeltaInv
        cost_le := ci.start_cost.trans hUle
        cap_le := fun e => ?_
        coeff_le := fun e => ?_
        inv_coeff_le := fun e => ?_
        inv_flow_le := fun e => ?_
        inv_slack_le := fun e => ?_ }
    · change (ci.net.upper e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U ≤ Rpub
      rw [← sub_div, div_le_iff₀ hUpos]
      have hu : (ci.net.upper e : ℝ) ≤ (ci.net.U : ℝ) ^ 2 := by
        have := ci.valid.upper_small e
        have h1 : ci.net.upper e ≤ (ci.net.U ^ 2 : ℕ) :=
          (Int.le_natAbs).trans (by exact_mod_cast this)
        exact_mod_cast h1
      have hl : -((ci.net.U : ℝ) ^ 2) ≤ (ci.net.lower e : ℝ) := by
        have hsm : (ci.net.lower e).natAbs ≤ ci.net.U ^ 2 := ci.valid.lower_small e
        have h1 : -((ci.net.U ^ 2 : ℕ) : ℤ) ≤ ci.net.lower e := by omega
        exact_mod_cast h1
      nlinarith
    · change (ci.coeff e : ℝ) / ci.net.U ≤ Rpub
      rw [div_le_iff₀ hUpos]
      have hc : (ci.coeff e : ℝ) ≤ (ci.net.U : ℝ) ^ 2 := by exact_mod_cast ci.coeff_le e
      nlinarith
    · change ((ci.coeff e : ℝ) / ci.net.U)⁻¹ ≤ Rpub
      rw [inv_div]
      exact (div_le_self hUpos.le (by exact_mod_cast ci.coeff_pos e)).trans hUle
    · change ((ci.net.start e : ℝ) / ci.net.U - (ci.net.lower e : ℝ) / ci.net.U)⁻¹ ≤ Rpub
      rw [← sub_div, inv_div]
      have h1 : (1 : ℝ) ≤ (ci.net.start e : ℝ) - ci.net.lower e := by
        have := (ci.valid.interior e).1
        exact_mod_cast (show (1 : ℤ) ≤ ci.net.start e - ci.net.lower e by omega)
      exact (div_le_self hUpos.le h1).trans hUle
    · change ((ci.net.upper e : ℝ) / ci.net.U - (ci.net.start e : ℝ) / ci.net.U)⁻¹ ≤ Rpub
      rw [← sub_div, inv_div]
      have h1 : (1 : ℝ) ≤ (ci.net.upper e : ℝ) - ci.net.start e := by
        have := (ci.valid.interior e).2
        exact_mod_cast (show (1 : ℤ) ≤ ci.net.upper e - ci.net.start e by omega)
      exact (div_le_self hUpos.le h1).trans hUle

/-- Certified starting scale `τ₀ = certTau L U = 1 / (10 * L * (1 + U))` satisfies `StartTau`. -/
theorem startTau_of_core {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub) :
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    StartTau (ci.inst.joinWith ci.net.startFlow num) d.f0 d.L d.R (certTau d.L ci.net.U) :=
  startTau_certified (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).feasible
    (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).curvature
    (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).data
    ci.start_cost
    (by change (ci.net.U : ℝ) ≤ (Rpub : ℝ); exact_mod_cast (show ci.net.U ≤ Rpub by omega))

/-- `Exit.BlockView` carries over identically from `ci.inst` to `ci.inst.joinWith f0 num`
since joining components only changes vertices and graph endpoints, not groups, blocks, or costs. -/
def joinedBlockView {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) :
    Exit.BlockView (ci.inst.joinWith ci.net.startFlow num) ci.family where
  count := ci.view.count
  member := ci.view.member
  injective := ci.view.injective
  covers := ci.view.covers
  cost := ci.view.cost

/-- `Setup.CostBlocks` holds for any `Call` on the joined instance because `ci.view_asc`
matches ascending group order (`WordSpec.member` = `Setup.ascOrder`). -/
theorem joined_costBlocks {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    {q : ℝ} {overlap : ℕ}
    (c : Call (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) q overlap) :
    Setup.CostBlocks c ci.family :=
  StartupImpl.CostBlocks.joined_costBlocks_aux ci num c

/-! ## 4. Exact grid startup & static table construction (all polynomial in `WideSeeds`, Rule 6) -/

/-- Exact grid denominator `S = U^2 * B^260`: divisible by `U^2`, with `B^260 ≤ S`
and `sharpGrid d.R ≤ S`. -/
def pointGrid (x : ParsedCore) (w : WideSeeds) : ℕ :=
  x.U * x.U * w.B ^ 260

/-- Exit grid denominator `μ = U * B^120`: divisible by `U`, with `B^120 ≤ μ`. -/
def exitGrid (x : ParsedCore) (w : WideSeeds) : ℕ :=
  x.U * w.B ^ 120

/-- Fixed polynomial `Exit.Params` shared verbatim by Stage 1 (`wideStartup`) and
Stage 2 (`wideCheckPrep`) (D81, Rule 6). -/
def mkExitParams (x : ParsedCore) (w : WideSeeds) : Exit.Params :=
  let μ := exitGrid x w
  (μ, x.U, w.kappaBits + 161 * w.ell + 1, 2 * w.kappaPow * w.B ^ 161,
   w.widthBase + 125 * w.ell + 4, 4 * μ * w.B ^ 100, 2 * w.B ^ 272,
   w.B ^ 100, x.U, x.eps, x.delta, x.U * w.B ^ 101, 2 * μ * w.B ^ 20)

/-- Fixed polynomial `StepScaleWords` for `SolverCfg` (D81, Rule 6). -/
def mkStepScales (w : WideSeeds) : StepScaleWords :=
  ((w.unit, w.Z, 4 * w.unit),
   (w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388),
   (w.Z, w.Z),
   64 * w.Z ^ 2)

/-- Fixed polynomial `ResScaleWords` for `SolverCfg` (D81b, Rule 6):
`b_res = 4 * w.unit`, `S_res = w.Z ^ 4`, `M_res = w.Z ^ 7` so `Residual.Fine.accuracy`,
`valueCap`, and `gradCap` all hold simultaneously. -/
def mkResScales (w : WideSeeds) : ResScaleWords :=
  ((w.Z, w.Z), (w.Z ^ 7, w.Z, w.Z), (4 * w.unit, w.Z ^ 4, 4 * w.unit))

/-- Fixed polynomial `FineScaleWords` for `SolverCfg` (D81, Rule 6). -/
def mkFineScales (w : WideSeeds) : FineScaleWords :=
  ((w.unit, w.Z, 4 * w.unit), w.Z ^ 2)

/-- Every fraction numerator and denominator of a `BlockStage` is bounded by `M`. -/
def StageWordsBounded {m J : ℕ} (s : BlockFlow.Word.BlockStage m J) (M : ℕ) : Prop :=
  s.tau.num ≤ M ∧ s.tau.den ≤ M ∧
  (∀ e : Fin m, s.flow[e.val].num ≤ M ∧ s.flow[e.val].den ≤ M) ∧
  (∀ e : Fin m, s.slack[e.val].num ≤ M ∧ s.slack[e.val].den ≤ M) ∧
  (∀ j : Fin J, s.load[j.val].num ≤ M ∧ s.load[j.val].den ≤ M)

/-- Assemble the complete `StageRegion.LoopInput SolverCfg Store` for Stage 1 from
`(ParsedCore, WideSeeds, Store, tape)`.

All large scales (`S`, `μ`, `B^25`, `B^10`, `Exit.Params`, `StepScaleWords`, `ResScaleWords`,
`FineScaleWords`) are fixed-degree polynomials in `(w.B, w.Z, w.kappaPow)` (Protocol Rule 6).
Stage 1 sets `Exit.Static.collapse = List.range k` (identity on joined vertices) so that
its accepted `Exit.Reply` directly carries joined-vertex prices `priceW` for Stage 2. -/
noncomputable def wideStartup {Store : Type} (inp : Stage1Input Store) :
    LoopInput SolverCfg Store :=
  StartupImpl.WideStartup.wideStartupImpl inp

/-- Compiled `VerifiedRegion` for `wideStartup`, costing `O((n + m + K + 1) * polylog)`. -/
theorem wideStartup_region {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store] :
    ∃ (R : VerifiedRegion (wideStartup (Store := Store))) (C e : ℕ),
      ∀ inp : Stage1Input Store,
        let x := inp.1
        let w := inp.2.1
        R.plan.cost inp ≤
          C * (x.n + x.m + x.J + x.K + x.edges.length + x.demands.length + x.blocks.length + 1) *
            (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e :=
  ⟨StartupImpl.WideStartup.wideStartupRegion, 420, 1,
    StartupImpl.WideStartup.wideStartupRegion_cost⟩

/-- Assemble the Stage 2 `Store × Exit.Call` from `(ParsedCore, WideSeeds, Store, flowOut, priceW)`
using the **real** component `collapse` map from `collapseGraph`.

Recovers `f = (integer flowOut - integer lowerNum).toNat`, `s = capNum - f`, clamps lengths to
`(m, m, k)` so `Exit.Shaped` holds unconditionally on EVERY candidate, and sets
`Stage = (μ, 1, 1, 0)` so `Exit.exitRun` is idempotent on Stage 1's accepting output. -/
noncomputable def wideCheckPrep {Store : Type} (inp : Stage2Input Store) :
    Store × Exit.Call :=
  StartupImpl.CheckPrep.wideCheckPrepImpl inp

/-- Compiled `VerifiedRegion` for `wideCheckPrep`, costing `O((n + m + K + 1) * polylog)`. -/
theorem wideCheckPrep_region {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store] :
    ∃ (R : VerifiedRegion (wideCheckPrep (Store := Store))) (C e : ℕ),
      ∀ inp : Stage2Input Store,
        let x := inp.1
        let w := inp.2.1
        R.plan.cost inp ≤
          C * (x.n + x.m + x.J + x.K + x.edges.length + x.demands.length + x.blocks.length +
              inp.2.2.2.1.length + inp.2.2.2.2.length + 1) *
            (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e :=
  ⟨StartupImpl.CheckPrep.wideCheckPrepRegion, 202, 1,
    StartupImpl.CheckPrep.wideCheckPrepRegion_cost⟩

/-! ## 5. Startup correctness predicates & theorems -/

/-- Seed adequacy: the binary-seeded words `w : WideSeeds` match the public scale `Rpub`,
risk exponent `a_hier`, precision constant `κ`, base width `W₀`, and fixed region constants
`A_setup, C_w` (D81). -/
structure SeedsValid (a_hier A_setup C_w : ℕ) (Rpub : ℕ) (κ : ℝ) (W₀ : ℕ)
    (w : WideSeeds) : Prop where
  ell_eq : w.ell = BlockFlow.Gen.scaleBits (Rpub : ℝ)
  B_eq : w.B = 2 ^ w.ell
  kappa_le : κ ≤ (2 : ℝ) ^ w.kappaBits
  kappaPow_eq : w.kappaPow = 2 ^ w.kappaBits
  widthBase_eq : w.widthBase = W₀
  unit_ge : (cutDegree a_hier + 1) *
    (C_w * (cutDegree a_hier + 1) * (w.ell + w.kappaBits + W₀ + 1) +
      w.ell + w.kappaBits + W₀ + 1) ≤ w.unit
  Z_eq : w.Z = 2 ^ w.unit
  hierBudget_eq : w.hierBudget =
    BlockFlow.Impl.Hierarchy.hierarchyPolynomial (cutSize (Rpub : ℝ)) (a_hier + 1)
  hierWidthPow_eq : w.hierWidthPow =
    2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1)
  hierGameExp_eq : w.hierGameExp = BlockFlow.Approx.Level.gameExponent (a_hier + 1)
  floorScale_eq : w.floorScale = 2 ^ (A_setup * (cutDegree a_hier + 1) * w.ell)
  quality_eq : (w.quality : ℝ) = cutQuality (Rpub : ℝ) a_hier
  overlap_eq : w.overlap = cutOverlap (Rpub : ℝ)
  reps_ge : a_hier * w.ell + 15 * w.ell + 2 ≤ w.reps
  fuel_eq : w.fuel = (8 * w.ell + 12 * w.ell + 1) * (169 * w.ell + 1) + 169 * w.ell + 1

/-- Contract tying `SolverCfg` and `base : IpmIn` produced by `wideStartup` to the joined
instance `I` and seeds `w`, giving `WP6-Refine` everything needed for `Params.Reads`,
`Setup.Represents`, `Setup.Fine`, `BlockStep.WordsFine`, `Residual.Fine`, and `Loop.Fits`
(D81). -/
structure CfgValid {Store : Type} (ci : CoreInstance Store)
    {k : ℕ} (num : ci.inst.G.Hub ≃ Fin k) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier : ℕ) (w : WideSeeds)
    (base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K)
    (cfg : SolverCfg) : Prop where
  B25 : cfg.B25 = w.B ^ 25
  B10 : cfg.B10 = w.B ^ 10
  reps : cfg.reps = w.reps
  hierControls : cfg.hierControls =
    ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), w.ell,
      BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom w.ell,
      2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1)),
     Tape.Installed.installedHierarchyBudget
       (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier)
  hierGraph : cfg.hierGraph =
    NaturalIncidence.Endpoint.finiteInput
      (ci.inst.joinWith ci.net.startFlow num).G.tail
      (ci.inst.joinWith ci.net.startFlow num).G.head
  paramsStatic : cfg.paramsStatic =
    ((w.B, ci.net.m, ci.J, ci.K), (w.quality, w.overlap, ci.arity),
     (ci.Lnum, ci.Lden), (ci.net.eps, ci.net.U), w.floorScale)
  readoutStatic : cfg.readoutStatic = StageRegion.Readout.sourceStatic base
  base_tail : base.tail = (ci.inst.joinWith ci.net.startFlow num).G.tail
  base_head : base.head = (ci.inst.joinWith ci.net.startFlow num).G.head
  stepScales : cfg.stepScales = mkStepScales w
  resScales : cfg.resScales = mkResScales w
  fineScales : cfg.fineScales = mkFineScales w
  static_dims : cfg.setupStatic.1 =
    ((ci.inst.joinWith ci.net.startFlow num).n,
     (ci.inst.joinWith ci.net.startFlow num).m,
     (ci.inst.joinWith ci.net.startFlow num).J,
     (ci.inst.joinWith ci.net.startFlow num).K)
  static_ends : cfg.setupStatic.2.1 = List.ofFn fun e =>
    (((ci.inst.joinWith ci.net.startFlow num).G.tail e).val,
     ((ci.inst.joinWith ci.net.startFlow num).G.head e).val,
     ((ci.inst.joinWith ci.net.startFlow num).group e).val)
  static_blocks : cfg.setupStatic.2.2.1 = List.ofFn fun j =>
    ((ci.inst.joinWith ci.net.startFlow num).block j).val
  static_inc_length : cfg.setupStatic.2.2.2.1.1.length =
    (ci.inst.joinWith ci.net.startFlow num).n
  static_inc : ∀ v : Fin (ci.inst.joinWith ci.net.startFlow num).n,
    (Segments.slice cfg.setupStatic.2.2.2.1 v.val).Nodup ∧
    (∀ e ∈ Segments.slice cfg.setupStatic.2.2.2.1 v.val,
      e < (ci.inst.joinWith ci.net.startFlow num).m) ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      e.val ∈ Segments.slice cfg.setupStatic.2.2.2.1 v.val ↔
        (ci.inst.joinWith ci.net.startFlow num).G.tail e = v ∨
        (ci.inst.joinWith ci.net.startFlow num).G.head e = v
  static_inc_flat_len : cfg.setupStatic.2.2.2.1.2.length ≤
    2 * (ci.inst.joinWith ci.net.startFlow num).m
  static_inc_ends_le : ∀ a ∈ cfg.setupStatic.2.2.2.1.1,
    a ≤ 2 * (ci.inst.joinWith ci.net.startFlow num).m
  static_inc_flat_lt : ∀ e ∈ cfg.setupStatic.2.2.2.1.2,
    e < (ci.inst.joinWith ci.net.startFlow num).m
  static_denom_pos : 0 < cfg.setupStatic.2.2.2.2.1
  static_denom_le : cfg.setupStatic.2.2.2.2.1 ≤ 2 ^ (10 * w.ell + 10)
  static_coeff : cfg.setupStatic.2.2.2.2.2.1.length =
      (ci.inst.joinWith ci.net.startFlow num).m ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.1.getD e.val default) =
          (ci.inst.joinWith ci.net.startFlow num).coeff e
  static_coeff_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.1,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)
  static_demand : cfg.setupStatic.2.2.2.2.2.2.1.length =
      (ci.inst.joinWith ci.net.startFlow num).n ∧
    ∀ v : Fin (ci.inst.joinWith ci.net.startFlow num).n,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.2.1.getD v.val default) =
          (ci.inst.joinWith ci.net.startFlow num).shiftedDemand v
  static_demand_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.2.1,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)
  static_cap : cfg.setupStatic.2.2.2.2.2.2.2.length =
      (ci.inst.joinWith ci.net.startFlow num).m ∧
    ∀ e : Fin (ci.inst.joinWith ci.net.startFlow num).m,
      FixedGrid.value cfg.setupStatic.2.2.2.2.1
        (cfg.setupStatic.2.2.2.2.2.2.2.getD e.val default) =
          (ci.inst.joinWith ci.net.startFlow num).cap e
  static_cap_le : ∀ p ∈ cfg.setupStatic.2.2.2.2.2.2.2,
    p.1 ≤ 2 ^ (10 * w.ell + 10) ∧ p.2 ≤ 2 ^ (10 * w.ell + 10)

/-- Non-circular `inputMetric` upper bound on the initial `LoopState` produced by
`wideStartup`, excluding `w.metricCap` so Stage 0 can choose `w.metricCap` cleanly (D81). -/
theorem wideStartup_metric_le {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ] :
    ∃ C e : ℕ, ∀ inp : Stage1Input Store,
      let x := inp.1
      let w := inp.2.1
      let s := inp.2.2.1
      let xs := inp.2.2.2
      inputMetric (wideStartup inp).2 ≤
        C * (inputMetric (x, s, xs) + w.baseScale) ^ e :=
  StartupImpl.WideStartup.wideStartup_metric_le_aux

/-- Correctness of `wideStartup`: on any valid `CoreInstance` with `m ≥ 1` and adequate
`WideSeeds`, `wideStartup` produces an encoded `LoopInput` matching `StageRegion.Loop.sourceState`
at a `Controller.Live` initial cursor, with `Controller.BlockLayout`, `CfgValid`,
`StageWordsBounded`, `Exit.Fixed` (using `collapse = List.range k`), and matching Stage 2
`Exit.Static`/`Exit.Params` (D81). -/
theorem wideStartup_spec {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (xs : List ℕ)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    (hcol : ∀ u : Fin ci.net.n,
      (collapseGraph
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).2.getD u.val 0 =
        (ci.inst.G.collapseWith num u).val) :
      let I := ci.inst.joinWith ci.net.startFlow num
      let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
      let τ := certTau d.L ci.net.U
      let S := pointGrid (ci.toParsed Rpub) w
      ∃ (base : IpmIn ℕ I.n I.m I.J 0 I.K) (static : Exit.Static) (params : Exit.Params)
        (cfg : SolverCfg) (c0 : BlockCursor I),
        wideStartup (ci.toParsed Rpub, w, ci.store, xs) =
          ((w.fuel, w.metricCap),
            Loop.sourceState base static params w.ell S cfg ci.store c0 xs 0) ∧
        BlockFlow.Word.BlockLayout base S ∧
        CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg ∧
        Exit.Fixed d E ci.family (joinedBlockView ci num) ci.κ ci.W₀ ci.queryWork ci.queryExp
          ci.store static params S ∧
        Exit.collapse (Exit.baseCall static params) = List.range I.n ∧
        ExitStaticMatch static (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
        params = mkExitParams (ci.toParsed Rpub) w ∧
        params = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
        (∀ C_price : ℕ, BlockFlow.Word.Live d τ C_price S c0) ∧
        StageWordsBounded c0.stage (2 ^ (20 * w.ell + 20)) ∧
        (scheduleAt d τ).rank c0.phase c0.left = w.fuel ∧
        static.1.1 = I.n ∧ static.1.2.1 = I.m := by
  intro I d τ S
  obtain ⟨base, static, params, cfg, c0, hEq, hLay, hCfg, hFix, hColId, hMatch, hParBP, hPar2,
      hLive, hStB, hRank, hSn, hSm⟩ :=
    StartupImpl.WideStartupSpec.wideStartup_spec_aux E ci hm Rpub hR2 hRdims hRcurv hE a_hier w
      hw.ell_eq hw.B_eq hw.kappa_le hw.kappaPow_eq hw.widthBase_eq
      hw.hierBudget_eq hw.hierWidthPow_eq hw.hierGameExp_eq hw.fuel_eq
      xs num hcol d rfl rfl rfl rfl rfl
      (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
  have hParMk : params = mkExitParams (ci.toParsed Rpub) w := by
    rw [hParBP, StartupImpl.ExitBuild.exitParamsFromBP_eq]; rfl
  refine ⟨base, static, params, cfg, c0, hEq, hLay,
    ⟨hCfg.B25, hCfg.B10, hCfg.reps, hCfg.hierControls, hCfg.hierGraph, hCfg.paramsStatic,
     hCfg.readoutStatic, hCfg.base_tail, hCfg.base_head, hCfg.stepScales, hCfg.resScales,
     hCfg.fineScales, hCfg.static_dims, hCfg.static_ends, hCfg.static_blocks,
     hCfg.static_inc_length, hCfg.static_inc, hCfg.static_inc_flat_len,
     hCfg.static_inc_ends_le, hCfg.static_inc_flat_lt,
     hCfg.static_denom_pos, hCfg.static_denom_le, hCfg.static_coeff, hCfg.static_coeff_le,
     hCfg.static_demand, hCfg.static_demand_le, hCfg.static_cap, hCfg.static_cap_le⟩,
    hFix, hColId, hMatch, hParMk, hPar2, hLive, hStB, hRank, hSn, hSm⟩

/-- Unconditional readiness of `wideCheckPrep`: for ANY candidate `(flowOut, priceW)`
(even corrupted output from a bad-tape Stage 1 run!), `wideCheckPrep` produces an
`Exit.Call` satisfying `Exit.Ready` with `params = mkExitParams` and `collapse` equal to the
real component collapse map (D81). -/
theorem wideCheckPrep_ready {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (flowOut priceW : List Parts) :
    let g : ArcRowsWords.Input :=
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
    let k := (collapseGraph g).1
    ∀ (num : ci.inst.G.Hub ≃ Fin k),
      (∀ u : Fin ci.net.n, (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
      let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
      let call := wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
      call.1 = ci.store ∧
      call.2.2.1 = mkExitParams (ci.toParsed Rpub) w ∧
      Exit.Ready d E ci.family (joinedBlockView ci num) ci.κ ci.W₀ ci.queryWork ci.queryExp
        ci.store call.2 ∧
      Exit.collapse call.2 =
        List.ofFn (fun v : Fin ci.net.n => (ci.inst.G.collapseWith num v).val) := by
  intro g k num hcol d call
  obtain ⟨hst, hpar, hready, hcolEq⟩ :=
    StartupImpl.CheckPrep.wideCheckPrep_ready_aux E ci hm Rpub hR2 hRdims hE w
      hw.ell_eq hw.B_eq hw.kappa_le hw.kappaPow_eq hw.widthBase_eq flowOut priceW
      num hcol d rfl rfl rfl
  refine ⟨hst, ?_, hready, hcolEq⟩
  dsimp only [call, wideCheckPrep]
  rw [hpar, StartupImpl.ExitBuild.exitParamsFromBP_eq]; rfl

/-- Idempotence of Stage 2 on any accepting Stage 1 exit reply: if Stage 1's `Exit.exitRun`
(with `collapse = List.range I.n`) accepted with reply `y`, then Stage 2 (`wideCheckPrep` +
`Exit.exitRun E` with the real `collapse` map) ALSO accepts (`flag = 1`) with the exact same
flows and denominator and the restored original-vertex prices (D81). -/
theorem wideCheckPrep_idempotent {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (x1 : Exit.Call)
    (hacc : Exit.flag (Exit.exitRun E (ci.store, x1)).2 = 1)
    (hstatic1 : ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1)
    (hparams1 : x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1)
    (hcol1 : Exit.collapse x1 = List.range x1.1.1.1) :
    let y1 := (Exit.exitRun E (ci.store, x1)).2
    let y2 := (Exit.exitRun E (wideCheckPrep (ci.toParsed Rpub, w, ci.store, y1.2.1, y1.2.2.1))).2
    Exit.flag y2 = 1 ∧ y2.2.1 = y1.2.1 ∧ y2.2.2.2 = y1.2.2.2 :=
  StartupImpl.CheckPrep.wideCheckPrep_idempotent_aux E ci hm Rpub w hw.B_eq x1
    hacc hstatic1 hparams1 hcol1

/-- Unconditional soundness of Stage 2: whenever `Exit.exitRun E` accepts on `wideCheckPrep`,
converting the `Exit.Reply` `(flag, flows, prices, μ)` to `WordSpec.Output = (1, μ, flows, prices)`
satisfies `AcceptsDual ci.inst ci.net.ε` (restoring both lower-bound shifts and components via
`BlockInstance.restoreWith_certified`)! -/
def replyToOutput (y : Exit.Reply) : Formalgo.Algorithms.BlockConvexFlow.Word.Output :=
  if y.1 = 1 then (1, y.2.2.2, y.2.1, y.2.2.1) else (0, 1, [], [])

theorem stage2_sound {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (flowOut priceW : List Parts)
    (hacc : Exit.flag (Exit.exitRun E
      (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2 = 1) :
    AcceptsDual ci.inst ci.net.ε ci.net.δ
      (replyToOutput (Exit.exitRun E
        (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2) :=
  StartupImpl.CheckPrep.stage2_sound_aux E ci hm Rpub hR2 hRdims hE w
    hw.ell_eq hw.B_eq hw.kappa_le hw.kappaPow_eq hw.widthBase_eq flowOut priceW
    (fun num => ⟨joinedProblem ci num hm Rpub hR2 hRdims hRcurv, rfl, rfl, rfl⟩)
    hacc

end BlockFlow.Word.Program
