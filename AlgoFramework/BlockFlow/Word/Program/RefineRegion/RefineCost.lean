import BlockFlow.Word.Program.RefineRegion.FineValid
import BlockFlow.Word.Program.RefineRegion.RefineCostCore
import BlockFlow.Word.Program.RefineRegion.ResBound
import BlockFlow.Ipm.Nonlinear.Size.Sampling

/-!
# WP6 helper: `validCall_bundle` and `refine_region_proof`

Connects the frozen sub-regions (`Setup.setup_region`, `Params.params_region`,
`StageRegion.readout_region`, `BillBounds.guardEmptyLiftProvider`, `Residual.Region.fullRegion`)
with `FineValid` (`DataWidths`, `Setup.Words.Bounded`, `Setup.Fine`, `Residual.Fine`) and
`RefineCostCore` (`trial_width_and_cost`, `refine_cost_core`) to export:
1. `validCall_bundle`: given any valid `(Live, TrimReady, StageWordsBounded, SparseGuarantee)` call,
   produces `Setup.Meets`, `m.Valid (Residual.residualF E)`, `Reads (Setup.liftProvider E) head m.oracle`,
   `Residual.Fine`, `head.width` bound, and all `RefineCostCore` envelope bounds (reused by both
   `refine_region_proof` and `Replay.lean`).
2. `refine_region_proof`: proves `RefineRegion.refine_region` verbatim.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.RefineCost

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Size
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Trial
open BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx
open BlockFlow.Word.Program.RefineRegion.Primitives
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.SetupValid
open BlockFlow.Word.Program.RefineRegion.TrialCost
open BlockFlow.Word.Program.RefineRegion.BillBounds
open BlockFlow.Word.Program.RefineRegion.ResBound
open BlockFlow.Word.Program.RefineRegion.FineValid
open BlockFlow.Word.Program.RefineRegion.RefineCostCore

/-- Helper: extract `1 ≤ A_s` from `WordsSmall c.saddle.q V head.ctx.1` when `V = A_s * M`
and `pOut.radius` represents `Cache.Live.R c ≥ 7`. -/
private theorem setup_As_pos {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {A_s M : ℕ} {S : Type} {ctx : BlockStep.Ctx S}
    (hsmall : WordsSmall c.saddle.q (A_s * M) ctx)
    (hrad : 0 < ctx.2.1.2.2.2.2.1.2 ∧
      (Engine.RationalWords.decode ctx.2.1.2.2.2.2.1 : ℝ) = Cache.Live.R c) :
    1 ≤ A_s := by
  by_contra hA0
  have hA : A_s = 0 := by omega
  rw [hA, Nat.zero_mul] at hsmall
  have hfit : SignedRatio.Fits ctx.2.1.2.2.2.2.1 0 := hsmall.ratios _ (by simp)
  have hnum : ctx.2.1.2.2.2.2.1.1.1 ≤ 1 := by
    have := hfit.num
    unfold magnitude at this; simp at this; omega
  have hR_ge : (7 : ℝ) ≤ Cache.Live.R c := by
    obtain ⟨_, _, _, hu⟩ := call_initial c
    have h1 := hu.one_le
    unfold Cache.Live.R responseBound cutoff
    linarith
  have hdec_le : (Engine.RationalWords.decode ctx.2.1.2.2.2.2.1 : ℝ) ≤ 1 := by
    unfold Engine.RationalWords.decode
    rw [Rat.mkRat_eq_div]
    have hden1 : (1 : ℝ) ≤ ctx.2.1.2.2.2.2.1.2 := by exact_mod_cast hrad.1
    have hden0 : (0 : ℝ) < ctx.2.1.2.2.2.2.1.2 := by linarith
    rw [Rat.cast_div]
    push_cast
    rw [div_le_iff₀ hden0]
    have hnumR : (ctx.2.1.2.2.2.2.1.1.1 : ℝ) ≤ 1 := by exact_mod_cast hnum
    have hneg0 : (0 : ℝ) ≤ ctx.2.1.2.2.2.2.1.1.2 := Nat.cast_nonneg _
    simp only [MachineKit.Signed.domain, Int.cast_sub, Int.cast_natCast]
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- Complete bundle for a single valid `(Live, TrimReady, StageWordsBounded, SparseGuarantee)` call:
produces `Setup.Meets`, `m.Valid (Residual.residualF E)`, `Reads`, `Residual.Fine`, `setupReg` cost,
`head.width`, and every envelope bound required by `RefineCostCore` and `Replay`. -/
theorem validCall_bundle {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (setupReg : VerifiedRegion setupBuild) (A_s e_s : ℕ)
    (hSetup : ∀ (F : Eval.Family) (s : Store) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
      Implements E F s κ W₀ T Hx →
      ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
        {k : ℕ} (hk : BlockWidth I k), k ≤ I.m →
        Setup.Numbered c → Setup.CostBlocks c F →
      ∀ (j a w v : ℕ), ParameterEnvelope c j → κ ≤ 2 ^ a →
        DataWidths c k (Setup.ascSize c) (Setup.ascOrder c) w → W₀ ≤ 2 ^ w →
      ∀ x : Setup.Words, Setup.Represents c x → Setup.Fine c hk κ W₀ A_s j a w x → x.Bounded w v →
        (setupBuild (s, x)).1 = x ∧
        Setup.Meets c E F s κ W₀ hk A_s j a w (A_s * (j + 1) * (w + v + scaleBits d.R + a + 1)) x
          (setupBuild (s, x)).2 ∧
        setupReg.plan.cost (s, x) ≤
          A_s * (Setup.volume c + 1) * (A_s * (j + 1) * (w + v + scaleBits d.R + a + 1)) ^ e_s +
            I.K * T x.fine.1.2.2 x.fine.1.1)
    (A_p : ℕ)
    (hParBnd : ∀ x : Params.Input,
      let y := Params.params x
      let z := y.head
      ∀ a ∈ [y.n, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2,
        y.h.1.1, y.h.2, y.alpha.1.1, y.alpha.2, y.radius.1.1, y.radius.2,
        y.omega.1.1, y.omega.2, y.rho.1.1, y.rho.2, y.mu.1, y.mu.2,
        y.stepH.1, y.stepH.2, y.stepAlpha.1, y.stepAlpha.2], a ≤ 2 ^ (A_p * x.size))
    (C_K e_K : ℕ)
    (hCK : ∀ {I : BlockInstance} (d : Problem I) (a k : ℕ), 1 ≤ k →
      ∀ (c : Call d (cutQuality d.R a) (cutOverlap d.R)) (L_rat : ℕ),
        d.L / Real.sqrt d.ε ≤ (L_rat : ℝ) →
        (callPlan c k).K ≤ C_K * (I.n + I.m) * k * L_rat * (scaleBits d.R + a + 1) ^ e_K ∧
        Cap.limit (callPlan c k).K (2 / (k : ℝ)) ≤
          8 * C_K * (I.n + I.m) * L_rat * (scaleBits d.R + a + 1) ^ e_K) :
    let A_setup := max (max A_s 1) (A_p + 1)
    let C_w := cwMin A_setup A_p
    let C_V := 4 * (A_s + 1) * (C_K + 4 * e_K + 3000) + 100
    1 ≤ C_V ∧
    ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
      (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
      (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
      (hRcurv : ci.L ≤ Rpub)
      (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
      (a_hier : ℕ) (w : WideSeeds)
      (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
      {num : ci.inst.G.Hub ≃ Fin (collapseGraph
        (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
      (base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
        (ci.inst.joinWith ci.net.startFlow num).m
        (ci.inst.joinWith ci.net.startFlow num).J 0
        (ci.inst.joinWith ci.net.startFlow num).K)
      (static : Exit.Static) (params : Exit.Params) (cfg : SolverCfg)
      (C_price : ℕ) (c : BlockCursor (ci.inst.joinWith ci.net.startFlow num))
      (q : PointData (ci.inst.joinWith ci.net.startFlow num).n
        (ci.inst.joinWith ci.net.startFlow num).m
        (ci.inst.joinWith ci.net.startFlow num).J)
      (r : ℕ) (xs : List ℕ) (i : ℕ)
      (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
        (ci.inst.joinWith ci.net.startFlow num).m)),
      let I := ci.inst.joinWith ci.net.startFlow num
      let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
      let τ := certTau d.L ci.net.U
      let S := pointGrid (ci.toParsed Rpub) w
      let state := StageRegion.Loop.sourceState base static params w.ell S cfg ci.store
        { c with point := q } xs i
      let cuts := Impl.Hierarchy.DriverWords.familyWords f
      let pIn := mkParamsInput' cfg cuts.1.length state.1.1.2.2
      let pOut := Params.params pIn
      let sWords := mkSetupWords' state cuts pOut
      let head := (setupBuild (ci.store, sWords)).2
      CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg →
      C_price ≤ 2 ^ (10000000 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1)) →
      StageWordsBounded c.stage (2 ^ (60 * w.ell + 60)) →
      c.left = r + 1 →
      ∀ (hLive : BlockFlow.Word.Live d τ C_price S c)
        (hTrim : BlockFlow.Word.TrimReady d τ C_price S c q)
        (hsg : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (q.primal S))
          (Tape.Installed.familyCuts (some f))
          (cutQuality d.R a_hier) (cutOverlap d.R)),
        (∀ k : Fin f.count, (Buckets.row f.rows k).Nodup) →
        let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
          C_price S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
        ∃ (V : ℕ) (m : Mount d (Setup.FullCtx Store) call (ci_blockWidth ci num)),
          let l := m.mounted (Residual.residualF E)
          Setup.Meets call E ci.family ci.store ci.κ ci.W₀ (ci_blockWidth ci num)
            A_s (cutDegree a_hier) w.kappaBits
            (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀) V sWords head ∧
          m.ctx = head.ctx ∧
          m.n = sWords.n ∧
          m.slot = Setup.ascSlot call ∧
          head = headOf m.ctx l m.slot ∧
          m.Valid (Residual.residualF E) ∧
          Reads (Setup.liftProvider E) head m.oracle ∧
          Residual.Fine call l.trial ci.κ ci.W₀ (Setup.ascSize call) (Setup.ascOrder call)
            m.n m.ctx ∧
          m.h.model = call.params.h ∧
          m.alpha.model = call.params.alpha ∧
          m.layout.tail = I.G.tail ∧
          m.layout.head = I.G.head ∧
          (∀ v e, e ∈ m.layout.inc v ↔ m.layout.tail e = v ∨ m.layout.head e = v) ∧
          (∀ j : Fin call.cuts.length, (m.layout.cuts j).toFinset = call.cuts.get j) ∧
          setupReg.plan.cost (ci.store, sWords) ≤
            A_s * (Setup.volume call + 1) * V ^ e_s +
              I.K * ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 ∧
          (0 < pOut.stepAlpha.2 ∧ call.params.alpha = (pOut.stepAlpha.1 : ℝ) / pOut.stepAlpha.2) ∧
          (0 < pOut.stepH.2 ∧ call.params.h = (pOut.stepH.1 : ℝ) / pOut.stepH.2) ∧
          1 ≤ V ∧
          V ≤ C_V * w.smallSum ^ 2 ∧
          sWords.n ≤ 2 ^ V ∧
          sWords.ctxScalars.1.1 = w.unit ∧
          sWords.ctxScalars.1.2.2 = 4 * w.unit ∧
          sWords.ctxScalars.2.1.1 = w.unit ∧
          2 ^ sWords.ctxScalars.2.1.2.1 ≤ 200 * w.smallSum ∧
          sWords.res.1.1 = sWords.n ∧
          sWords.res.2.1.1 ≤ 2 ^ V ∧
          sWords.res.2.1.2.1 ≤ 2 ^ V ∧
          sWords.res.2.1.2.2 ≤ sWords.n * 2 ^ V ∧
          sWords.res.2.2.1 = 4 * w.unit ∧
          sWords.res.2.2.2.2 = 4 * w.unit ∧
          sWords.fine.1.1 = w.unit ∧
          sWords.fine.1.2.2 = 4 * w.unit ∧
          ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ ≤ 2 ^ V ∧
          2 * m.n * l.table.1 ≤ 2 ^ V ∧
          head.fuel * (2 * m.n * ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊) ≤ 2 ^ V ∧
          ⌈(m.n : ℝ) ^ 2 * ((call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U)⌉₊ ≤ 2 ^ V ∧
          (callPlan call ci.arity).bits ≤ 100 * C_V * w.smallSum ^ 2 ∧
          l.layout.h ≤ 100 * C_V * w.smallSum ^ 2 ∧
          l.layout.H ≤ 100 * C_V * w.smallSum ^ 2 ∧
          cutoff l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) ∧
          priceBound l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) ∧
          l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) ∧
          l.precision.M ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) ∧
          rate l.trial.U (l.trial.s * l.trial.k) ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) ∧
          cutOverlap (Rpub : ℝ) ≤ 100 * C_V * w.smallSum ^ 2 := by
  intro A_setup C_w C_V
  refine ⟨by unfold C_V; omega, ?_⟩
  intro ci hm Rpub hR2 hRdims hRcurv hE a_hier w hw num base static params cfg C_price c q r
    xs i f I d τ S state cuts pIn pOut sWords head hcfg hCpr hStage hleft hLive hTrim hsg hnodup call
  set j := cutDegree a_hier
  set wd := wData A_setup A_p j w.ell ci.W₀
  set vs := vScales A_setup A_p j w.ell ci.W₀ w.unit
  have hS_pos : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hell_pos : 1 ≤ w.ell := by
    rw [hw.ell_eq]; exact scaleBits_pos (by exact_mod_cast hR2)
  have hCw_le : cwMin A_setup A_p ≤ C_w := le_rfl
  have hAs_le : A_s ≤ A_setup := (le_max_left A_s 1).trans (le_max_left _ _)
  have hAp_le : A_p + 1 ≤ A_setup := le_max_right _ _
  have hEnv : ParameterEnvelope call j := hierarchy_envelope a_hier call
  have hk_le_m : ci.arity ≤ I.m := ci_arity_le_m ci hm num
  have hI_J : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hR_le_B : Rpub ≤ 2 ^ w.ell := by
    have h1 : (Rpub : ℝ) ≤ dyadicScale (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    unfold dyadicScale at h1; rw [← hw.ell_eq] at h1; exact_mod_cast h1
  have hInm_le_R : I.n + I.m ≤ Rpub := by
    have hs := d.size
    change (I.n : ℝ) + (I.m : ℝ) ≤ (Rpub : ℝ) at hs
    exact_mod_cast hs
  -- Step 1: `Params.reads`, `Setup.Represents`, `DataWidths`, `Bounded`, `Setup.Fine`
  have hcutsLen : cuts.1.length = (Tape.Installed.familyCuts (some f)).length := by
    simp only [cuts, Impl.Hierarchy.DriverWords.familyWords, Segments.encode,
      Tape.Installed.familyCuts, List.length_map, Vector.length_toList]
    have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
      intro b ls; induction ls generalizing b with
      | nil => rfl
      | cons _ _ ih => simp [Segments.endsFrom, ih]
    rw [hends, List.length_ofFn]
  have hReads_in : Params.Reads call ci.arity pIn := by
    have h0 := params_reads_of_cfg ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
      hcfg hLive hTrim (Tape.Installed.familyCuts (some f)) hsg
    have hpIn_eq : pIn = mkParamsInput' cfg (Tape.Installed.familyCuts (some f)).length c.left := by
      change mkParamsInput' cfg cuts.1.length c.left = _
      rw [hcutsLen]
    rw [hpIn_eq]; exact h0
  have hReads_base := Params.params_correct call (ci_blockWidth ci num) pIn hReads_in
  have hnodup_slice : ∀ k : Fin f.count, (Segments.slice cuts k.val).Nodup := fun k => by
    have h1 : Segments.slice cuts k.val = (Buckets.row f.rows k).map Fin.val := by
      unfold cuts Impl.Hierarchy.DriverWords.familyWords
      rw [Segments.slice_encode (by simp [k.isLt])]; simp
    rw [h1]
    exact (hnodup k).map Fin.val_injective
  have hRep : Setup.Represents call sWords :=
    setup_represents ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
      hcfg hLive hTrim f hsg hnodup_slice xs i pOut
  obtain ⟨hDW, hW0_wd, hBnd0⟩ :=
    dataWidths_and_bounded ci hm Rpub hR2 hRdims hRcurv a_hier A_setup A_p C_w w hw hParBnd
      num hcfg hCpr hStage hleft hLive hTrim f hsg hnodup_slice xs i
  have hFine_setup : Setup.Fine call (ci_blockWidth ci num) ci.κ ci.W₀ A_setup j w.kappaBits wd sWords :=
    setup_fine ci hm Rpub hR2 hRdims hRcurv a_hier A_setup A_p C_w w hw hCw_le
      num hcfg hLive hTrim f hsg xs i hDW hBnd0
  have hFine_As : Setup.Fine call (ci_blockWidth ci num) ci.κ ci.W₀ A_s j w.kappaBits wd sWords :=
    setupFine_mono_A hAs_le hFine_setup
  -- Step 2: Choose `v_pass := vs + (C_K + 4 * e_K + 1000) * w.smallSum` and call `hSetup`!
  set v_pass : ℕ := vs + (C_K + 4 * e_K + 1000) * w.smallSum
  have hBnd_pass : sWords.Bounded wd v_pass :=
    setupWords_bounded_mono_v (Nat.le_add_right vs _) hBnd0
  set V : ℕ := A_s * (j + 1) * (wd + v_pass + scaleBits d.R + w.kappaBits + 1)
  have hSetup_out := hSetup ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp hE
    call (ci_blockWidth ci num) hk_le_m (Setup.numbered call)
    (joined_costBlocks ci num hm Rpub hR2 hRdims hRcurv call)
    j w.kappaBits wd v_pass hEnv hw.kappa_le hDW hW0_wd sWords hRep hFine_As hBnd_pass
  have hMeets : Setup.Meets call E ci.family ci.store ci.κ ci.W₀ (ci_blockWidth ci num)
      A_s j w.kappaBits wd V sWords head := hSetup_out.2.1
  have hsetup_cost : setupReg.plan.cost (ci.store, sWords) ≤
      A_s * (Setup.volume call + 1) * V ^ e_s +
        I.K * ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 := hSetup_out.2.2
  -- Extract `1 ≤ A_s` via `setup_As_pos`!
  have hAs_pos : 1 ≤ A_s := by
    have hsmall : WordsSmall call.saddle.q (A_s * ((j + 1) * (wd + v_pass + scaleBits d.R + w.kappaBits + 1))) head.ctx.1 := by
      have heq : A_s * ((j + 1) * (wd + v_pass + scaleBits d.R + w.kappaBits + 1)) = V := by
        unfold V; ring
      rw [heq]; exact hMeets.2.2.2.2.2.2.2.2.1
    have hsc : head.ctx.1.2.1 = sWords.ctxScalars := hMeets.2.2.2.2.2.2.1
    have hrad : 0 < head.ctx.1.2.1.2.2.2.2.1.2 ∧
        (Engine.RationalWords.decode head.ctx.1.2.1.2.2.2.2.1 : ℝ) = Cache.Live.R call := by
      rw [hsc]
      exact hReads_base.2.2.2.2.1
    exact setup_As_pos call hsmall hrad
  have hv_le_V : v_pass ≤ V := by
    unfold V
    have h1 : 1 ≤ A_s * (j + 1) := Nat.mul_pos hAs_pos (Nat.succ_pos j)
    calc v_pass ≤ wd + v_pass + scaleBits d.R + w.kappaBits + 1 := by omega
      _ = 1 * (wd + v_pass + scaleBits d.R + w.kappaBits + 1) := (Nat.one_mul _).symm
      _ ≤ A_s * (j + 1) * (wd + v_pass + scaleBits d.R + w.kappaBits + 1) :=
          Nat.mul_le_mul_right _ h1
  have hV_pos : 1 ≤ V := (by unfold v_pass vs vScales; omega : 1 ≤ v_pass).trans hv_le_V
  -- Step 3: Extract `m : Mount` and prove `Residual.Fine` and `m.Valid (Residual.residualF E)`!
  obtain ⟨m, hm_ctx, hm_n, hm_slot, _, hm_h, hm_al, hm_tail, hm_head, hm_inc, hm_cuts,
    _, _, hm_G⟩ := hMeets.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hhead_eq, hreads, hcorr, hacc, habnd⟩ := hm_G (Residual.residualF E)
  set l := m.mounted (Residual.residualF E)
  have hres_bits : 2 ^ l.trial.primalResidualBits ≤ pOut.n := by
    change 2 ^ l.trial.primalResidualBits ≤ sWords.n
    rw [← hm_n]
    exact (Nat.pow_le_pow_right two_pos ((le_max_right _ _).trans (le_max_right _ _))).trans l.grid
  have hresFine : Residual.Fine call l.trial ci.κ ci.W₀ (Setup.ascSize call) (Setup.ascOrder call)
      m.n m.ctx := by
    rw [hm_n]
    exact residual_fine ci hm Rpub hR2 hRdims hRcurv a_hier A_setup A_p C_w w hw hCw_le num hcfg
      hLive hTrim f hsg xs i hDW hBnd0 l.trial rfl rfl rfl rfl m.ctx
      ((congrArg Prod.snd hm_ctx).trans hMeets.2.1) hres_bits
  have hmValid : m.Valid (Residual.residualF E) :=
    Residual.mount_valid call m hE ((congrArg (fun z => z.1.1) hm_ctx).trans hMeets.1)
      (hm_ctx ▸ hMeets.2.2.2.2.2.1) hresFine hcorr hacc habnd
  -- Step 4: Envelope bounds on `V ≤ C_V * w.smallSum ^ 2` and all scales!
  have hwd_le_unit : wd ≤ w.unit := by
    have hsu : 10000 * BlockStep.sizeUnit (Rpub : ℝ) j wd w.kappaBits ≤ w.unit :=
      unit_ge_sizeUnit hw hCw_le
    have h1 : wd ≤ BlockStep.sizeUnit (Rpub : ℝ) j wd w.kappaBits := by
      unfold BlockStep.sizeUnit
      have hpos : 1 ≤ j + 1 := Nat.succ_pos j
      calc wd ≤ wd + scaleBits (Rpub : ℝ) + w.kappaBits + 1 := by omega
        _ ≤ (j + 1) * (wd + scaleBits (Rpub : ℝ) + w.kappaBits + 1) :=
            Nat.le_mul_of_pos_left _ hpos
    omega
  have hj_le_unit : j + 1 ≤ w.unit := by
    calc j + 1 ≤ (j + 1) * 1 := by omega
      _ ≤ (j + 1) * (C_w * (j + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
            w.ell + w.kappaBits + ci.W₀ + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ w.unit := hw.unit_ge
  have hj_le_S : j + 1 ≤ w.smallSum := hj_le_unit.trans (by unfold WideSeeds.smallSum; omega)
  have hwd_le_S : wd ≤ w.smallSum := hwd_le_unit.trans (by unfold WideSeeds.smallSum; omega)
  have hV_le_CV : V ≤ C_V * w.smallSum ^ 2 := by
    have hinner : wd + v_pass + scaleBits d.R + w.kappaBits + 1 ≤
        (C_K + 4 * e_K + 3000) * w.smallSum := by
      have hell_S : scaleBits d.R ≤ w.smallSum := by
        change scaleBits (Rpub : ℝ) ≤ w.smallSum
        rw [← hw.ell_eq]; unfold WideSeeds.smallSum; omega
      have hkap_S : w.kappaBits ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      have hvs_S : vs ≤ 1500 * w.smallSum := by
        unfold vs vScales
        have : w.unit ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
        omega
      have heq : (C_K + 4 * e_K + 3000) * w.smallSum =
          (C_K + 4 * e_K + 1000) * w.smallSum + 2000 * w.smallSum := by ring
      unfold v_pass; omega
    calc V = A_s * (j + 1) * (wd + v_pass + scaleBits d.R + w.kappaBits + 1) := rfl
      _ ≤ (A_s + 1) * w.smallSum * ((C_K + 4 * e_K + 3000) * w.smallSum) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) hj_le_S) hinner
      _ = (A_s + 1) * (C_K + 4 * e_K + 3000) * w.smallSum ^ 2 := by rw [sq]; ring
      _ ≤ C_V * w.smallSum ^ 2 := Nat.mul_le_mul_right _ (by
          unfold C_V
          have h1 := Nat.le_mul_of_pos_left ((A_s + 1) * (C_K + 4 * e_K + 3000)) (by norm_num : 0 < 4)
          rw [← Nat.mul_assoc] at h1
          exact h1.trans (Nat.le_add_right _ 100))
  -- Scale & exponent bounds!
  have hS_le_wd : wd ≤ v_pass := by unfold v_pass vs vScales; omega
  have hvs_le_V : vs ≤ V := (Nat.le_add_right vs _).trans hv_le_V
  have hwd_le_V : wd ≤ V := hS_le_wd.trans hv_le_V
  have hn_le_wd : sWords.n ≤ 2 ^ wd := hBnd0.data sWords.n (by
    unfold Setup.Words.dataNats
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr rfl)
  have hn_le_V : sWords.n ≤ 2 ^ V := hn_le_wd.trans (Nat.pow_le_pow_right two_pos hwd_le_V)
  have hsc_fh : 2 ^ sWords.ctxScalars.2.1.2.1 ≤ 200 * w.smallSum := by
    change 2 ^ (cfg.stepScales.2.1.2.1) ≤ _
    rw [hcfg.stepScales]
    change 2 ^ (Nat.clog 2 (w.unit + 1) + 6) ≤ _
    rw [pow_add]
    have hcl : 2 ^ Nat.clog 2 (w.unit + 1) ≤ 2 * (w.unit + 1) := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_pos w.unit) with h1 | h2
      · have h0 : w.unit = 0 := by omega
        rw [h0]; simp
      · have hpos : 1 ≤ Nat.clog 2 (w.unit + 1) := Nat.clog_pos (by norm_num) h2
        have hlt : 2 ^ (Nat.clog 2 (w.unit + 1) - 1) < w.unit + 1 :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
        have hpow : 2 ^ Nat.clog 2 (w.unit + 1) = 2 * 2 ^ (Nat.clog 2 (w.unit + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        omega
    have hu_S : w.unit + 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
    norm_num; omega
  have hZ_pow_V : ∀ t, t ≤ 400 → w.Z ^ t ≤ 2 ^ V := fun t ht => by
    rw [hw.Z_eq, ← pow_mul]
    refine Nat.pow_le_pow_right two_pos ?_
    have h1 : w.unit * t ≤ 400 * w.unit := by
      calc w.unit * t ≤ w.unit * 400 := Nat.mul_le_mul_left _ ht
        _ = 400 * w.unit := Nat.mul_comm _ _
    have h2 : 400 * w.unit ≤ vs := by unfold vs vScales; omega
    omega
  -- Bounds on `l.trial.U`, `cutoff`, `priceBound`, `l.table.1`, `head.fuel`, `l.precision.M`, `rate`!
  have hB_eq_real : dyadicScale d.R = (2 : ℝ) ^ w.ell := by
    unfold dyadicScale; change (2 : ℝ) ^ scaleBits (Rpub : ℝ) = _; rw [← hw.ell_eq]
  have hU_le : l.trial.U ≤ (2 : ℝ) ^ ((j + 21) * w.ell) := by
    have h1 : l.trial.U ≤ dyadicScale d.R ^ (j + 20) := hEnv.U_upper
    rw [hB_eq_real, ← pow_mul] at h1
    refine h1.trans (pow_le_pow_right₀ one_le_two ?_)
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hU_ge1 : 1 ≤ l.trial.U := l.trial.initial.one_le
  have hcut_le : cutoff l.trial.U ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 9) := by
    unfold cutoff
    calc 260 * l.trial.U ≤ (2 : ℝ) ^ 9 * (2 : ℝ) ^ ((j + 21) * w.ell) := by
          have : (260 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
          exact mul_le_mul this hU_le (by linarith) (by positivity)
      _ = (2 : ℝ) ^ ((j + 21) * w.ell + 9) := by rw [← pow_add, Nat.add_comm]
  have hprB_le : priceBound l.trial.U ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 12) := by
    unfold priceBound responseBound cutoff
    calc 2 * (1 + 7 * (l.trial.U + 260 * l.trial.U))
        ≤ 4000 * l.trial.U := by linarith
      _ ≤ (2 : ℝ) ^ 12 * (2 : ℝ) ^ ((j + 21) * w.ell) := by
          have : (4000 : ℝ) ≤ (2 : ℝ) ^ 12 := by norm_num
          exact mul_le_mul this hU_le (by linarith) (by positivity)
      _ = (2 : ℝ) ^ ((j + 21) * w.ell + 12) := by rw [← pow_add, Nat.add_comm]
  have h21_le_wd : (j + 21) * w.ell + 30 ≤ wd := by
    unfold wd wData
    have h1 : (j + 21) * w.ell ≤ 22 * (j + 1) * (w.ell + 1) := by
      have : j + 21 ≤ 22 * (j + 1) := by omega
      calc (j + 21) * w.ell ≤ (22 * (j + 1)) * (w.ell + 1) := Nat.mul_le_mul this (Nat.le_succ _)
        _ = 22 * (j + 1) * (w.ell + 1) := by ring
    have h2 : 22 * (j + 1) * (w.ell + 1) ≤ (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) := by
      have : 22 ≤ (10000000 + 25 * A_p + 1000) * (A_setup + 100) := by
        calc 22 = 22 * 1 := by norm_num
          _ ≤ (10000000 + 25 * A_p + 1000) * (A_setup + 100) :=
              Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
    omega
  have hP_le_2wd : ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ ≤ 2 ^ (2 * wd) := by
    refine Nat.ceil_le.mpr ?_
    have hmn : (m.n : ℝ) ≤ (2 : ℝ) ^ wd := by rw [hm_n]; exact_mod_cast hn_le_wd
    calc (m.n : ℝ) * priceBound l.trial.U
        ≤ (2 : ℝ) ^ wd * (2 : ℝ) ^ ((j + 21) * w.ell + 12) :=
          mul_le_mul hmn hprB_le (by unfold priceBound responseBound cutoff; linarith) (by positivity)
      _ = (2 : ℝ) ^ (wd + ((j + 21) * w.ell + 12)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * wd) := pow_le_pow_right₀ one_le_two (by omega)
      _ = ((2 ^ (2 * wd) : ℕ) : ℝ) := by push_cast; rfl
  have hP_le_V : ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ ≤ 2 ^ V :=
    hP_le_2wd.trans (Nat.pow_le_pow_right two_pos (by unfold v_pass vs vScales at *; omega))
  have htab_le_2wd : 2 * m.n * l.table.1 ≤ 2 ^ (2 * wd + 10) := by
    have htab1 : l.table.1 ≤ 2 ^ ((j + 21) * w.ell + 14) := by
      change ⌈2 * (1 + priceBound l.trial.U)⌉₊ ≤ _
      refine Nat.ceil_le.mpr ?_
      have h1 : (1 : ℝ) ≤ priceBound l.trial.U := by unfold priceBound responseBound cutoff; linarith
      calc 2 * (1 + priceBound l.trial.U) ≤ 4 * priceBound l.trial.U := by linarith
        _ ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ ((j + 21) * w.ell + 12) := by
            have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            rw [this]; exact mul_le_mul_of_nonneg_left hprB_le (by positivity)
        _ = ((2 ^ ((j + 21) * w.ell + 14) : ℕ) : ℝ) := by
            push_cast; rw [← pow_add, show 2 + ((j + 21) * w.ell + 12) = (j + 21) * w.ell + 14 by omega]
    calc 2 * m.n * l.table.1 ≤ 2 * 2 ^ wd * 2 ^ ((j + 21) * w.ell + 14) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hm_n ▸ hn_le_wd)) htab1
      _ = 2 ^ (1 + wd + ((j + 21) * w.ell + 14)) := by
          rw [show 2 * 2 ^ wd = 2 ^ (1 + wd) by rw [pow_add, pow_one], ← pow_add]
      _ ≤ 2 ^ (2 * wd + 10) := Nat.pow_le_pow_right two_pos (by omega)
  have htab_le_V : 2 * m.n * l.table.1 ≤ 2 ^ V :=
    htab_le_2wd.trans (Nat.pow_le_pow_right two_pos (by unfold v_pass vs vScales at *; omega))
  -- `head.fuel` exponential bound (for `head.fuel * (2 * m.n * ⌈...⌉₊) ≤ 2 ^ V`)!
  have hfuel_le_pow : head.fuel ≤ 2 ^ ((C_K + 3 * e_K + 20) * w.smallSum) := by
    have hLrat_spec := ratio_L_sqrtEps_le ci hm Rpub hR2 hRdims hRcurv num
    set L_rat := ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)
    have hf1 := (hCK d a_hier ci.arity (ci_blockWidth ci num).1 call L_rat hLrat_spec.1).2
    have hhead_fuel : head.fuel = Cap.limit (callPlan call ci.arity).K (2 / (ci.arity : ℝ)) := by
      rw [hhead_eq]; rfl
    rw [hhead_fuel]
    have hL_le : L_rat ≤ 2 ^ (2 * w.ell + 2) := by
      have h1 : (ci.Lnum + ci.Lden - 1) / ci.Lden ≤ Rpub + 1 := by
        have hden : 0 < ci.Lden := ci.Lden_pos
        have hL_le_R : (ci.Lnum : ℝ) / ci.Lden ≤ Rpub := hRcurv
        have hnum_le : ci.Lnum ≤ Rpub * ci.Lden := by
          have hdenR : (0 : ℝ) < ci.Lden := by exact_mod_cast hden
          have h := (div_le_iff₀ hdenR).mp hL_le_R
          exact_mod_cast h
        exact Nat.div_le_of_le_mul (by
          have : ci.Lden * (Rpub + 1) = Rpub * ci.Lden + ci.Lden := by ring
          omega)
      have h2 : Nat.sqrt (ci.net.U / ci.net.eps) + 1 ≤ Rpub + 1 := by
        have hsq : Nat.sqrt (ci.net.U / ci.net.eps) ≤ ci.net.U / ci.net.eps := Nat.sqrt_le_self _
        have hdiv : ci.net.U / ci.net.eps ≤ ci.net.U := Nat.div_le_self _ _
        omega
      have hR1 : Rpub + 1 ≤ 2 ^ (w.ell + 1) := by
        have : 1 ≤ 2 ^ w.ell := Nat.one_le_two_pow
        rw [pow_succ]; omega
      calc L_rat ≤ (Rpub + 1) * (Rpub + 1) := Nat.mul_le_mul h1 h2
        _ ≤ 2 ^ (w.ell + 1) * 2 ^ (w.ell + 1) := Nat.mul_le_mul hR1 hR1
        _ = 2 ^ (2 * w.ell + 2) := by rw [← pow_add]; congr 1; ring
    have ha_le_S : a_hier ≤ w.smallSum := by
      have : a_hier ≤ j := by unfold j cutDegree; omega
      omega
    have hS3_pow : (scaleBits d.R + a_hier + 1) ^ e_K ≤ 2 ^ (3 * e_K * w.smallSum) := by
      have h1 : scaleBits d.R + a_hier + 1 ≤ 3 * w.smallSum := by
        change scaleBits (Rpub : ℝ) + a_hier + 1 ≤ 3 * w.smallSum
        rw [← hw.ell_eq]; unfold WideSeeds.smallSum at *; omega
      have h2 : 3 * w.smallSum ≤ 2 ^ (3 * w.smallSum) := Nat.lt_two_pow_self.le
      calc (scaleBits d.R + a_hier + 1) ^ e_K
          ≤ (2 ^ (3 * w.smallSum)) ^ e_K := Nat.pow_le_pow_left (h1.trans h2) e_K
        _ = 2 ^ (3 * e_K * w.smallSum) := by rw [← pow_mul]; congr 1; ring
    have h8CK : 8 * C_K ≤ 2 ^ (C_K + 4) := by
      have h1 : C_K ≤ 2 ^ C_K := Nat.lt_two_pow_self.le
      calc 8 * C_K ≤ 8 * 2 ^ C_K := Nat.mul_le_mul_left 8 h1
        _ = 2 ^ (C_K + 3) := by rw [pow_add]; ring
        _ ≤ 2 ^ (C_K + 4) := Nat.pow_le_pow_right two_pos (by omega)
    have hInm_pow : I.n + I.m ≤ 2 ^ w.ell := hInm_le_R.trans hR_le_B
    calc Cap.limit (callPlan call ci.arity).K (2 / (ci.arity : ℝ))
        ≤ 8 * C_K * (I.n + I.m) * L_rat * (scaleBits d.R + a_hier + 1) ^ e_K := hf1
      _ ≤ 2 ^ (C_K + 4) * 2 ^ w.ell * 2 ^ (2 * w.ell + 2) * 2 ^ (3 * e_K * w.smallSum) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h8CK hInm_pow) hL_le) hS3_pow
      _ = 2 ^ (C_K + 4 + w.ell + (2 * w.ell + 2) + 3 * e_K * w.smallSum) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ ((C_K + 3 * e_K + 20) * w.smallSum) := by
          refine Nat.pow_le_pow_right two_pos ?_
          have hell_S : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
          have hCK_S : C_K ≤ C_K * w.smallSum := Nat.le_mul_of_pos_right _ hS_pos
          have heq : (C_K + 3 * e_K + 20) * w.smallSum =
              C_K * w.smallSum + 3 * e_K * w.smallSum + 20 * w.smallSum := by ring
          omega
  have hfuelP_le_V : head.fuel * (2 * m.n * ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊) ≤ 2 ^ V := by
    calc head.fuel * (2 * m.n * ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊)
        ≤ 2 ^ ((C_K + 3 * e_K + 20) * w.smallSum) * (2 * 2 ^ wd * 2 ^ (2 * wd)) :=
          Nat.mul_le_mul hfuel_le_pow (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hm_n ▸ hn_le_wd)) hP_le_2wd)
      _ = 2 ^ ((C_K + 3 * e_K + 20) * w.smallSum + 3 * wd + 1) := by
          have h2w : 2 * 2 ^ wd * 2 ^ (2 * wd) = 2 ^ (3 * wd + 1) := by
            rw [show 2 * 2 ^ wd = 2 ^ (1 + wd) by rw [pow_add, pow_one], ← pow_add,
              show 1 + wd + 2 * wd = 3 * wd + 1 by omega]
          rw [h2w, ← pow_add, ← Nat.add_assoc]
      _ ≤ 2 ^ v_pass := Nat.pow_le_pow_right two_pos (by
          have hvs_ge : 3 * wd + 1 ≤ vs := by
            change 3 * wd + 1 ≤ 400 * w.unit + 2 * wd + 1000
            omega
          have h1 : (C_K + 3 * e_K + 20) * w.smallSum ≤ (C_K + 4 * e_K + 1000) * w.smallSum :=
            Nat.mul_le_mul_right _ (by omega)
          change (C_K + 3 * e_K + 20) * w.smallSum + 3 * wd + 1 ≤
            vs + (C_K + 4 * e_K + 1000) * w.smallSum
          omega)
      _ ≤ 2 ^ V := Nat.pow_le_pow_right two_pos hv_le_V
  have hcw_le_V : ⌈(m.n : ℝ) ^ 2 * ((call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U)⌉₊ ≤ 2 ^ V := by
    refine Nat.ceil_le.mpr ?_
    have hmn : (m.n : ℝ) ≤ (2 : ℝ) ^ wd := by rw [hm_n]; exact_mod_cast hn_le_wd
    have hN_le : (call.saddle.N : ℝ) ≤ (2 : ℝ) ^ (w.ell + 2) := by
      have hN_eq : call.saddle.N = 2 * I.m + I.J := by have := Setup.card_N call; dsimp only [I]; omega
      have hN_nat : call.saddle.N ≤ 2 ^ (w.ell + 2) := by
        have hmB : I.m ≤ 2 ^ w.ell := (show I.m ≤ Rpub by omega).trans hR_le_B
        rw [pow_add]; norm_num; omega
      exact_mod_cast hN_nat
    have hsum : (call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 11) := by
      have h1 : (2 : ℝ) ^ (w.ell + 2) ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 9) :=
        pow_le_pow_right₀ one_le_two (by have : w.ell ≤ (j + 21) * w.ell := Nat.le_mul_of_pos_left _ (by omega); omega)
      have h2 : l.trial.U ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 9) :=
        hU_le.trans (pow_le_pow_right₀ one_le_two (by omega))
      calc (call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U
          ≤ 3 * (2 : ℝ) ^ ((j + 21) * w.ell + 9) := by linarith
        _ ≤ 4 * (2 : ℝ) ^ ((j + 21) * w.ell + 9) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ ((j + 21) * w.ell + 9) := by positivity
            linarith
        _ = (2 : ℝ) ^ ((j + 21) * w.ell + 11) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add,
              show 2 + ((j + 21) * w.ell + 9) = (j + 21) * w.ell + 11 by omega]
    calc (m.n : ℝ) ^ 2 * ((call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U)
        ≤ ((2 : ℝ) ^ wd) ^ 2 * (2 : ℝ) ^ ((j + 21) * w.ell + 11) := by
          have h0 : 0 ≤ (call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U := by
            unfold cutoff; linarith [Nat.cast_nonneg (α := ℝ) call.saddle.N]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn 2) hsum h0 (by positivity)
      _ = (2 : ℝ) ^ (2 * wd + ((j + 21) * w.ell + 11)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm wd 2]
      _ ≤ (2 : ℝ) ^ V := pow_le_pow_right₀ one_le_two (by
          have : 2 * wd + ((j + 21) * w.ell + 11) ≤ v_pass := by unfold v_pass vs vScales; omega
          exact this.trans hv_le_V)
      _ = ((2 ^ V : ℕ) : ℝ) := by push_cast; rfl
  -- Now the 9 `B_log := 100 * C_V * w.smallSum ^ 2` envelope bounds!
  set B_log := 100 * C_V * w.smallSum ^ 2
  have hV_le_B : V ≤ B_log := by
    unfold B_log
    calc V ≤ 1 * (C_V * w.smallSum ^ 2) := by simpa using hV_le_CV
      _ ≤ 100 * (C_V * w.smallSum ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 100 * C_V * w.smallSum ^ 2 := by ring
  have hS2_le_B : w.smallSum ^ 2 ≤ B_log := by
    unfold B_log C_V
    have : 1 ≤ 100 * (4 * (A_s + 1) * (C_K + 4 * e_K + 3000) + 100) := by omega
    exact Nat.le_mul_of_pos_left _ this
  have hcbits : (callPlan call ci.arity).bits ≤ B_log := by
    have hK_le : (I.K : ℝ) ≤ dyadicScale d.R ^ 1 := by
      rw [pow_one, hB_eq_real]
      have hK_nat : I.K ≤ 2 ^ w.ell := (show ci.K ≤ Rpub by omega).trans hR_le_B
      exact_mod_cast hK_nat
    have h1 := sampling_bits call hEnv hk_le_m hK_le
    have hmax : max (j + 20) 1 = j + 20 := by omega
    rw [hmax] at h1
    change (callPlan call ci.arity).bits ≤ (39 * j + (j + 20) + 1023) * scaleBits (Rpub : ℝ) at h1
    rw [← hw.ell_eq] at h1
    have h2 : (39 * j + (j + 20) + 1023) * w.ell ≤ 1100 * w.smallSum ^ 2 := by
      have hj' : 39 * j + (j + 20) + 1023 ≤ 1100 * w.smallSum := by omega
      have he' : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      calc (39 * j + (j + 20) + 1023) * w.ell
          ≤ (1100 * w.smallSum) * w.smallSum := Nat.mul_le_mul hj' he'
        _ = 1100 * w.smallSum ^ 2 := by rw [sq]; ring
    have h3 : 1100 * w.smallSum ^ 2 ≤ B_log := by
      unfold B_log C_V
      exact Nat.mul_le_mul_right _ (by omega)
    exact h1.trans (h2.trans h3)
  have hov_le_ell : cutOverlap (Rpub : ℝ) ≤ 135 * (w.ell + 1) := by
    have := cutOverlap_le_ell (Rpub : ℝ); rw [← hw.ell_eq] at this; exact this
  have hov_B : cutOverlap (Rpub : ℝ) ≤ B_log := by
    have h1 : 135 * (w.ell + 1) ≤ 135 * w.smallSum :=
      Nat.mul_le_mul_left 135 (by unfold WideSeeds.smallSum; omega)
    have h2 : w.smallSum ≤ w.smallSum ^ 2 := by
      calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
        _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
        _ = w.smallSum ^ 2 := (sq _).symm
    have h3 : 135 * w.smallSum ^ 2 ≤ B_log := by
      unfold B_log C_V; exact Nat.mul_le_mul_right _ (by omega)
    exact hov_le_ell.trans (h1.trans ((Nat.mul_le_mul_left 135 h2).trans h3))
  have hlh_B : l.layout.h ≤ B_log := by
    change BlockFlow.Gen.NaturalSampler.height (call.saddle.p + call.saddle.q + call.saddle.p) ≤ B_log
    unfold BlockFlow.Gen.NaturalSampler.height
    have harg : call.saddle.p + call.saddle.q + call.saddle.p ≤ 2 ^ (2 * w.ell + 25) := by
      have hp_eq : call.saddle.p = call.cuts.length + I.J := by have := Setup.card_p call; dsimp only [I]; omega
      have hq_eq : call.saddle.q = 2 * I.m + I.K := by have := Setup.card_q call; dsimp only [I]; omega
      have hc_le : call.cuts.length ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) :=
        (sparse_cuts_card_le call.reply.property).1
      have hov_pow : cutOverlap (Rpub : ℝ) ≤ 2 ^ (w.ell + 10) := by
        have h1 : 135 * (w.ell + 1) ≤ 2 ^ 8 * 2 ^ (w.ell + 1) :=
          Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
        rw [← pow_add] at h1
        exact hov_le_ell.trans (h1.trans (Nat.pow_le_pow_right two_pos (by omega)))
      have hc_pow : call.cuts.length ≤ 2 ^ (2 * w.ell + 10) := by
        calc call.cuts.length ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) := hc_le
          _ ≤ 2 ^ w.ell * 2 ^ (w.ell + 10) := Nat.mul_le_mul (hInm_le_R.trans hR_le_B) hov_pow
          _ = 2 ^ (2 * w.ell + 10) := by rw [← pow_add]; congr 1; omega
      have hR_pow : Rpub ≤ 2 ^ (2 * w.ell + 10) := hR_le_B.trans (Nat.pow_le_pow_right two_pos (by omega))
      have h10 : 10 * 2 ^ (2 * w.ell + 10) ≤ 2 ^ (2 * w.ell + 25) := by
        calc 10 * 2 ^ (2 * w.ell + 10)
            ≤ 2 ^ 15 * 2 ^ (2 * w.ell + 10) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (2 * w.ell + 25) := by rw [← pow_add]; congr 1; omega
      have hK_R : I.K ≤ Rpub := by change ci.K ≤ Rpub; omega
      have hm_R : I.m ≤ Rpub := by change ci.net.m ≤ Rpub; omega
      omega
    have hcl : Nat.clog 2 (call.saddle.p + call.saddle.q + call.saddle.p) ≤ 2 * w.ell + 25 :=
      (Nat.clog_mono_right 2 harg).trans (by rw [Nat.clog_pow _ _ (by norm_num)])
    have h25 : 2 * w.ell + 25 ≤ B_log := by
      have : 2 * w.ell + 25 ≤ 25 * w.smallSum := by unfold WideSeeds.smallSum; omega
      have hsq : w.smallSum ≤ w.smallSum ^ 2 := by
        calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
          _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
          _ = w.smallSum ^ 2 := (sq _).symm
      have : 25 * w.smallSum ^ 2 ≤ B_log := by unfold B_log C_V; exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact hcl.trans h25
  have hlH_B : l.layout.H ≤ B_log := by
    change BlockFlow.Gen.NaturalSampler.height call.saddle.q ≤ B_log
    unfold BlockFlow.Gen.NaturalSampler.height
    exact (Nat.clog_mono_right 2 (by omega : call.saddle.q ≤ call.saddle.p + call.saddle.q + call.saddle.p)).trans hlh_B
  have hQM_B : l.precision.M ≤ (2 : ℝ) ^ B_log := by
    change max (cutoff l.trial.U) (call.saddle.q : ℝ) ≤ (2 : ℝ) ^ B_log
    refine max_le (hcut_le.trans (pow_le_pow_right₀ one_le_two (by omega))) ?_
    have hq_nat : call.saddle.q ≤ 2 ^ (w.ell + 2) := by
      have hq_eq : call.saddle.q = 2 * I.m + I.K := by have := Setup.card_q call; dsimp only [I]; omega
      have hm_R : I.m ≤ Rpub := by change ci.net.m ≤ Rpub; omega
      have hK_R : I.K ≤ Rpub := by change ci.K ≤ Rpub; omega
      rw [pow_add]; norm_num; omega
    have hq_R : (call.saddle.q : ℝ) ≤ (2 : ℝ) ^ (w.ell + 2) := by exact_mod_cast hq_nat
    exact hq_R.trans (pow_le_pow_right₀ one_le_two (by
      have hwl : w.ell ≤ (j + 21) * w.ell := Nat.le_mul_of_pos_left _ (by omega)
      omega))
  have hrate_B : rate l.trial.U (l.trial.s * l.trial.k) ≤ (2 : ℝ) ^ B_log := by
    unfold rate
    have hs_le : l.trial.s ≤ (2 : ℝ) ^ (w.ell + 12) := by
      change 2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1 ≤ _
      have hov_pow : 2 * cutOverlap (Rpub : ℝ) + 1 ≤ 2 ^ (w.ell + 12) := by
        have h1 : 135 * (w.ell + 1) ≤ 2 ^ 8 * 2 ^ (w.ell + 1) :=
          Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
        rw [← pow_add] at h1
        have h2 : 2 * cutOverlap (Rpub : ℝ) + 1 ≤ 2 ^ (w.ell + 11) := by
          rw [show w.ell + 11 = (8 + (w.ell + 1)) + 2 by omega, pow_add]; norm_num; omega
        exact h2.trans (Nat.pow_le_pow_right two_pos (by omega))
      exact_mod_cast hov_pow
    have hk_le : l.trial.k ≤ (2 : ℝ) ^ w.ell := by
      change (ci.arity : ℝ) ≤ _
      have hk_nat : ci.arity ≤ 2 ^ w.ell := (hk_le_m.trans (by change I.m ≤ Rpub; omega)).trans hR_le_B
      exact_mod_cast hk_nat
    have hsk : l.trial.s * l.trial.k ≤ (2 : ℝ) ^ (2 * w.ell + 12) := by
      have hs0 : 0 ≤ l.trial.s := by linarith [l.trial.hs]
      have hk0 : 0 ≤ l.trial.k := by linarith [l.trial.hk]
      calc l.trial.s * l.trial.k ≤ (2 : ℝ) ^ (w.ell + 12) * (2 : ℝ) ^ w.ell :=
            mul_le_mul hs_le hk_le hk0 (by positivity)
        _ = (2 : ℝ) ^ (2 * w.ell + 12) := by rw [← pow_add]; congr 1; ring
    have h200 : 200 * (800 + 300 * (l.trial.s * l.trial.k)) ≤ (2 : ℝ) ^ (2 * w.ell + 30) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * w.ell + 12) := one_le_pow₀ one_le_two
      calc 200 * (800 + 300 * (l.trial.s * l.trial.k))
          ≤ 200 * (800 * (2 : ℝ) ^ (2 * w.ell + 12) + 300 * (2 : ℝ) ^ (2 * w.ell + 12)) := by linarith
        _ = 220000 * (2 : ℝ) ^ (2 * w.ell + 12) := by ring
        _ ≤ (2 : ℝ) ^ 18 * (2 : ℝ) ^ (2 * w.ell + 12) := by
            have : (220000 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (2 : ℝ) ^ (2 * w.ell + 30) := by
            rw [← pow_add, show 18 + (2 * w.ell + 12) = 2 * w.ell + 30 by omega]
    calc 200 * (800 + 300 * (l.trial.s * l.trial.k)) * l.trial.U
        ≤ (2 : ℝ) ^ (2 * w.ell + 30) * (2 : ℝ) ^ ((j + 21) * w.ell) :=
          mul_le_mul h200 hU_le (by linarith) (by positivity)
      _ = (2 : ℝ) ^ ((2 * w.ell + 30) + (j + 21) * w.ell) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ B_log := pow_le_pow_right₀ one_le_two (by
          have h2wl : 2 * w.ell ≤ (j + 21) * w.ell := Nat.mul_le_mul_right _ (by omega)
          have : (2 * w.ell + 30) + (j + 21) * w.ell ≤ 2 * wd := by omega
          have : 2 * wd ≤ V := by
            have : 2 * wd ≤ v_pass := by unfold v_pass vs vScales; omega
            exact this.trans hv_le_V
          omega)
  refine ⟨V, m, hMeets, hm_ctx, hm_n, hm_slot, hhead_eq, hmValid, hreads, hresFine,
    hm_h, hm_al, hm_tail, hm_head, hm_inc, hm_cuts, hsetup_cost,
    hReads_base.2.2.2.2.2.2.2.2.2, hReads_base.2.2.2.2.2.2.2.2.1,
    hV_pos, hV_le_CV, hn_le_V, ?_, ?_, ?_, hsc_fh, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hP_le_V, htab_le_V, hfuelP_le_V, hcw_le_V, hcbits, hlh_B, hlH_B,
    hcut_le.trans (pow_le_pow_right₀ one_le_two (by omega)),
    hprB_le.trans (pow_le_pow_right₀ one_le_two (by omega)),
    hU_le.trans (pow_le_pow_right₀ one_le_two (by omega)),
    hQM_B, hrate_B, hov_B⟩
  · change cfg.stepScales.1.1 = w.unit; rw [hcfg.stepScales]; rfl
  · change cfg.stepScales.1.2.2 = 4 * w.unit; rw [hcfg.stepScales]; rfl
  · change cfg.stepScales.2.1.1 = w.unit; rw [hcfg.stepScales]; rfl
  · change cfg.resScales.2.1.1 ≤ 2 ^ V; rw [hcfg.resScales]; exact hZ_pow_V 7 (by norm_num)
  · change cfg.resScales.2.1.2.1 ≤ 2 ^ V; rw [hcfg.resScales]
    change w.Z ≤ 2 ^ V; simpa using hZ_pow_V 1 (by norm_num)
  · change sWords.n * cfg.resScales.2.1.2.2 ≤ sWords.n * 2 ^ V; rw [hcfg.resScales]
    exact Nat.mul_le_mul_left _ (by change w.Z ≤ 2 ^ V; simpa using hZ_pow_V 1 (by norm_num))
  · change cfg.resScales.2.2.1 = 4 * w.unit; rw [hcfg.resScales]; rfl
  · change cfg.resScales.2.2.2.2 = 4 * w.unit; rw [hcfg.resScales]; rfl
  · change cfg.fineScales.1.1 = w.unit; rw [hcfg.fineScales]; rfl
  · change cfg.fineScales.1.2.2 = 4 * w.unit; rw [hcfg.fineScales]; rfl

/-- Complete proof of `RefineRegion.refine_region` (matching the frozen signature verbatim). -/
theorem refine_region_proof {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) :
    ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
      (R_ref : VerifiedRegion (compiledRefine' E setupBuild))
      (copyCtx : VerifiedRegion (fun x : Setup.FullCtx Store => (x, x)))
      (liftProv : VerifiedRegion
        (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
      (resReg : VerifiedRegion
        (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)))
      (A_setup C_w C_ref e_ref : ℕ),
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
              CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (q.primal S))
                (Tape.Installed.familyCuts (some f))
                (cutQuality d.R a_hier) (cutOverlap d.R) →
              let state := Loop.sourceState base static params w.ell S cfg ci.store
                { c with point := q } xs i
              (Native.Hierarchy.Prepare.invoke (cfg.hierControls, cfg.hierGraph,
                splitNumerators' I.m S cfg.B25 state.1.2.1.1, xs, i)).1.2.1 =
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
                    w.smallSum ^ e_ref := by
  obtain ⟨setupBuild, setupReg, A_s, e_s, hSetup⟩ := Setup.setup_region E
  obtain ⟨paramsReg, A_p, e_p, hParams⟩ := Params.params_region
  obtain ⟨readoutReg, hReadout⟩ := StageRegion.readout_region
  obtain ⟨liftProv, solve, A_g, e_g, A_b, e_b, hsolve, hlift_empty, hlift_gb⟩ :=
    guardEmptyLiftProvider E
  obtain ⟨C_K, e_K, hCK⟩ := callPlan_K_and_fuel_poly
  let resReg : VerifiedRegion (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)) :=
    (Residual.Region.fullRegion E).congr (fun _ => rfl)
  let copyCtx := copyFullCtxRegion copyStore
  let R_ref := compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg
  let A_setup := max (max A_s 1) (A_p + 1)
  let C_w := cwMin A_setup A_p
  let C_V := 4 * (A_s + 1) * (C_K + 4 * e_K + 3000) + 100
  obtain ⟨hCV1, hBundle⟩ := validCall_bundle E setupBuild setupReg A_s e_s hSetup A_p
    (fun x => (hParams x).2) C_K e_K hCK
  obtain ⟨C_ref, e_ref, hCref4, hCore⟩ := refine_cost_core E copyStore setupBuild setupReg A_s e_s
    liftProv solve A_g e_g A_b e_b hsolve hlift_empty hlift_gb paramsReg A_p e_p
    (fun x => (hParams x).1) readoutReg hReadout A_setup C_V hCV1
  refine ⟨setupBuild, R_ref, copyCtx, liftProv, resReg, A_setup, C_w, C_ref, e_ref, ?_⟩
  intro ci hm Rpub hR2 hRdims hRcurv hE a_hier w hw g num _ I d τ S base static params cfg
    C_price c q r xs i hcfg hCpr hStage hleft hLive hTrim f hsg state hcuts_eq T_q hTq
  -- Recover `hnodup` from `Prepare.invoke`!
  have hInR : InRange I d.R (q.primal S) :=
    BlockFlow.Word.trimReady_inRange d τ (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      hleft hLive hTrim
  have hS_ge_B260 : w.B ^ 260 ≤ S := by
    change w.B ^ 260 ≤ ci.net.U * ci.net.U * w.B ^ 260
    have hU1 : 1 ≤ ci.net.U := Nat.succ_le_of_lt (by exact_mod_cast ci.valid.U_pos)
    calc w.B ^ 260 = 1 * w.B ^ 260 := (Nat.one_mul _).symm
      _ ≤ (ci.net.U * ci.net.U) * w.B ^ 260 := Nat.mul_le_mul_right _ (Nat.mul_pos hU1 hU1)
  have hS_pos_call : 0 < S :=
    lt_of_lt_of_le (Nat.pow_pos (by rw [hw.B_eq]; exact Nat.two_pow_pos _)) hS_ge_B260
  have hB25_eq : ((w.B ^ 25 : ℕ) : ℝ) = dyadicScale d.R ^ 25 := by
    push_cast; rw [hw.B_eq]; unfold dyadicScale
    change ((2 ^ w.ell : ℕ) : ℝ) ^ 25 = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 25
    rw [hw.ell_eq]; push_cast; rfl
  have hsplit_eq : splitNumerators' I.m S cfg.B25 state.1.2.1.1 =
      List.ofFn (Native.Hierarchy.numerators d (q.primal S)) := by
    have h1 := splitNumerators_eq_ofFn d (S := S) (B25 := w.B ^ 25) hS_pos_call hB25_eq q
    change splitNumerators' I.m S cfg.B25 (StageWords.encodePoint q).1 = _
    rw [hcfg.B25]; exact h1
  have hhIn_eq : hierInputOf state =
      (cfg.hierControls, cfg.hierGraph, splitNumerators' I.m S cfg.B25 state.1.2.1.1, xs, i) := by
    unfold hierInputOf
    have hm_st : cfg.setupStatic.1.2.1 = I.m := by rw [hcfg.static_dims]
    change (cfg.hierControls, cfg.hierGraph,
      splitNumerators' cfg.setupStatic.1.2.1 S cfg.B25 state.1.2.1.1, xs, i) = _
    rw [hm_st]
  obtain ⟨f', j', _, hf'_inv, hf'_nd, _⟩ := invoke_flag_and_nodup d a_hier (q.primal S) hInR xs i
  have hinv_eq : Native.Hierarchy.Prepare.invoke (hierInputOf state) =
      ((1, Impl.Hierarchy.DriverWords.familyWords f', j'), hierInputOf state) := by
    rw [hhIn_eq, hsplit_eq, hcfg.hierControls, hcfg.hierGraph]
    change Native.Hierarchy.Prepare.invoke
        (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), scaleBits (Rpub : ℝ),
            Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
            2 ^ Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (Native.Hierarchy.numerators d (q.primal S)), xs, i) =
      ((1, Impl.Hierarchy.DriverWords.familyWords f', j'),
        ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), scaleBits (Rpub : ℝ),
            Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
            2 ^ Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (Native.Hierarchy.numerators d (q.primal S)), xs, i) at hf'_inv
    simpa only [hw.ell_eq] using hf'_inv
  have hnodup : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
    have hfeq : Impl.Hierarchy.DriverWords.familyWords f' = Impl.Hierarchy.DriverWords.familyWords f := by
      have h1 : (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.1 =
          Impl.Hierarchy.DriverWords.familyWords f' := by rw [hinv_eq]
      exact h1.symm.trans (hhIn_eq ▸ hcuts_eq)
    intro k
    have hlen : f'.count = f.count := by
      have h1 := congrArg (fun z : Setup.CutWords => z.1.length) hfeq
      have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
        intro b ls; induction ls generalizing b with
        | nil => rfl
        | cons _ _ ih => simp [Segments.endsFrom, ih]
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
  obtain ⟨V, m, hMeets, hm_ctx, hm_n, hm_slot, hhead_eq, hmValid, hreads, hresFine,
    _, _, _, _, _, _, hsetup_cost, halpha_p, hh_p, hV1, hV_le, hn_le, hsc1, hsc2, hsc3, hsc4,
    hr1, hr2, hr3, hr4, hr5, hr6, hf1, hf2, hP_le, htab_le, hfuelP_le, hcw_le,
    hcbits, hlh, hlH, hcut, hprB, hU, hQM, hrate, hov⟩ :=
    hBundle ci hm Rpub hR2 hRdims hRcurv hE a_hier w hw base static params cfg C_price c q r
      xs i f hcfg hCpr hStage hleft hLive hTrim hsg hnodup
  exact hCore ci hm Rpub hR2 hRdims hRcurv hE a_hier C_w w hw base static params cfg C_price
    c q r xs i f hcfg hCpr hleft hLive hTrim hsg (hhIn_eq ▸ hcuts_eq)
    (liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price S hLive hTrim (Tape.Installed.familyCuts (some f)) hsg)
    (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀) V m
    hMeets hm_ctx hm_n hm_slot hhead_eq hmValid hreads hresFine hsetup_cost
    ⟨halpha_p.1, hh_p.1⟩ hV1 hV_le hn_le hsc1 hsc2 hsc3 hsc4 hr1 hr2 hr3 hr4 hr5 hr6 hf1 hf2
    hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut hprB hU hQM hrate hov T_q
    (fun W b hW hb => hTq W b (hW.trans (Nat.mul_le_mul_right _ hCref4))
      (hb.trans (Nat.mul_le_mul_right _ hCref4)))

end BlockFlow.Word.Program.RefineRegion.RefineCost
