import BlockFlow.Word.Program.RefineRegion.Compose
import BlockFlow.Word.Program.RefineRegion.SetupValid
import BlockFlow.Word.Program.RefineRegion.TrialCost
import BlockFlow.Word.Program.RefineRegion.BillBounds
import BlockFlow.Word.Program.RefineRegion.ResBound
import BlockFlow.Word.Program.RefineRegion.HierPoly

/-!
# WP6 helper: core cost bounds for `Trial.trialRegion` and `compiledRefineRegion`

Proves the complete good-call cost and tape-width bounds:
1. `sparse_cuts_card_le` and `point_volume_le`: sparse cut count and `Point.volume` bounds.
2. `trial_width_and_cost`: given `Setup.Meets` + `Residual.Fine` + `ctxLen` on a valid call,
   bounds BOTH `head.width` (for `Replay.lean`'s `tapeNeed`) AND `(Trial.trialRegion ...).plan.cost`
   on ANY tape `(xs, pos)`!
3. `readout_cost_le`: bounds `Readout.work` + `readoutStaticCopy` + extraction words.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.RefineCostCore

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Size BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Trial
open BlockFlow.Word.StageRegion BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.CopyFullCtx
open BlockFlow.Word.Program.RefineRegion.ExtraCfg
open BlockFlow.Word.Program.RefineRegion.Primitives
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.SetupValid
open BlockFlow.Word.Program.RefineRegion.TrialCost
open BlockFlow.Word.Program.RefineRegion.BillBounds
open BlockFlow.Word.Program.RefineRegion.ResBound
open BlockFlow.Word.Program.RefineRegion.HierPoly
open Finset

/-! ## 1. Sparse cut count and `Point.volume` bounds -/

theorem sparse_cuts_card_le {N M : ℕ} {G : Digraph N M} {W : Fin M → ℝ}
    {cuts : List (Finset (Fin N))} {q : ℝ} {overlap : ℕ}
    (hsg : Gen.CutCoords.SparseGuarantee G W cuts q overlap) :
    cuts.length ≤ N * overlap ∧
    (cuts.map Finset.card).sum ≤ N * overlap := by
  have hov : ∀ v : Fin N, (cuts.filter fun C => v ∈ C).length ≤ overlap := fun v => by
    have h := hsg.overlap v
    have heq : (cuts.filter fun C => decide (v ∈ C)).length =
        (Finset.univ.filter fun x : Fin cuts.length => v ∈ cuts.get x).card := by
      have hfl : (cuts.filter fun C => decide (v ∈ C)).length =
          ((List.finRange cuts.length).filter fun x => decide (v ∈ cuts.get x)).length := by
        have hmap : cuts = (List.finRange cuts.length).map cuts.get := by
          apply List.ext_getElem <;> simp
        conv_lhs => rw [hmap]
        rw [List.filter_map, List.length_map]
        rfl
      rw [hfl, ← List.toFinset_card_of_nodup ((List.nodup_finRange cuts.length).filter _)]
      congr 1; ext x; simp [List.get_eq_getElem]
    simpa only [heq] using h
  have hswap : (cuts.map Finset.card).sum =
      ∑ v : Fin N, (cuts.filter fun C => v ∈ C).length := by
    clear hsg hov
    induction cuts with
    | nil => simp
    | cons C Cs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      have hC : C.card = ∑ v : Fin N, if v ∈ C then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp
      rw [hC, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ C <;> simp [hv]; omega
  have hsum_card : (cuts.map Finset.card).sum ≤ N * overlap := by
    rw [hswap]
    calc ∑ v : Fin N, (cuts.filter fun C => v ∈ C).length
        ≤ ∑ _v : Fin N, overlap := Finset.sum_le_sum fun v _ => hov v
      _ = N * overlap := by simp
  have hlen : cuts.length ≤ (cuts.map Finset.card).sum := by
    have hne : ∀ C ∈ cuts, 1 ≤ C.card := fun C hC => Finset.card_pos.mpr (hsg.nonempty C hC)
    clear hsum_card hov hswap hsg
    induction cuts with
    | nil => simp
    | cons C Cs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hne C List.mem_cons_self
      have h2 := ih (fun D hD => hne D (List.mem_cons_of_mem C hD))
      omega
  exact ⟨hlen.trans hsum_card, hsum_card⟩

theorem point_volume_le {I : BlockInstance} {V : Type} {L : ℕ}
    (x : IpmIn V I.n I.m I.J L I.K)
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hinc : ∀ v e, e ∈ x.inc v ↔ x.tail e = v ∨ x.head e = v)
    (hinc_nd : ∀ v, (x.inc v).Nodup)
    (hcuts_nd : ∀ k : Fin L, (x.cuts k).Nodup)
    {overlap : ℕ}
    (hov : ∀ u : Fin (I.n + I.m), (Finset.univ.filter fun k : Fin L => u ∈ x.cuts k).card ≤ overlap) :
    Point.volume x ≤ (2 * I.n + 6 * I.m) * overlap := by
  unfold Point.volume
  have hsum_k : ∀ k : Fin L, ((x.cuts k).map fun u => (vinc x u).length + 2).sum =
      ∑ u ∈ (x.cuts k).toFinset, ((vinc x u).length + 2) := fun k => by
    rw [← List.sum_toFinset _ (hcuts_nd k)]
  simp only [hsum_k]
  have hswap : ∑ k : Fin L, ∑ u ∈ (x.cuts k).toFinset, ((vinc x u).length + 2) =
      ∑ u : Fin (I.n + I.m),
        (Finset.univ.filter fun k : Fin L => u ∈ x.cuts k).card * ((vinc x u).length + 2) := by
    have h1 : ∀ k : Fin L, ∑ u ∈ (x.cuts k).toFinset, ((vinc x u).length + 2) =
        ∑ u : Fin (I.n + I.m), if u ∈ x.cuts k then (vinc x u).length + 2 else 0 := fun k => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hswap]
  have hdeg_sum : ∑ u : Fin (I.n + I.m), ((vinc x u).length + 2) ≤ 2 * I.n + 6 * I.m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_add]
    have hleft : ∑ v : Fin I.n, (vinc x (Fin.castAdd I.m v)).length ≤ 2 * I.m := by
      have hcard : ∀ v : Fin I.n, (vinc x (Fin.castAdd I.m v)).length =
          (Finset.univ.filter fun e : Fin I.m => I.G.tail e = v ∨ I.G.head e = v).card := fun v => by
        have hv : vinc x (Fin.castAdd I.m v) = x.inc v := by
          unfold vinc; exact Fin.addCases_left v
        rw [hv, ← List.toFinset_card_of_nodup (hinc_nd v)]
        congr 1; ext e; simp [hinc, htail, hhead]
      simp only [hcard, Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ e : Fin I.m, ∑ v : Fin I.n, (if I.G.tail e = v ∨ I.G.head e = v then 1 else 0)
          ≤ ∑ _e : Fin I.m, 2 := Finset.sum_le_sum fun e _ => by
            calc ∑ v : Fin I.n, (if I.G.tail e = v ∨ I.G.head e = v then 1 else 0)
                ≤ ∑ v : Fin I.n, ((if I.G.tail e = v then 1 else 0) +
                    (if I.G.head e = v then 1 else 0)) := Finset.sum_le_sum fun v _ => by
                      by_cases h1 : I.G.tail e = v <;> by_cases h2 : I.G.head e = v <;> simp [h1, h2]
              _ = 2 := by simp [Finset.sum_add_distrib]
        _ = 2 * I.m := by simp [mul_comm]
    have hright : ∑ e : Fin I.m, (vinc x (Fin.natAdd I.n e)).length ≤ 2 * I.m := by
      have h1 : ∀ e : Fin I.m, (vinc x (Fin.natAdd I.n e)).length = 1 := fun e => by
        unfold vinc; rw [Fin.addCases_right]; rfl
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    omega
  calc ∑ u : Fin (I.n + I.m),
          (Finset.univ.filter fun k : Fin L => u ∈ x.cuts k).card * ((vinc x u).length + 2)
      ≤ ∑ u : Fin (I.n + I.m), overlap * ((vinc x u).length + 2) :=
        Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hov u)
    _ = overlap * ∑ u : Fin (I.n + I.m), ((vinc x u).length + 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ overlap * (2 * I.n + 6 * I.m) := Nat.mul_le_mul_left _ hdeg_sum
    _ = (2 * I.n + 6 * I.m) * overlap := Nat.mul_comm _ _

/-! ## 2. Clean bound on `Trial.trialRegion` and `head.width` -/

set_option maxHeartbeats 800000 in
/-- Bounds `head.width` AND `(Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost`
on ANY tape `(xs, pos)`, given `Setup.Meets` and `Residual.Fine`. -/
theorem trial_width_and_cost {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store) (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × Selected => (y, Setup.liftProvider E y)))
    (solve : VerifiedRegion (fun y : Store × BlockStep.Packet => (y, BlockStep.answer E y.1 y.2)))
    (A_g e_g A_b e_b : ℕ)
    (hsolve : ∀ (F : Eval.Family) (s : Store) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
      Implements E F s κ W₀ T Hx →
      ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
        (k : ℕ), BlockWidth I k →
      ∀ {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
        (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ), c.saddle.Dom r →
        (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
      ∀ (x : BlockStep.Packet), BlockStep.Gathered c k i order r v x →
        ((src c i order).loads = true → 0 < l →
          ∃ (B : Fin F.K) (hw : F.width B = l),
            BlockStep.Calls (S := Store) (F := F) c k κ W₀ i B
              (order.trans (finCongr hw.symm)) r v x) →
      ∀ w : ℕ, x.Bounded w →
        solve.plan.cost (s, x) ≤ BlockStep.stepWork A_b e_b (T x.width x.bits) x w)
    (hlift_empty : ∀ y : Setup.FullCtx Store × Selected,
      (Segments.slice y.1.1.2.2.2 (BlockStep.blockOf y.2)).length = 0 →
      liftProv.plan.cost y ≤ 20)
    (hlift_gb : ∀ y w, BlockStep.GatherBounded w (Setup.inner y) →
      liftProv.plan.cost y ≤ solve.plan.cost (y.1.1.1, BlockStep.packetAt (Setup.inner y)) +
        A_g * (BlockStep.blockSize (Setup.inner y) + 1) *
          (w + 2 ^ (BlockStep.packetAt (Setup.inner y)).fuelH + 1) ^ e_g + 22) :
    ∃ (C_W e_W C_T e_T : ℕ),
      ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (a_hier A_setup C_w : ℕ) (w : WideSeeds)
        (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
        {num : ci.inst.G.Hub ≃ Fin (collapseGraph
          (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
        (call : Call (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
          (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
        (A_s j_env wData V : ℕ) (sWords : Setup.Words) (head : Trial.Head (Setup.FullCtx Store))
        (m : Mount (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
          (Setup.FullCtx Store) call (ci_blockWidth ci num)),
        let I := ci.inst.joinWith ci.net.startFlow num
        let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
        let l := m.mounted (Residual.residualF E)
        let L_rat := ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)
        let resReg : VerifiedRegion
          (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)) :=
          (Residual.Region.fullRegion E).congr (fun _ => rfl)
        j_env = cutDegree a_hier →
        Setup.Meets call E ci.family ci.store ci.κ ci.W₀ (ci_blockWidth ci num)
          A_s j_env w.kappaBits wData V sWords head →
        m.ctx = head.ctx →
        m.n = sWords.n →
        m.slot = Setup.ascSlot call →
        head = headOf m.ctx l m.slot →
        m.Valid (Residual.residualF E) →
        Reads (Setup.liftProvider E) head m.oracle →
        Residual.Fine call l.trial ci.κ ci.W₀ (Setup.ascSize call) (Setup.ascOrder call)
          m.n m.ctx →
        -- Envelope bounds on `V` and scales in terms of `B_env := C_V * w.smallSum ^ 2`
        ∀ (C_V : ℕ), 1 ≤ C_V →
        1 ≤ V →
        V ≤ C_V * w.smallSum ^ 2 →
        sWords.n ≤ 2 ^ V →
        sWords.ctxScalars.1.1 = w.unit →
        sWords.ctxScalars.1.2.2 = 4 * w.unit →
        sWords.ctxScalars.2.1.1 = w.unit →
        2 ^ sWords.ctxScalars.2.1.2.1 ≤ 200 * w.smallSum →
        sWords.res.1.1 = sWords.n →
        sWords.res.2.1.1 ≤ 2 ^ V →
        sWords.res.2.1.2.1 ≤ 2 ^ V →
        sWords.res.2.1.2.2 ≤ sWords.n * 2 ^ V →
        sWords.res.2.2.1 = 4 * w.unit →
        sWords.res.2.2.2.2 = 4 * w.unit →
        -- Reachable-state magnitude coverage: `StateMagBound` + `cacheWeight_le` fit in `2^V`
        ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ ≤ 2 ^ V →
        2 * m.n * l.table.1 ≤ 2 ^ V →
        head.fuel * (2 * m.n * ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊) ≤ 2 ^ V →
        ⌈(m.n : ℝ) ^ 2 * ((call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U)⌉₊ ≤ 2 ^ V →
        -- `attemptBill_bound` envelope hypotheses at `B_log := 100 * C_V * w.smallSum ^ 2`
        (callPlan call ci.arity).bits ≤ 100 * C_V * w.smallSum ^ 2 →
        l.layout.h ≤ 100 * C_V * w.smallSum ^ 2 →
        l.layout.H ≤ 100 * C_V * w.smallSum ^ 2 →
        cutoff l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
        priceBound l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
        l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
        l.precision.M ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
        rate l.trial.U (l.trial.s * l.trial.k) ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
        cutOverlap (Rpub : ℝ) ≤ 100 * C_V * w.smallSum ^ 2 →
        ∀ (T_q : ℕ),
          (∀ W b, W ≤ 4 * w.smallSum → b ≤ 4 * w.smallSum → ci.queryWork W b ≤ T_q) →
          head.width ≤ C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W ∧
          ∀ (pos : ℕ) (xs : List ℕ),
            (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
                ((head, 2 * w.reps, head.width), (pos, xs)) ≤
              C_T * C_V ^ (max e_b e_g + 10) * (w.reps + 1) *
                (copyStore.plan.cost ci.store +
                  (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) +
                    I.K * (1 + T_q) + 1) * L_rat + 1) *
                w.smallSum ^ e_T := by
  obtain ⟨C_K, e_K, hCK⟩ := callPlan_K_and_fuel_poly
  let e_max := max e_b e_g
  -- Choose clean universal constants depending ONLY on `A_g, e_g, A_b, e_b, C_K, e_K`!
  let C_W : ℕ := 200 * (C_K + 1) * 400 ^ e_K
  let e_W : ℕ := e_K + 2
  let C_A : ℕ := (A_b * 200000 * 5 ^ e_b + 8 * A_g + 100) * 900 ^ (e_max + 4)
  let C_T : ℕ := 10 ^ 16 * (C_A + 1) * (C_K + 1) * 400 ^ e_K
  let e_T : ℕ := 2 * e_max + e_K + 16
  refine ⟨C_W, e_W, C_T, e_T, ?_⟩
  intro ci hm Rpub hR2 hRdims hRcurv hE a_hier A_setup C_w w hw num call
    A_s j_env wData V sWords head m
  intro I d l L_rat resReg hj_env hMeets hm_ctx hm_n hm_slot hhead hvalid hreads hresFine
    C_V hCV1 hV1 hV_le hn_le hsc_bits hsc_width hsc_B hsc_fh hres_n hres_M hres_T hres_V
    hres_b hres_w hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut hprB hU hQM hrate hov
    T_q hTq
  have hk1 : 1 ≤ ci.arity := (ci_blockWidth ci num).1
  have hasc_le : ∀ i : Fin call.saddle.q, Setup.ascSize call i ≤ ci.arity := fun i => by
    have h1 := Refine.system_blockDim_with call.s.y call.s.st call.hyp call.active.ipm.1.tau_pos.le
      (ci_blockWidth ci num) i
    simpa only [Setup.ascSize, Fiber, SaddleSystem.blockDim, Fintype.card_subtype, Call.saddle] using h1
  have hS_pos : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hI_J : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hI_m1 : 1 ≤ I.m := hm
  have ha_le_S : a_hier ≤ w.smallSum := by
    have h1 := hw.unit_ge
    have h2 : cutDegree a_hier + 1 ≤ w.unit := by
      calc cutDegree a_hier + 1 ≤ (cutDegree a_hier + 1) * 1 := by omega
        _ ≤ (cutDegree a_hier + 1) *
            (C_w * (cutDegree a_hier + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
              w.ell + w.kappaBits + ci.W₀ + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ w.unit := h1
    have h3 : a_hier ≤ cutDegree a_hier := by unfold cutDegree; omega
    unfold WideSeeds.smallSum; omega
  have hell_eq : scaleBits d.R = w.ell := hw.ell_eq.symm
  have hell_le_S : scaleBits d.R ≤ w.smallSum := by
    rw [hell_eq]; unfold WideSeeds.smallSum; omega
  have hLrat_spec := ratio_L_sqrtEps_le ci hm Rpub hR2 hRdims hRcurv num
  have hLrat_ge1 : 1 ≤ L_rat := Nat.mul_pos hLrat_spec.2 (Nat.succ_pos _)
  have hK_fuel := hCK d a_hier ci.arity hk1 call L_rat hLrat_spec.1
  have hea_le : scaleBits d.R + a_hier + 1 ≤ 3 * w.smallSum := by omega
  have hea_pow : (scaleBits d.R + a_hier + 1) ^ e_K ≤ 400 ^ e_K * w.smallSum ^ e_K := by
    calc (scaleBits d.R + a_hier + 1) ^ e_K
        ≤ (400 * w.smallSum) ^ e_K := Nat.pow_le_pow_left (by omega) e_K
      _ = 400 ^ e_K * w.smallSum ^ e_K := mul_pow _ _ _
  -- `B_log := 100 * C_V * w.smallSum ^ 2`
  set B_log : ℕ := 100 * C_V * w.smallSum ^ 2
  have hB1 : 1 ≤ B_log :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hCV1) (Nat.one_le_pow 2 _ hS_pos)
  have hV_le_B : V ≤ B_log := by
    calc V ≤ 1 * (C_V * w.smallSum ^ 2) := by simpa using hV_le
      _ ≤ 100 * (C_V * w.smallSum ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = B_log := by unfold B_log; ring
  have h14V_le_B : 14 * V ≤ B_log := by
    calc 14 * V ≤ 14 * (C_V * w.smallSum ^ 2) := Nat.mul_le_mul_left 14 hV_le
      _ ≤ 100 * (C_V * w.smallSum ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = B_log := by unfold B_log; ring
  -- Part 1: `head.width` bound!
  have hwidth_eq : head.width = (callPlan call ci.arity).K * 2 * (callPlan call ci.arity).bits := by
    rw [hhead]; rfl
  have hwidth_bound : head.width ≤ C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W := by
    rw [hwidth_eq]
    have h1 : (callPlan call ci.arity).K ≤
        C_K * (I.n + I.m) * ci.arity * L_rat * (400 ^ e_K * w.smallSum ^ e_K) :=
      hK_fuel.1.trans (Nat.mul_le_mul_left _ hea_pow)
    calc (callPlan call ci.arity).K * 2 * (callPlan call ci.arity).bits
        = 2 * ((callPlan call ci.arity).K * (callPlan call ci.arity).bits) := by ring
      _ ≤ 2 * ((C_K * (I.n + I.m) * ci.arity * L_rat * (400 ^ e_K * w.smallSum ^ e_K)) *
            (100 * C_V * w.smallSum ^ 2)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 hcbits)
      _ = (200 * C_K * 400 ^ e_K) * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ (e_K + 2) := by
          rw [pow_add]; ring
      _ ≤ C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W := by
          have hCW : 200 * C_K * 400 ^ e_K ≤ C_W := by
            unfold C_W
            calc 200 * C_K * 400 ^ e_K = 200 * 400 ^ e_K * C_K := by ring
              _ ≤ 200 * 400 ^ e_K * (C_K + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
              _ = 200 * (C_K + 1) * 400 ^ e_K := by ring
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCW))))
  refine ⟨hwidth_bound, fun pos xs => ?_⟩
  -- Part 2: `(Trial.trialRegion ...).plan.cost` bound!
  -- Extract `Setup.Meets` fields cleanly (D82: includes segment lengths)
  have hctx_store : head.ctx.1.1 = ci.store := hMeets.1
  have hctx_res : head.ctx.2 = sWords.res := hMeets.2.1
  have hctxLen : head.ctx.1.2.2.2.1.length ≤ call.saddle.q ∧ head.ctx.1.2.2.2.2.length ≤ call.saddle.N :=
    ⟨hMeets.2.2.1.le, hMeets.2.2.2.1.le⟩
  have hctx_good : CtxGood call ci.arity ci.family ci.κ ci.W₀
      (Setup.ascSize call) (Setup.ascOrder call) sWords.n head.ctx.1 := hMeets.2.2.2.2.1
  have hctx_rows : CtxRows call ci.family (Setup.ascSize call) (Setup.ascOrder call) head.ctx.1 :=
    hMeets.2.2.2.2.2.1
  have hctx_sc : head.ctx.1.2.1 = sWords.ctxScalars := hMeets.2.2.2.2.2.2.1
  have hctx_small : WordsSmall call.saddle.q V head.ctx.1 := hMeets.2.2.2.2.2.2.2.2.1
  have hctx_gb := hMeets.2.2.2.2.2.2.2.2.2.1
  -- Saddle dimension identities
  have hN_eq : call.saddle.N = 2 * I.m + I.J := by
    have h := Setup.card_N call; dsimp only [I]; omega
  have hp_eq : call.saddle.p = call.cuts.length + I.J := by
    have h := Setup.card_p call; dsimp only [I]; omega
  have hq_eq : call.saddle.q = 2 * I.m + I.K := by
    have h := Setup.card_q call; dsimp only [I]; omega
  have hcuts_le : call.cuts.length ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) :=
    (sparse_cuts_card_le call.reply.property).1
  have hN_le : call.saddle.N ≤ 3 * I.m := by omega
  have hq_le : call.saddle.q ≤ 2 * I.m + I.K := by omega
  have hp_le : call.saddle.p ≤ (I.n + I.m) * B_log + I.m := by
    have : call.cuts.length ≤ (I.n + I.m) * B_log :=
      hcuts_le.trans (Nat.mul_le_mul_left _ hov)
    omega
  -- `S_env := 300 * C_V * w.smallSum ^ 2` (upper bound on `V`, `w.unit`, `2^fuelH`, `clog 2 (k+3)`)
  set S_env : ℕ := 300 * C_V * w.smallSum ^ 2
  have hB_le_S : 3 * B_log = S_env := by unfold B_log S_env; ring
  have hS_env1 : 1 ≤ S_env := by omega
  have hV_Senv : V ≤ S_env := by omega
  have hunit_Senv : w.unit ≤ S_env := by
    have h1 : w.unit ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
    have h2 : w.smallSum ≤ w.smallSum ^ 2 := by
      calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
        _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
        _ = w.smallSum ^ 2 := (sq _).symm
    calc w.unit ≤ 1 * 1 * w.smallSum ^ 2 := by simpa using h1.trans h2
      _ ≤ 300 * C_V * w.smallSum ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hCV1)
  have hfh_Senv : 2 ^ sWords.ctxScalars.2.1.2.1 ≤ S_env := by
    have h2 : w.smallSum ≤ w.smallSum ^ 2 := by
      calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
        _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
        _ = w.smallSum ^ 2 := (sq _).symm
    calc 2 ^ sWords.ctxScalars.2.1.2.1
        ≤ 200 * w.smallSum := hsc_fh
      _ ≤ 200 * 1 * w.smallSum ^ 2 := by simpa using Nat.mul_le_mul_left 200 h2
      _ ≤ 300 * C_V * w.smallSum ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hCV1)
  have hlogk_Senv : Nat.clog 2 (ci.arity + 3) ≤ S_env := by
    have hk_le_m : ci.arity ≤ I.m := ci_arity_le_m ci hm num
    have hm_le_R : I.m ≤ Rpub := by change ci.net.m ≤ Rpub; omega
    have hR_le_B : Rpub ≤ 2 ^ w.ell := by
      have h1 : (Rpub : ℝ) ≤ dyadicScale (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
      unfold dyadicScale at h1
      rw [← hw.ell_eq] at h1
      exact_mod_cast h1
    have hle_pow : ci.arity + 3 ≤ 2 ^ (w.ell + 3) := by
      have h1 : 1 ≤ 2 ^ w.ell := Nat.one_le_two_pow
      rw [pow_add]; norm_num; omega
    have hcl : Nat.clog 2 (ci.arity + 3) ≤ w.ell + 3 :=
      (Nat.clog_mono_right 2 hle_pow).trans (by rw [Nat.clog_pow _ _ (by norm_num)])
    have hell_S : w.ell + 3 ≤ 4 * w.smallSum := by unfold WideSeeds.smallSum; omega
    have hS_sq : w.smallSum ≤ w.smallSum ^ 2 := by
      calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
        _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
        _ = w.smallSum ^ 2 := (sq _).symm
    have h4S_Senv : 4 * w.smallSum ≤ S_env := by
      calc 4 * w.smallSum ≤ 4 * 1 * w.smallSum ^ 2 := by simpa using Nat.mul_le_mul_left 4 hS_sq
        _ ≤ 300 * C_V * w.smallSum ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) hCV1)
    omega
  -- Bound `A` on reachable live states for `liftProv`
  set A_val : ℕ :=
    (A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * S_env ^ (e_b + 3)) +
    8 * A_g * (ci.arity + 1) * (3 * S_env) ^ (e_g + 1) + 22
  have hA : ∀ z, Valid l.precision m.n l.layout (CacheRep l.precision m.n) z →
      z.1.2.2 < l.layout.stop →
      StateMagBound m.n l.table.1 head.fuel ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ 0 z →
      ∀ i : Fin call.saddle.q, ∀ fuel,
        liftProv.plan.cost (m.ctx, selectedAt head.fixed z i.val fuel) ≤ A_val := by
    intro z hval hstop hsb i fuel
    have hblk_eq : BlockStep.blockOf (selectedAt head.fixed z i.val fuel) = i.val := by
      unfold BlockStep.blockOf selectedAt
      exact Nat.add_sub_cancel_left _ _
    have hslice_len : (Segments.slice m.ctx.1.2.2.2 i.val).length = Setup.ascSize call i := by
      rw [hm_ctx]; exact hctx_rows.count i
    by_cases hempty : Setup.ascSize call i = 0
    · have h0 : (Segments.slice (m.ctx, selectedAt head.fixed z i.val fuel).1.1.2.2.2
          (BlockStep.blockOf (selectedAt head.fixed z i.val fuel))).length = 0 := by
        rw [hblk_eq, hslice_len, hempty]
      exact (hlift_empty _ h0).trans (by omega)
    · have hsize_pos : 0 < Setup.ascSize call i := Nat.pos_of_ne_zero hempty
      have hha : Config l.precision m.n l.layout := Setup.config_with l.sample l.words
      have hlive_sum : (∑ e, |(observe call.saddle m.n z).1 e|) +
          ∑ j, |(observe call.saddle m.n z).2 j| < cutoff (initialBound call) :=
        lt_of_not_ge fun hge => (not_le.mpr hstop) ((hha.stopped hval.1.1).mpr hge)
      have hlive_st : LiveState call sWords.n z := by
        rw [← hm_n]
        refine ⟨hval.1.1.toBuffers, ⟨hval.1.2.dot, fun j => ?_⟩, hval.2, hlive_sum⟩
        refine (hval.1.2.weight j).trans (Finset.sum_congr rfl fun b _ => ?_)
        rw [Words.Sampler.blockGridMass_scaled call.saddle hha.positive]
        rfl
      have hprim_V : ∀ p ∈ z.1.1, magnitude p ≤ 2 ^ V := fun p hp =>
        (hsb.1 p hp).trans hP_le
      have hcol_V : ∀ a ∈ z.1.2.1, magnitude a.1 ≤ 2 ^ V ∧ magnitude a.2.1 ≤ 2 ^ V ∧ a.2.2 ≤ 2 ^ V := by
        intro a ha
        have hcw := cacheWeight_le hha hval hstop a ha
        have h1 := hsb.2 a ha
        refine ⟨h1.1.trans htab_le, ?_, hcw.trans hcw_le⟩
        have hsub : head.fuel - 0 = head.fuel := Nat.sub_zero _
        rw [hsub] at h1
        exact h1.2.trans hfuelP_le
      have hgb := hctx_gb z hlive_st i fuel hprim_V hcol_V
      have hgb' : BlockStep.GatherBounded V (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel)) := by
        rw [hm_ctx]; exact hgb
      have hlift_le := hlift_gb (m.ctx, selectedAt head.fixed z i.val fuel) V hgb'
      -- Now bound `solve.plan.cost` via `hsolve` and `CtxGood.packet`!
      set pkt := BlockStep.packetAt (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel))
      have hfix : (selectedAt head.fixed z i.val fuel).2 =
          staticOf call sWords.n (slotsBy call.saddle (Setup.ascSize call) (Setup.ascOrder call))
            (offsetWords m.words.primal) := by
        unfold selectedAt
        rw [hhead, hm_slot, ← hm_n]
        rfl
      have hpkt_eq : pkt = BlockStep.gather head.ctx.1.2
          (staticOf call sWords.n (slotsBy call.saddle (Setup.ascSize call) (Setup.ascOrder call))
            (offsetWords m.words.primal)) z i.val := by
        unfold pkt BlockStep.packetAt Setup.inner
        rw [hm_ctx, hblk_eq, hfix]
        rfl
      have hgood_pkt := hctx_good.packet (offsetWords m.words.primal) z hlive_st i hsize_pos
      have hstore_eq : m.ctx.1.1 = ci.store := hm_ctx ▸ hctx_store
      have hsolve_le : solve.plan.cost (m.ctx.1.1, pkt) ≤
          BlockStep.stepWork A_b e_b (ci.queryWork pkt.width pkt.bits) pkt V := by
        rw [hstore_eq, hpkt_eq]
        exact hsolve ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp hE call ci.arity
          (ci_blockWidth ci num) i (Setup.ascOrder call i)
          (observe call.saddle sWords.n z).1 (observe call.saddle sWords.n z).2
          hlive_st.dom hlive_st.norm _ hgood_pkt.1 hgood_pkt.2.2 V (hpkt_eq ▸ hgb'.packet)
      -- Check `pkt.size ≤ ci.arity`, `pkt.width = 4 * w.unit`, `pkt.bits = w.unit`, `pkt.B = w.unit`, `pkt.fuelH`
      have hpkt_size : pkt.size ≤ ci.arity := by
        have hlen : pkt.size = (Segments.slice m.ctx.1.2.2.2 i.val).length := by
          unfold pkt BlockStep.packetAt Setup.inner BlockStep.gather BlockStep.Packet.size
          rw [hblk_eq]; simp
        rw [hlen, hslice_len]
        exact hasc_le i
      have hpkt_bits : pkt.bits = w.unit := by
        unfold pkt BlockStep.packetAt Setup.inner BlockStep.gather BlockStep.Packet.bits
        rw [hm_ctx, hctx_sc, hsc_bits]
      have hpkt_width : pkt.width = 4 * w.unit := by
        unfold pkt BlockStep.packetAt Setup.inner BlockStep.gather BlockStep.Packet.width
        rw [hm_ctx, hctx_sc, hsc_width]
      have hpkt_B : pkt.B = w.unit := by
        unfold pkt BlockStep.packetAt Setup.inner BlockStep.gather BlockStep.Packet.B
        rw [hm_ctx, hctx_sc, hsc_B]
      have hpkt_fh : pkt.fuelH = sWords.ctxScalars.2.1.2.1 := by
        unfold pkt BlockStep.packetAt Setup.inner BlockStep.gather BlockStep.Packet.fuelH
        rw [hm_ctx, hctx_sc]
      have hTq_pkt : ci.queryWork pkt.width pkt.bits ≤ T_q := by
        rw [hpkt_width, hpkt_bits]
        refine hTq (4 * w.unit) w.unit ?_ ?_
        · unfold WideSeeds.smallSum; omega
        · unfold WideSeeds.smallSum; omega
      have hsw_le : BlockStep.stepWork A_b e_b (ci.queryWork pkt.width pkt.bits) pkt V ≤
          BlockStep.stepWork A_b e_b T_q pkt V := by
        unfold BlockStep.stepWork
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.add_le_add_left hTq_pkt _) 1))
      have hsw_poly : BlockStep.stepWork A_b e_b T_q pkt V ≤
          A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * S_env ^ (e_b + 3) :=
        stepWork_poly A_b e_b T_q ci.arity w.unit V S_env pkt hk1 hS_env1 hpkt_size
          (hpkt_B ▸ le_rfl) hunit_Senv (hpkt_fh ▸ hfh_Senv) hV_Senv hlogk_Senv
      have hblk_sz : BlockStep.blockSize (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel)) + 1 ≤
          8 * (ci.arity + 1) * S_env := by
        unfold BlockStep.blockSize Setup.inner
        dsimp only
        rw [hblk_eq, hslice_len, hfix, BlockStep.Sizes.columnsAt_static]
        have hcol_len : (Incident.columns call.saddle sWords.n i
            (slotsBy call.saddle (Setup.ascSize call) (Setup.ascOrder call) i)).length ≤
            ci.arity * (2 * cutOverlap (Rpub : ℝ) + 1) := by
          have hsup : (Incident.columns call.saddle sWords.n i
              (slotsBy call.saddle (Setup.ascSize call) (Setup.ascOrder call) i)).length =
              (Finset.univ.filter fun j : Fin call.saddle.p => call.saddle.mBlock i j ≠ 0).card := by
            simp only [Incident.columns, Incident.support, List.length_map]
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext j; simp
          rw [hsup]
          exact Refine.system_block_support_with call.s.y call.s.st call.hyp
            call.active.ipm.1.tau_pos.le (ci_blockWidth ci num) call.reply.property.overlap i
        have hcol_sum : ((Incident.columns call.saddle sWords.n i
            (slotsBy call.saddle (Setup.ascSize call) (Setup.ascOrder call) i)).map
              fun col => col.2.2.length).sum ≤
            ci.arity * (2 * cutOverlap (Rpub : ℝ) + 1) := by
          have hnd_sup : (Incident.support call.saddle i).Nodup := (List.nodup_finRange _).filter _
          simp only [Incident.columns, Incident.column, List.map_map, Function.comp_def, List.length_map]
          rw [← List.sum_toFinset _ hnd_sup]
          have hlen : ∀ j : Fin call.saddle.p, (Incident.rowSupport call.saddle i j).length =
              (Finset.univ.filter fun u : Fin call.saddle.N =>
                call.saddle.blk u = i ∧ call.saddle.M u j ≠ 0).card := fun j => by
            unfold Incident.rowSupport
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext u; simp
          simp only [hlen]
          have hrow_le : ∀ u : Fin call.saddle.N,
              (Finset.univ.filter fun j : Fin call.saddle.p => call.saddle.M u j ≠ 0).card ≤
              2 * cutOverlap (Rpub : ℝ) + 1 :=
            BlockFlow.Ipm.Saddle.system_rowSupport_with call.reply.property.overlap
          calc ∑ j ∈ (Incident.support call.saddle i).toFinset,
                  (Finset.univ.filter fun u : Fin call.saddle.N =>
                    call.saddle.blk u = i ∧ call.saddle.M u j ≠ 0).card
              ≤ ∑ j : Fin call.saddle.p,
                  (Finset.univ.filter fun u : Fin call.saddle.N =>
                    call.saddle.blk u = i ∧ call.saddle.M u j ≠ 0).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = ∑ u with call.saddle.blk u = i,
                  (Finset.univ.filter fun j : Fin call.saddle.p => call.saddle.M u j ≠ 0).card := by
                simp only [Finset.card_filter]
                rw [Finset.sum_comm, Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hbi : call.saddle.blk u = i <;> simp [hbi]
            _ ≤ ∑ _u with call.saddle.blk _u = i, (2 * cutOverlap (Rpub : ℝ) + 1) :=
                Finset.sum_le_sum fun u _ => hrow_le u
            _ = Setup.ascSize call i * (2 * cutOverlap (Rpub : ℝ) + 1) := by
                simp [Setup.ascSize, Fiber, Fintype.card_subtype]
            _ ≤ ci.arity * (2 * cutOverlap (Rpub : ℝ) + 1) :=
                Nat.mul_le_mul_right _ (hasc_le i)
        have hov_S : 2 * cutOverlap (Rpub : ℝ) + 1 ≤ S_env := by omega
        have hka_S : ci.arity * (2 * cutOverlap (Rpub : ℝ) + 1) ≤ (ci.arity + 1) * S_env :=
          Nat.mul_le_mul (Nat.le_succ _) hov_S
        have hasc_S : Setup.ascSize call i + 1 ≤ (ci.arity + 1) * S_env :=
          (Nat.add_le_add_right (hasc_le i) 1).trans (Nat.le_mul_of_pos_right _ hS_env1)
        have h8eq : 8 * (ci.arity + 1) * S_env = 8 * ((ci.arity + 1) * S_env) := by ring
        omega
      have hgap : A_g * (BlockStep.blockSize (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel)) + 1) *
          (V + 2 ^ pkt.fuelH + 1) ^ e_g ≤ 8 * A_g * (ci.arity + 1) * (3 * S_env) ^ (e_g + 1) := by
        have hbase : V + 2 ^ pkt.fuelH + 1 ≤ 3 * S_env := by rw [hpkt_fh]; omega
        calc A_g * (BlockStep.blockSize (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel)) + 1) *
              (V + 2 ^ pkt.fuelH + 1) ^ e_g
            ≤ A_g * (8 * (ci.arity + 1) * S_env) * (3 * S_env) ^ e_g :=
              Nat.mul_le_mul (Nat.mul_le_mul_left A_g hblk_sz) (Nat.pow_le_pow_left hbase e_g)
          _ ≤ A_g * (8 * (ci.arity + 1) * (3 * S_env)) * (3 * S_env) ^ e_g :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A_g
                (Nat.mul_le_mul_left _ (by omega)))
          _ = 8 * A_g * (ci.arity + 1) * ((3 * S_env) ^ e_g * (3 * S_env)) := by ring
          _ = 8 * A_g * (ci.arity + 1) * (3 * S_env) ^ (e_g + 1) := by rw [← pow_succ]
      have hsolve_poly : solve.plan.cost (m.ctx.1.1, pkt) ≤
          A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * S_env ^ (e_b + 3) :=
        (hsolve_le.trans hsw_le).trans hsw_poly
      calc liftProv.plan.cost (m.ctx, selectedAt head.fixed z i.val fuel)
          ≤ solve.plan.cost (m.ctx.1.1, pkt) +
              A_g * (BlockStep.blockSize (Setup.inner (m.ctx, selectedAt head.fixed z i.val fuel)) + 1) *
                (V + 2 ^ pkt.fuelH + 1) ^ e_g + 22 := hlift_le
        _ ≤ A_val := by
            unfold A_val
            exact Nat.add_le_add_right (Nat.add_le_add hsolve_poly hgap) 22
  -- Bound `R` on reachable live states for `resReg = (Residual.Region.fullRegion E).congr _`
  set R_val : ℕ :=
    call.saddle.q * T_q + 100 * (call.saddle.N + call.saddle.q + call.saddle.N + 1) * (V + 1)
  have hF : ∀ z, Valid l.precision m.n l.layout (CacheRep l.precision m.n) z →
      z.1.2.2 < l.layout.stop →
      StateMagBound m.n l.table.1 head.fuel ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ 0 z →
      resReg.plan.cost (m.ctx, z) ≤ R_val := by
    intro z hval hstop hsb
    have hha : Config l.precision m.n l.layout := Setup.config_with l.sample l.words
    have hlive : Words.Runtime.Live call.saddle m.n l.layout z := ⟨hval.2, hstop⟩
    have hprim_V : ∀ p ∈ z.1.1, magnitude p ≤ 2 ^ V := fun p hp =>
      (hsb.1 p hp).trans hP_le
    have hfull := Residual.Region.fullRegion_cost E (m.ctx, z) V
      (by rw [hm_ctx, hctx_res, hres_n]; exact hn_le)
      (by rw [hm_ctx, hctx_res]; exact hres_M)
      (by rw [hm_ctx, hctx_res]; exact hres_T)
      (by rw [hm_ctx]; exact hctx_small.ratios _ (by simp))
      (fun mem hmem => by rw [hm_ctx] at hmem; exact (hctx_small.members mem hmem).1)
      hprim_V
    have hq_len : m.ctx.1.2.2.1.length = call.saddle.q := by rw [hm_ctx]; exact hctx_rows.blocks
    have hz_len : z.1.1.length = call.saddle.N := hval.1.1.primals
    have hcalls_sum : ∑ i ∈ Finset.range m.ctx.1.2.2.1.length, Residual.callCost E (m.ctx, z) i ≤
        call.saddle.q * T_q := by
      rw [hq_len, ← Fin.sum_univ_eq_sum_range]
      calc ∑ i : Fin call.saddle.q, Residual.callCost E (m.ctx, z) i.val
          ≤ ∑ _i : Fin call.saddle.q, T_q := Finset.sum_le_sum fun i _ => by
            have hc := (Residual.call_cost call hE (hm_ctx ▸ hctx_store) (hm_ctx ▸ hctx_rows)
              hresFine hha z hval.1 hlive i).1
            have hTq_res : ci.queryWork (Residual.Words3.width m.ctx.2) (Residual.Words3.bits m.ctx.2) ≤ T_q := by
              have hw_eq : Residual.Words3.width m.ctx.2 = 4 * w.unit := by
                unfold Residual.Words3.width; rw [hm_ctx, hctx_res]; exact hres_w
              have hb_eq : Residual.Words3.bits m.ctx.2 = 4 * w.unit := by
                unfold Residual.Words3.bits; rw [hm_ctx, hctx_res]; exact hres_b
              rw [hw_eq, hb_eq]
              exact hTq _ _ (by unfold WideSeeds.smallSum; omega) (by unfold WideSeeds.smallSum; omega)
            exact hc.trans hTq_res
        _ = call.saddle.q * T_q := by simp
    have hrows_sum : ∑ i ∈ Finset.range m.ctx.1.2.2.1.length, (Residual.rowsAt m.ctx i).length =
        call.saddle.N := by
      rw [hq_len, ← Fin.sum_univ_eq_sum_range]
      have hcnt : ∀ i : Fin call.saddle.q, (Residual.rowsAt m.ctx i.val).length =
          (Finset.univ.filter fun u : Fin call.saddle.N => call.saddle.blk u = i).card := fun i => by
        rw [show (Residual.rowsAt m.ctx i.val).length = Setup.ascSize call i from by
          rw [hm_ctx]; exact hctx_rows.count i]
        unfold Setup.ascSize Fiber
        rw [Fintype.card_subtype]
      simp only [hcnt]
      exact (Finset.card_eq_sum_card_fiberwise (f := call.saddle.blk) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)
    change (Residual.Region.fullRegion E).plan.cost (m.ctx, z) ≤ _
    refine hfull.trans ?_
    change ∑ i ∈ Finset.range m.ctx.1.2.2.1.length, Residual.callCost E (m.ctx, z) i +
        100 * (z.1.1.length + m.ctx.1.2.2.1.length +
          ∑ i ∈ Finset.range m.ctx.1.2.2.1.length, (Residual.rowsAt m.ctx i).length + 1) * (V + 1) ^ 1 ≤ _
    rw [hz_len, hrows_sum, pow_one]
    have hq' : 100 * (call.saddle.N + m.ctx.1.2.2.1.length + call.saddle.N + 1) * (V + 1) =
        100 * (call.saddle.N + call.saddle.q + call.saddle.N + 1) * (V + 1) := by rw [hq_len]
    rw [hq']
    exact Nat.add_le_add_right hcalls_sum _
  -- Bound `M = 2 ^ (14 * V)` on live states via `ResBound.residualF_value_bound`!
  set M_val : ℝ := (2 : ℝ) ^ (14 * V)
  have hM : ∀ z, Valid l.precision m.n l.layout (CacheRep l.precision m.n) z →
      z.1.2.2 < l.layout.stop → ∀ e : Fin call.saddle.N,
        |FixedGrid.value m.n (Storage.read (Residual.residualF E (m.ctx, z)) e.val)| ≤ M_val := by
    intro z hval hstop e
    have hha : Config l.precision m.n l.layout := Setup.config_with l.sample l.words
    exact residualF_value_bound call hE (hm_ctx ▸ hctx_store) (hm_ctx ▸ hctx_rows)
      (hm_ctx ▸ hctx_small) hresFine hha hV1 (hm_n ▸ hn_le)
      (by rw [hm_ctx, hctx_res]; exact hres_M)
      (by rw [hm_ctx, hctx_res, hm_n]; exact hres_V)
      z hval.1 ⟨hval.2, hstop⟩ e
  -- Apply `trialRegion_cost_any_tape` + `headCopy_cost_le` + `attempt_cost_reachable`!
  have hctx_copy_le : (copyFullCtxRegion copyStore).plan.cost head.ctx ≤
      copyStore.plan.cost ci.store + 200 * (call.saddle.q + call.saddle.q + call.saddle.N + 1) := by
    have h1 := copyFullCtxRegion_cost copyStore head.ctx
    rw [hctx_store, hctx_rows.blocks] at h1
    have := hctxLen.1; have := hctxLen.2
    omega
  have hhead_copy : (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head ≤
      copyStore.plan.cost ci.store +
        200 * (call.saddle.q + call.saddle.q + call.saddle.N + 1) +
        3 * (7 * call.saddle.p + 4 * call.saddle.q + 3 * call.saddle.N +
          10 * (call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1))) + 210 := by
    rw [hhead]
    have h1 := headCopy_cost_le copyStore call m.ctx l m.slot
    change (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost (headOf m.ctx l m.slot) ≤ _ at h1
    rw [hm_ctx, hctx_store, hctx_rows.blocks] at h1
    have heq_h : headOf head.ctx l m.slot = headOf m.ctx l m.slot := by rw [hm_ctx]
    rw [heq_h] at h1
    have := hctxLen.1; have := hctxLen.2
    omega
  have htape :
      (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
          ((head, 2 * w.reps, head.width), (pos, xs)) ≤
        (2 * w.reps + 1) *
          ((HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head +
            (5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000) +
            6 * head.width + 200) + 1000 := by
    have h1 := attempt_cost_reachable liftProv resReg call (ci_blockWidth ci num)
      m.ctx m.n m.enough m.response m.approximate m.words m.slot m.oracle
      hvalid.ready (hhead ▸ hreads) hvalid.bounded A_val R_val M_val
      (hhead ▸ hA) (hhead ▸ hF) hM
    have h2 := trialRegion_cost_any_tape (copyFullCtxRegion copyStore) liftProv resReg
      (headOf m.ctx l m.slot) w.reps pos xs
      (5000 * Trial.attemptBill l (headOf m.ctx l m.slot).fixed A_val R_val M_val + 5000)
      (fun gs => h1 gs)
    rw [← hhead] at h2
    refine h2.trans ?_
    change 2 * w.reps *
          ((HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head +
            (3 * head.width + 12 + (5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000))) +
        3 * (2 * w.reps * head.width) + 16 ≤ _
    set H_c := (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head
    set B_c := 5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000
    have hlhs : 2 * w.reps * (H_c + (3 * head.width + 12 + B_c)) + 3 * (2 * w.reps * head.width) + 16 =
        2 * w.reps * (H_c + B_c + 6 * head.width + 12) + 16 := by ring
    rw [hlhs]
    have hle : 2 * w.reps * (H_c + B_c + 6 * head.width + 12) ≤
        (2 * w.reps + 1) * (H_c + B_c + 6 * head.width + 200) :=
      Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega
  -- Now algebraically collapse `headCopy + 3 * head.width + attemptBill` into the target bound!
  have hM_le_B : M_val ≤ (2 : ℝ) ^ B_log :=
    pow_le_pow_right₀ one_le_two h14V_le_B
  have hn_le_B : l.n ≤ 2 ^ B_log := by
    change m.n ≤ 2 ^ B_log
    rw [hm_n]
    exact hn_le.trans (Nat.pow_le_pow_right two_pos hV_le_B)
  have hbill_le := attemptBill_bound call m.ctx l m.slot A_val R_val B_log M_val
    hB1 (by positivity) hcbits hlh hlH hcut hprB hU hQM hn_le_B hrate hM_le_B hov
  -- Bound `A_val`, `R_val`, `head_copy`, `head.width`, and `attemptBill` cleanly by a common factor!
  set D_inst : ℕ := I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1
  have hD_pos : 1 ≤ D_inst := by omega
  have hIm_le_D : I.m ≤ D_inst := by
    have h1 : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
      Nat.mul_pos (Nat.pow_pos hk1) (by have := Nat.pow_pos (n := 2) hk1; omega)
    have h2 : I.m ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := Nat.le_mul_of_pos_right _ h1
    have h3 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
    omega
  have hIn_le_D : I.n ≤ D_inst := by omega
  have hIK_le_D : I.K ≤ D_inst := by
    have : I.K ≤ I.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hInm_le_D : I.n + I.m ≤ 2 * D_inst := by omega
  have hImT_le_D : I.m * T_q ≤ D_inst := by
    have h1 : T_q ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
      have hk2 : 1 ≤ ci.arity ^ 2 := Nat.pow_pos hk1
      calc T_q ≤ ci.arity ^ 2 + T_q := Nat.le_add_left _ _
        _ ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := Nat.le_mul_of_pos_left _ hk2
    have h2 := Nat.mul_le_mul_left I.m h1
    have h3 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
    omega
  have hIKT_le_D : I.K * T_q ≤ D_inst := by
    have : I.K * T_q ≤ I.K * (1 + T_q) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk2T_le_D : ci.arity ^ 2 * (ci.arity ^ 2 + T_q) ≤ D_inst := by
    have h1 := Nat.le_mul_of_pos_left (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) hI_m1
    have h2 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
    omega
  -- Common scale factor: `P_S := C_V ^ (e_max + 10) * w.smallSum ^ (2 * e_max + e_K + 16)`
  set P_env : ℕ := C_V ^ (e_max + 4) * w.smallSum ^ (2 * e_max + 8)
  have hSenv_eb : S_env ^ (e_b + 3) ≤ 900 ^ (e_max + 4) * P_env := by
    have hpow : S_env ^ (e_b + 3) = 300 ^ (e_b + 3) * C_V ^ (e_b + 3) * w.smallSum ^ (2 * (e_b + 3)) := by
      unfold S_env
      rw [mul_pow, mul_pow, ← pow_mul]
    rw [hpow]
    have h1 : 300 ^ (e_b + 3) ≤ 900 ^ (e_max + 4) :=
      (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : C_V ^ (e_b + 3) ≤ C_V ^ (e_max + 4) := Nat.pow_le_pow_right hCV1 (by omega)
    have h3 : w.smallSum ^ (2 * (e_b + 3)) ≤ w.smallSum ^ (2 * e_max + 8) :=
      Nat.pow_le_pow_right hS_pos (by omega)
    calc 300 ^ (e_b + 3) * C_V ^ (e_b + 3) * w.smallSum ^ (2 * (e_b + 3))
        = 300 ^ (e_b + 3) * (C_V ^ (e_b + 3) * w.smallSum ^ (2 * (e_b + 3))) := by ring
      _ ≤ 900 ^ (e_max + 4) * (C_V ^ (e_max + 4) * w.smallSum ^ (2 * e_max + 8)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have h3Senv_eg : (3 * S_env) ^ (e_g + 1) ≤ 900 ^ (e_max + 4) * P_env := by
    have hpow : (3 * S_env) ^ (e_g + 1) =
        900 ^ (e_g + 1) * C_V ^ (e_g + 1) * w.smallSum ^ (2 * (e_g + 1)) := by
      unfold S_env
      rw [show 3 * (300 * C_V * w.smallSum ^ 2) = 900 * C_V * w.smallSum ^ 2 by ring,
        mul_pow, mul_pow, ← pow_mul]
    rw [hpow]
    have h1 : 900 ^ (e_g + 1) ≤ 900 ^ (e_max + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : C_V ^ (e_g + 1) ≤ C_V ^ (e_max + 4) := Nat.pow_le_pow_right hCV1 (by omega)
    have h3 : w.smallSum ^ (2 * (e_g + 1)) ≤ w.smallSum ^ (2 * e_max + 8) :=
      Nat.pow_le_pow_right hS_pos (by omega)
    calc 900 ^ (e_g + 1) * C_V ^ (e_g + 1) * w.smallSum ^ (2 * (e_g + 1))
        = 900 ^ (e_g + 1) * (C_V ^ (e_g + 1) * w.smallSum ^ (2 * (e_g + 1))) := by ring
      _ ≤ 900 ^ (e_max + 4) * (C_V ^ (e_max + 4) * w.smallSum ^ (2 * e_max + 8)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  have hPenv1 : 1 ≤ P_env :=
    Nat.mul_pos (Nat.pow_pos hCV1) (Nat.pow_pos hS_pos)
  have h900_pos : 1 ≤ 900 ^ (e_max + 4) := Nat.pow_pos (by norm_num)
  -- Bound `A_val` cleanly
  have hA_le : A_val ≤ 2 * C_A * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
    have hk_le_k2 : ci.arity + 1 ≤ 2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) := by
      have hk_le_sq : ci.arity ≤ ci.arity ^ 2 := by
        calc ci.arity = ci.arity * 1 := (Nat.mul_one _).symm
          _ ≤ ci.arity * ci.arity := Nat.mul_le_mul_left _ hk1
          _ = ci.arity ^ 2 := (sq _).symm
      have hk2_le : ci.arity ^ 2 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
        Nat.le_mul_of_pos_right _ (by have := Nat.pow_pos (n := 2) hk1; omega)
      omega
    have hterm1 : A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * S_env ^ (e_b + 3) ≤
        (A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
      calc A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * S_env ^ (e_b + 3)
          ≤ A_b * 200000 * 5 ^ e_b * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (900 ^ (e_max + 4) * P_env) :=
            Nat.mul_le_mul_left _ hSenv_eb
        _ = (A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
            ring
    have hterm2 : 8 * A_g * (ci.arity + 1) * (3 * S_env) ^ (e_g + 1) ≤
        (16 * A_g) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
      calc 8 * A_g * (ci.arity + 1) * (3 * S_env) ^ (e_g + 1)
          ≤ 8 * A_g * (2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1)) * (900 ^ (e_max + 4) * P_env) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (8 * A_g) hk_le_k2) h3Senv_eg
        _ = (16 * A_g) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by ring
    have h22 : 22 ≤ 22 * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
      have h1 : 1 ≤ 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env :=
        Nat.mul_pos (Nat.mul_pos h900_pos (Nat.succ_pos _)) hPenv1
      calc 22 = 22 * 1 := (Nat.mul_one _).symm
        _ ≤ 22 * (900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env) :=
          Nat.mul_le_mul_left 22 h1
        _ = 22 * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by ring
    have hsum : (A_b * 200000 * 5 ^ e_b + 16 * A_g + 22) ≤ 2 * (A_b * 200000 * 5 ^ e_b + 8 * A_g + 100) := by omega
    have hCA2 : (A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) +
        (16 * A_g) * 900 ^ (e_max + 4) + 22 * 900 ^ (e_max + 4) ≤ 2 * C_A := by
      unfold C_A
      calc (A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) +
            (16 * A_g) * 900 ^ (e_max + 4) + 22 * 900 ^ (e_max + 4)
          = (A_b * 200000 * 5 ^ e_b + 16 * A_g + 22) * 900 ^ (e_max + 4) := by ring
        _ ≤ (2 * (A_b * 200000 * 5 ^ e_b + 8 * A_g + 100)) * 900 ^ (e_max + 4) :=
            Nat.mul_le_mul_right _ hsum
        _ = 2 * ((A_b * 200000 * 5 ^ e_b + 8 * A_g + 100) * 900 ^ (e_max + 4)) := by ring
    calc A_val
        ≤ ((A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) +
            (16 * A_g) * 900 ^ (e_max + 4) + 22 * 900 ^ (e_max + 4)) *
            (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by
          have : ((A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) +
              (16 * A_g) * 900 ^ (e_max + 4) + 22 * 900 ^ (e_max + 4)) *
              (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env =
            (A_b * 200000 * 5 ^ e_b) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env +
            (16 * A_g) * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env +
            22 * 900 ^ (e_max + 4) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by ring
          omega
      _ ≤ (2 * C_A) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCA2)
      _ = 2 * C_A * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := by ring
  -- Now bound `I.n ≤ 2 * I.m` from `d.connected`!
  have hIn_le_2m : I.n ≤ 2 * I.m := BlockFlow.Ipm.Nonlinear.Work.size_le d.connected hm
  have hInm_le_3m : I.n + I.m ≤ 3 * I.m := by omega
  -- Bound `R_val ≤ 2500 * D_inst * B_log`
  have hR_le : R_val ≤ 2500 * D_inst * B_log := by
    have hqT : call.saddle.q * T_q ≤ 3 * D_inst := by
      have h1 : call.saddle.q * T_q ≤ (2 * I.m + I.K) * T_q := Nat.mul_le_mul_right T_q hq_le
      have h2 : (2 * I.m + I.K) * T_q = 2 * (I.m * T_q) + I.K * T_q := by ring
      omega
    have hqT_B : call.saddle.q * T_q ≤ 3 * D_inst * B_log :=
      hqT.trans (Nat.le_mul_of_pos_right _ hB1)
    have hN2q : call.saddle.N + call.saddle.q + call.saddle.N + 1 ≤ 10 * D_inst := by omega
    have hV1_le : V + 1 ≤ 2 * B_log := by omega
    have h100 : 100 * (call.saddle.N + call.saddle.q + call.saddle.N + 1) * (V + 1) ≤
        2000 * D_inst * B_log := by
      calc 100 * (call.saddle.N + call.saddle.q + call.saddle.N + 1) * (V + 1)
          ≤ 100 * (10 * D_inst) * (2 * B_log) := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hN2q) hV1_le
        _ = 2000 * D_inst * B_log := by ring
    have h2500 : 3 * D_inst * B_log + 2000 * D_inst * B_log ≤ 2500 * D_inst * B_log := by
      calc 3 * D_inst * B_log + 2000 * D_inst * B_log = 2003 * (D_inst * B_log) := by ring
        _ ≤ 2500 * (D_inst * B_log) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2500 * D_inst * B_log := by ring
    omega
  -- Common scale factor `P_tot := C_V ^ (e_max + 10) * w.smallSum ^ e_T`
  set P_tot : ℕ := C_V ^ (e_max + 10) * w.smallSum ^ e_T
  have hPtot1 : 1 ≤ P_tot := Nat.mul_pos (Nat.pow_pos hCV1) (Nat.pow_pos hS_pos)
  have hB_pow3 : B_log ^ 3 ≤ 10 ^ 6 * P_tot := by
    have h1 : B_log ^ 3 = 10 ^ 6 * C_V ^ 3 * w.smallSum ^ 6 := by
      unfold B_log; rw [mul_pow, mul_pow, ← pow_mul]; norm_num
    rw [h1]
    have h2 : C_V ^ 3 ≤ C_V ^ (e_max + 10) := Nat.pow_le_pow_right hCV1 (by omega)
    have h3 : w.smallSum ^ 6 ≤ w.smallSum ^ e_T := Nat.pow_le_pow_right hS_pos (by omega)
    calc 10 ^ 6 * C_V ^ 3 * w.smallSum ^ 6
        = 10 ^ 6 * (C_V ^ 3 * w.smallSum ^ 6) := by ring
      _ ≤ 10 ^ 6 * (C_V ^ (e_max + 10) * w.smallSum ^ e_T) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
  have hB_le_B3 : B_log ≤ B_log ^ 3 :=
    (le_self_pow₀ hB1 (by norm_num : 3 ≠ 0))
  have hB2_le_B3 : B_log ^ 2 ≤ B_log ^ 3 := Nat.pow_le_pow_right hB1 (by norm_num)
  have hPenv_K : P_env * w.smallSum ^ e_K * B_log ^ 2 ≤ 10 ^ 4 * P_tot := by
    have h1 : P_env * w.smallSum ^ e_K * B_log ^ 2 =
        10 ^ 4 * (C_V ^ (e_max + 6) * w.smallSum ^ (2 * e_max + e_K + 12)) := by
      unfold P_env B_log
      rw [mul_pow, mul_pow, ← pow_mul]
      have : (100 : ℕ) ^ 2 = 10 ^ 4 := by norm_num
      rw [this]
      rw [show C_V ^ (e_max + 4) * w.smallSum ^ (2 * e_max + 8) * w.smallSum ^ e_K *
          (10 ^ 4 * C_V ^ 2 * w.smallSum ^ (2 * 2)) =
        10 ^ 4 * ((C_V ^ (e_max + 4) * C_V ^ 2) *
          (w.smallSum ^ (2 * e_max + 8) * w.smallSum ^ e_K * w.smallSum ^ 4)) by ring]
      rw [← pow_add, ← pow_add, ← pow_add]
      have he1 : e_max + 4 + 2 = e_max + 6 := by omega
      have he2 : 2 * e_max + 8 + e_K + 4 = 2 * e_max + e_K + 12 := by omega
      rw [he1, he2]
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right hCV1 (by omega)) (Nat.pow_le_pow_right hS_pos (by omega)))
  -- Bound each piece of `attemptBill`:
  -- Piece A: `1000 * (N + p + q + 1) * B_log ^ 2 ≤ 10000 * D_inst * B_log ^ 3`
  have hpieceA : 1000 * (call.saddle.N + call.saddle.p + call.saddle.q + 1) * B_log ^ 2 ≤
      10000 * D_inst * B_log ^ 3 := by
    have hNpq : call.saddle.N + call.saddle.p + call.saddle.q + 1 ≤ 10 * D_inst * B_log := by
      have h1 : (I.n + I.m) * B_log ≤ 2 * D_inst * B_log := Nat.mul_le_mul_right B_log hInm_le_D
      have h2 : 8 * D_inst ≤ 8 * D_inst * B_log := Nat.le_mul_of_pos_right _ hB1
      have h3 : 2 * D_inst * B_log + 8 * D_inst * B_log = 10 * D_inst * B_log := by ring
      omega
    calc 1000 * (call.saddle.N + call.saddle.p + call.saddle.q + 1) * B_log ^ 2
        ≤ 1000 * (10 * D_inst * B_log) * B_log ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hNpq)
      _ = 10000 * D_inst * B_log ^ 3 := by ring
  -- Piece B: `100 * (callPlan call ci.arity).K * B_log`
  have hpieceB : 100 * (callPlan call ci.arity).K * B_log ≤
      300 * C_K * 400 ^ e_K * (D_inst * L_rat) * (w.smallSum ^ e_K * B_log) := by
    have hK_le : (callPlan call ci.arity).K ≤
        C_K * (3 * I.m) * ci.arity * L_rat * (400 ^ e_K * w.smallSum ^ e_K) :=
      (hK_fuel.1.trans (Nat.mul_le_mul_left _ hea_pow)).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left C_K hInm_le_3m))))
    have hmk : I.m * ci.arity ≤ D_inst := by
      have hk1' : ci.arity ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
        have h1 : ci.arity ≤ ci.arity ^ 2 := by
          calc ci.arity = ci.arity * 1 := (Nat.mul_one _).symm
            _ ≤ ci.arity * ci.arity := Nat.mul_le_mul_left _ hk1
            _ = ci.arity ^ 2 := (sq _).symm
        exact h1.trans (Nat.le_mul_of_pos_right _ (by have := Nat.pow_pos (n := 2) hk1; omega))
      have h2 := Nat.mul_le_mul_left I.m hk1'
      have h3 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
      omega
    calc 100 * (callPlan call ci.arity).K * B_log
        ≤ 100 * (C_K * (3 * I.m) * ci.arity * L_rat * (400 ^ e_K * w.smallSum ^ e_K)) * B_log :=
          Nat.mul_le_mul_right B_log (Nat.mul_le_mul_left 100 hK_le)
      _ = 300 * C_K * 400 ^ e_K * ((I.m * ci.arity) * L_rat) * (w.smallSum ^ e_K * B_log) := by ring
      _ ≤ 300 * C_K * 400 ^ e_K * (D_inst * L_rat) * (w.smallSum ^ e_K * B_log) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L_rat hmk))
  -- Piece C: `1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1)`
  have hfuel_le : l.program.fuel ≤
      24 * C_K * 400 ^ e_K * I.m * L_rat * w.smallSum ^ e_K := by
    have h1 : l.program.fuel ≤ 8 * C_K * (I.n + I.m) * L_rat * (400 ^ e_K * w.smallSum ^ e_K) := by
      change Cap.limit (callPlan call ci.arity).K (2 / (ci.arity : ℝ)) ≤ _
      exact hK_fuel.2.trans (Nat.mul_le_mul_left _ hea_pow)
    calc l.program.fuel
        ≤ 8 * C_K * (3 * I.m) * L_rat * (400 ^ e_K * w.smallSum ^ e_K) :=
          h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hInm_le_3m)))
      _ = 24 * C_K * 400 ^ e_K * I.m * L_rat * w.smallSum ^ e_K := by ring
  have hpieceC : 1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1) ≤
      240000 * (C_A + 1) * C_K * 400 ^ e_K * (D_inst * L_rat) *
        (P_env * w.smallSum ^ e_K * B_log ^ 2) := by
    have hinner : A_val + (ci.arity + 1) * B_log ^ 2 + 1 ≤
        5 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) := by
      have hB2_pos : 1 ≤ B_log ^ 2 := Nat.one_le_pow 2 _ hB1
      have hA2 : A_val ≤ 2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) := by
        calc A_val ≤ 2 * C_A * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * P_env := hA_le
          _ ≤ 2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ C_A)))
                (Nat.le_mul_of_pos_right _ hB2_pos)
      have hk_le_k2 : ci.arity + 1 ≤ 2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) := by
        have hk_le_sq : ci.arity ≤ ci.arity ^ 2 := by
          calc ci.arity = ci.arity * 1 := (Nat.mul_one _).symm
            _ ≤ ci.arity * ci.arity := Nat.mul_le_mul_left _ hk1
            _ = ci.arity ^ 2 := (sq _).symm
        have hk2_le : ci.arity ^ 2 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
          Nat.le_mul_of_pos_right _ (by have := Nat.pow_pos (n := 2) hk1; omega)
        omega
      have hkB : (ci.arity + 1) * B_log ^ 2 ≤
          2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) := by
        have h1 : (ci.arity + 1) * B_log ^ 2 ≤
            2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * B_log ^ 2 :=
          Nat.mul_le_mul_right _ hk_le_k2
        calc (ci.arity + 1) * B_log ^ 2
            ≤ 2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * B_log ^ 2 := h1
          _ ≤ 2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) := by
              have hCA1 : 1 ≤ C_A + 1 := Nat.succ_pos _
              calc 2 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * B_log ^ 2
                  = 2 * 1 * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (1 * B_log ^ 2) := by ring
                _ ≤ 2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) :=
                    Nat.mul_le_mul
                      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hCA1))
                      (Nat.mul_le_mul_right _ hPenv1)
      have h1_le : 1 ≤ (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.mul_pos hPenv1 hB2_pos)
      have heq5 : 5 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) =
          2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) +
          2 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) +
          (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2) := by ring
      omega
    have hIm_k : I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) ≤ 2 * D_inst := by
      have : I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) =
          I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.m := by ring
      omega
    calc 1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1)
        ≤ 1000 * (24 * C_K * 400 ^ e_K * I.m * L_rat * w.smallSum ^ e_K) *
            (5 * (C_A + 1) * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1) * (P_env * B_log ^ 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hfuel_le) hinner
      _ = 120000 * (C_A + 1) * C_K * 400 ^ e_K *
            ((I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + 1)) * L_rat) *
            (P_env * w.smallSum ^ e_K * B_log ^ 2) := by ring
      _ ≤ 120000 * (C_A + 1) * C_K * 400 ^ e_K * ((2 * D_inst) * L_rat) *
            (P_env * w.smallSum ^ e_K * B_log ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L_rat hIm_k))
      _ = 240000 * (C_A + 1) * C_K * 400 ^ e_K * (D_inst * L_rat) *
            (P_env * w.smallSum ^ e_K * B_log ^ 2) := by ring
  -- Combine all pieces of `attemptBill` into `K_bill * (D_inst * L_rat) * P_tot`!
  set M_coeff : ℕ := (C_A + 1) * (C_K + 1) * 400 ^ e_K
  have hMcoeff1 : 1 ≤ M_coeff :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.pow_pos (by norm_num))
  have hDL1 : 1 ≤ D_inst * L_rat := Nat.mul_pos hD_pos hLrat_ge1
  have hD_le_DL : D_inst ≤ D_inst * L_rat := Nat.le_mul_of_pos_right _ hLrat_ge1
  have hbill_final : Trial.attemptBill l head.fixed A_val R_val M_val ≤
      2 * 10 ^ 10 * M_coeff * (D_inst * L_rat) * P_tot := by
    have hA_fin : 10000 * D_inst * B_log ^ 3 ≤ 10 ^ 10 * (D_inst * L_rat) * P_tot := by
      calc 10000 * D_inst * B_log ^ 3
          ≤ 10000 * (D_inst * L_rat) * (10 ^ 6 * P_tot) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 10000 hD_le_DL) hB_pow3
        _ = 10 ^ 10 * (D_inst * L_rat) * P_tot := by ring
    have hCK_le : C_K * 400 ^ e_K ≤ M_coeff := by
      unfold M_coeff
      calc C_K * 400 ^ e_K = 1 * C_K * 400 ^ e_K := by ring
        _ ≤ (C_A + 1) * (C_K + 1) * 400 ^ e_K :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_pos _) (Nat.le_succ _))
    have hCAK_le : (C_A + 1) * C_K * 400 ^ e_K ≤ M_coeff := by
      unfold M_coeff
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hwK_B : w.smallSum ^ e_K * B_log ≤ 10 ^ 4 * P_tot := by
      calc w.smallSum ^ e_K * B_log
          = 1 * w.smallSum ^ e_K * B_log := by ring
        _ ≤ P_env * w.smallSum ^ e_K * B_log ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hPenv1) (le_self_pow₀ hB1 (by norm_num))
        _ ≤ 10 ^ 4 * P_tot := hPenv_K
    have hB_fin : 100 * (callPlan call ci.arity).K * B_log ≤ 3 * 10 ^ 6 * M_coeff * (D_inst * L_rat) * P_tot := by
      calc 100 * (callPlan call ci.arity).K * B_log
          ≤ 300 * (C_K * 400 ^ e_K) * (D_inst * L_rat) * (w.smallSum ^ e_K * B_log) := by
            simpa only [Nat.mul_assoc] using hpieceB
        _ ≤ 300 * M_coeff * (D_inst * L_rat) * (10 ^ 4 * P_tot) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 300 hCK_le)) hwK_B
        _ = 3 * 10 ^ 6 * M_coeff * (D_inst * L_rat) * P_tot := by ring
    have hC_fin : 1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1) ≤
        24 * 10 ^ 8 * M_coeff * (D_inst * L_rat) * P_tot := by
      calc 1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1)
          ≤ 240000 * ((C_A + 1) * C_K * 400 ^ e_K) * (D_inst * L_rat) *
              (P_env * w.smallSum ^ e_K * B_log ^ 2) := by
            simpa only [Nat.mul_assoc] using hpieceC
        _ ≤ 240000 * M_coeff * (D_inst * L_rat) * (10 ^ 4 * P_tot) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 240000 hCAK_le)) hPenv_K
        _ = 24 * 10 ^ 8 * M_coeff * (D_inst * L_rat) * P_tot := by ring
    set Z_unit : ℕ := M_coeff * (D_inst * L_rat) * P_tot
    have hZunit1 : 1 ≤ Z_unit := Nat.mul_pos (Nat.mul_pos hMcoeff1 hDL1) hPtot1
    have hB_fin' : 100 * (callPlan call ci.arity).K * B_log ≤ 3 * 10 ^ 6 * Z_unit := by
      simpa only [Z_unit, Nat.mul_assoc] using hB_fin
    have hC_fin' : 1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1) ≤
        24 * 10 ^ 8 * Z_unit := by
      simpa only [Z_unit, Nat.mul_assoc] using hC_fin
    have hR_fin : R_val + 100 ≤ 3 * 10 ^ 9 * Z_unit := by
      have h1 : 2500 * D_inst * B_log ≤ 2500 * (D_inst * L_rat) * (10 ^ 6 * P_tot) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2500 hD_le_DL) (hB_le_B3.trans hB_pow3)
      have h100 : 100 ≤ 100 * Z_unit := Nat.le_mul_of_pos_right 100 hZunit1
      have h2 : 2500 * (D_inst * L_rat) * (10 ^ 6 * P_tot) ≤ 25 * 10 ^ 8 * Z_unit := by
        unfold Z_unit
        calc 2500 * (D_inst * L_rat) * (10 ^ 6 * P_tot)
            = 25 * 10 ^ 8 * (1 * (D_inst * L_rat) * P_tot) := by ring
          _ ≤ 25 * 10 ^ 8 * (M_coeff * (D_inst * L_rat) * P_tot) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P_tot (Nat.mul_le_mul_right _ hMcoeff1))
      omega
    have hA_fin' : 10000 * D_inst * B_log ^ 3 ≤ 10 ^ 10 * Z_unit := by
      unfold Z_unit
      calc 10000 * D_inst * B_log ^ 3
          ≤ 10 ^ 10 * (D_inst * L_rat) * P_tot := hA_fin
        _ = 10 ^ 10 * (1 * (D_inst * L_rat) * P_tot) := by ring
        _ ≤ 10 ^ 10 * (M_coeff * (D_inst * L_rat) * P_tot) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P_tot (Nat.mul_le_mul_right _ hMcoeff1))
    have hsum : 10 ^ 10 * Z_unit + 3 * 10 ^ 6 * Z_unit + 24 * 10 ^ 8 * Z_unit + 3 * 10 ^ 9 * Z_unit ≤
        2 * 10 ^ 10 * Z_unit := by
      have heq : 10 ^ 10 * Z_unit + 3 * 10 ^ 6 * Z_unit + 24 * 10 ^ 8 * Z_unit + 3 * 10 ^ 9 * Z_unit =
          (10 ^ 10 + 3 * 10 ^ 6 + 24 * 10 ^ 8 + 3 * 10 ^ 9) * Z_unit := by ring
      rw [heq]
      exact Nat.mul_le_mul_right Z_unit (by norm_num)
    have hbill_norm : Trial.attemptBill l head.fixed A_val R_val M_val ≤
        1000 * (call.saddle.N + call.saddle.p + call.saddle.q + 1) * B_log ^ 2 +
        100 * (callPlan call ci.arity).K * B_log +
        1000 * l.program.fuel * (A_val + (ci.arity + 1) * B_log ^ 2 + 1) +
        (R_val + 100) := by
      have : head.fixed = (headOf m.ctx l m.slot).fixed := by rw [hhead]
      rw [this]
      exact hbill_le
    have hgoal_eq : 2 * 10 ^ 10 * M_coeff * (D_inst * L_rat) * P_tot = 2 * 10 ^ 10 * Z_unit := by
      unfold Z_unit; ring
    rw [hgoal_eq]
    omega
  -- Also bound `headCopy` and `head.width` by `M_coeff * (copyStore + D_inst * L_rat + 1) * P_tot`!
  set Z_big : ℕ := M_coeff * (copyStore.plan.cost ci.store + D_inst * L_rat + 1) * P_tot
  have hZbig_unit : M_coeff * (D_inst * L_rat) * P_tot ≤ Z_big := by
    unfold Z_big
    exact Nat.mul_le_mul_right P_tot (Nat.mul_le_mul_left M_coeff (by omega))
  have hZbig_pos : 1 ≤ Z_big :=
    Nat.mul_pos (Nat.mul_pos hMcoeff1 (by omega)) hPtot1
  have hcopy_le_Z : copyStore.plan.cost ci.store ≤ Z_big := by
    unfold Z_big
    calc copyStore.plan.cost ci.store
        = 1 * copyStore.plan.cost ci.store * 1 := by ring
      _ ≤ M_coeff * (copyStore.plan.cost ci.store + D_inst * L_rat + 1) * P_tot :=
          Nat.mul_le_mul (Nat.mul_le_mul hMcoeff1 (by omega)) hPtot1
  have hhead_copy_Z : (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head ≤
      10 ^ 9 * Z_big := by
    have hN_ov : call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1) ≤ 9 * (D_inst * B_log) := by
      have h1 : 2 * cutOverlap (Rpub : ℝ) + 1 ≤ 3 * B_log := by omega
      calc call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1)
          ≤ (3 * D_inst) * (3 * B_log) := Nat.mul_le_mul (by omega) h1
        _ = 9 * (D_inst * B_log) := by ring
    have hlinear : 200 * (call.saddle.q + call.saddle.q + call.saddle.N + 1) +
        3 * (7 * call.saddle.p + 4 * call.saddle.q + 3 * call.saddle.N +
          10 * (call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1))) + 210 ≤
        3000 * (D_inst * B_log) := by
      have h1 : (I.n + I.m) * B_log ≤ 2 * (D_inst * B_log) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right B_log hInm_le_D
      have h2 : D_inst ≤ D_inst * B_log := Nat.le_mul_of_pos_right _ hB1
      omega
    have h3 : 3000 * (D_inst * B_log) ≤ 3 * 10 ^ 8 * Z_big := by
      have hB_le_P : B_log ≤ 100 * P_tot := by
        unfold B_log P_tot
        calc 100 * C_V * w.smallSum ^ 2
            = 100 * (C_V ^ 1 * w.smallSum ^ 2) := by ring
          _ ≤ 100 * (C_V ^ (e_max + 10) * w.smallSum ^ e_T) :=
              Nat.mul_le_mul_left 100 (Nat.mul_le_mul
                (Nat.pow_le_pow_right hCV1 (by omega))
                (Nat.pow_le_pow_right hS_pos (by omega)))
      calc 3000 * (D_inst * B_log)
          ≤ 3000 * ((D_inst * L_rat) * (100 * P_tot)) :=
            Nat.mul_le_mul_left 3000 (Nat.mul_le_mul hD_le_DL hB_le_P)
        _ = 300000 * (1 * (D_inst * L_rat) * P_tot) := by ring
        _ ≤ 300000 * (M_coeff * (D_inst * L_rat) * P_tot) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hMcoeff1))
        _ ≤ 300000 * Z_big := Nat.mul_le_mul_left _ hZbig_unit
        _ ≤ 3 * 10 ^ 8 * Z_big := Nat.mul_le_mul_right Z_big (by norm_num)
    omega
  have hwidth_Z : head.width ≤ 10 ^ 3 * Z_big := by
    have hInm_k : (I.n + I.m) * ci.arity ≤ 3 * D_inst := by
      have hk1' : ci.arity ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
        have h1 : ci.arity ≤ ci.arity ^ 2 := by
          calc ci.arity = ci.arity * 1 := (Nat.mul_one _).symm
            _ ≤ ci.arity * ci.arity := Nat.mul_le_mul_left _ hk1
            _ = ci.arity ^ 2 := (sq _).symm
        exact h1.trans (Nat.le_mul_of_pos_right _ (by have := Nat.pow_pos (n := 2) hk1; omega))
      have h2 := Nat.mul_le_mul_left I.m hk1'
      have h3 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
      have h4 : (I.n + I.m) * ci.arity ≤ (3 * I.m) * ci.arity := Nat.mul_le_mul_right _ hInm_le_3m
      have h5 : (3 * I.m) * ci.arity = 3 * (I.m * ci.arity) := by ring
      omega
    have hCW_le : C_W ≤ 200 * M_coeff := by
      unfold C_W M_coeff
      calc 200 * (C_K + 1) * 400 ^ e_K = 200 * (1 * (C_K + 1) * 400 ^ e_K) := by ring
        _ ≤ 200 * ((C_A + 1) * (C_K + 1) * 400 ^ e_K) :=
            Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_pos _)))
    have hCV_w : C_V * w.smallSum ^ e_W ≤ P_tot := by
      unfold P_tot
      calc C_V * w.smallSum ^ e_W = C_V ^ 1 * w.smallSum ^ e_W := by ring
        _ ≤ C_V ^ (e_max + 10) * w.smallSum ^ e_T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hCV1 (by omega))
              (Nat.pow_le_pow_right hS_pos (by omega))
    calc head.width
        ≤ C_W * C_V * (I.n + I.m) * ci.arity * L_rat * w.smallSum ^ e_W := hwidth_bound
      _ = C_W * (((I.n + I.m) * ci.arity) * L_rat) * (C_V * w.smallSum ^ e_W) := by ring
      _ ≤ (200 * M_coeff) * ((3 * D_inst) * L_rat) * P_tot :=
          Nat.mul_le_mul (Nat.mul_le_mul hCW_le (Nat.mul_le_mul_right L_rat hInm_k)) hCV_w
      _ = 600 * (M_coeff * (D_inst * L_rat) * P_tot) := by ring
      _ ≤ 600 * Z_big := Nat.mul_le_mul_left 600 hZbig_unit
      _ ≤ 10 ^ 3 * Z_big := Nat.mul_le_mul_right Z_big (by norm_num)
  -- Final assembly via `htape`!
  have h1000 : 5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000 ≤
      2 * 10 ^ 14 * Z_big := by
    have h1 : 5000 * Trial.attemptBill l head.fixed A_val R_val M_val ≤
        10 ^ 14 * Z_big := by
      calc 5000 * Trial.attemptBill l head.fixed A_val R_val M_val
          ≤ 5000 * (2 * 10 ^ 10 * (M_coeff * (D_inst * L_rat) * P_tot)) := by
            have := Nat.mul_le_mul_left 5000 hbill_final
            simpa only [Nat.mul_assoc] using this
        _ = 10 ^ 14 * (M_coeff * (D_inst * L_rat) * P_tot) := by ring
        _ ≤ 10 ^ 14 * Z_big := Nat.mul_le_mul_left _ hZbig_unit
    omega
  have hper_rep : (HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head +
      (5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000) +
      6 * head.width + 200 ≤ 10 ^ 15 * Z_big := by
    omega
  have h2reps : 2 * w.reps + 1 ≤ 2 * (w.reps + 1) := by omega
  have htarget_eq : C_T * C_V ^ (max e_b e_g + 10) * (w.reps + 1) *
      (copyStore.plan.cost ci.store +
        (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) * L_rat + 1) *
      w.smallSum ^ e_T = 10 ^ 16 * (w.reps + 1) * Z_big := by
    unfold Z_big M_coeff P_tot C_T e_max D_inst
    ring
  rw [htarget_eq]
  have hfinal_mul : (2 * w.reps + 1) *
      ((HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head +
        (5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000) +
        6 * head.width + 200) + 1000 ≤
      10 ^ 16 * (w.reps + 1) * Z_big := by
    have hmul : (2 * w.reps + 1) *
        ((HeadCopy.withContext (copyFullCtxRegion copyStore)).plan.cost head +
          (5000 * Trial.attemptBill l head.fixed A_val R_val M_val + 5000) +
          6 * head.width + 200) ≤
        (2 * (w.reps + 1)) * (10 ^ 15 * Z_big) :=
      Nat.mul_le_mul h2reps hper_rep
    have h1000_le : 1000 ≤ 10 ^ 15 * (w.reps + 1) * Z_big := by
      have : 1 ≤ (w.reps + 1) * Z_big := Nat.mul_pos (Nat.succ_pos _) hZbig_pos
      calc 1000 ≤ 10 ^ 15 * 1 := by norm_num
        _ ≤ 10 ^ 15 * ((w.reps + 1) * Z_big) := Nat.mul_le_mul_left _ this
        _ = 10 ^ 15 * (w.reps + 1) * Z_big := by ring
    have heq : (2 * (w.reps + 1)) * (10 ^ 15 * Z_big) = 2 * 10 ^ 15 * (w.reps + 1) * Z_big := by ring
    have h3 : 2 * 10 ^ 15 * (w.reps + 1) * Z_big + 10 ^ 15 * (w.reps + 1) * Z_big ≤
        10 ^ 16 * (w.reps + 1) * Z_big := by
      have hadd : 2 * 10 ^ 15 * (w.reps + 1) * Z_big + 10 ^ 15 * (w.reps + 1) * Z_big =
          (2 * 10 ^ 15 + 10 ^ 15) * ((w.reps + 1) * Z_big) := by ring
      have hrh : 10 ^ 16 * (w.reps + 1) * Z_big = 10 ^ 16 * ((w.reps + 1) * Z_big) := by ring
      rw [hadd, hrh]
      exact Nat.mul_le_mul_right _ (by norm_num)
    omega
  exact htape.trans hfinal_mul

/-! ## 3. Cut overlap, `Readout`, and complete `compiledRefineRegion` cost bound -/

theorem cutOverlap_le_ell (R : ℝ) :
    cutOverlap R ≤ 135 * (scaleBits R + 1) := by
  have hlog : BlockFlow.Approx.Level.logCount (cutSize R) ≤ 35 * scaleBits R + 2 :=
    BlockFlow.Impl.Services.online_logCount_le (scaleBits R)
  unfold cutOverlap BlockFlow.Approx.Level.levelCountBound
  omega

/-- Complete cost bound on the `tFlag = 1` readout branch of `compiledRefineRegion`. -/
theorem readout_branch_cost_le {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    {num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1}
    (base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K)
    (cfg : SolverCfg)
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    (q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hsg : Gen.CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      (Tape.Installed.familyCuts (some f))
      (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
    (hnodup : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup)
    (S N : ℕ) (αw hw_f : StageRegion.FractionWords) (hα : 0 < αw.2) (hh : 0 < hw_f.2)
    (y : Mutable) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let cuts := Impl.Hierarchy.DriverWords.familyWords f
    let rIn : StageRegion.ReadoutInput :=
      (cfg.readoutStatic, StageWords.encodePoint q, cuts, (S, N, αw, hw_f),
        extractPrimalWords' I.m I.J y, extractPriceWords' cuts.1.length I.J y)
    readoutStaticCopy.plan.cost cfg.readoutStatic +
      (3 * (2 * I.m + I.J) + 4) +
      (3 * (cuts.1.length + I.J) + 4) +
      StageRegion.Readout.work rIn ≤
      10 ^ 6 * (I.n + I.m + 1) * w.smallSum ^ 2 := by
  intro I cuts rIn
  have hS_pos : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hell_le : w.ell + 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hI_J : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hIn_le_R : I.n + I.m ≤ Rpub := by
    have hs := (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).size
    change ((I.n : ℝ) + (I.m : ℝ)) ≤ (Rpub : ℝ) at hs
    exact_mod_cast hs
  have hR_le_B : Rpub ≤ 2 ^ w.ell := by
    have h1 : (Rpub : ℝ) ≤ dyadicScale (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    unfold dyadicScale at h1
    rw [← hw.ell_eq] at h1
    exact_mod_cast h1
  have hov_le : cutOverlap (Rpub : ℝ) ≤ 135 * (w.ell + 1) := by
    have := cutOverlap_le_ell (Rpub : ℝ)
    rw [← hw.ell_eq] at this
    exact this
  have hcuts_len_eq : cuts.1.length = f.count := by
    simp only [cuts, Impl.Hierarchy.DriverWords.familyWords, Segments.encode]
    have h : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
      intro b ls; induction ls generalizing b with
      | nil => rfl
      | cons _ _ ih => simp [Segments.endsFrom, ih]
    rw [h, List.length_ofFn]
  have hf_le : f.count ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) := by
    have h1 := (sparse_cuts_card_le hsg).1
    simpa only [Tape.Installed.familyCuts, List.length_map, Vector.length_toList] using h1
  -- Build canonical `IpmIn` `x` matching `rIn` via `StageRegion.Readout.sourceInput`!
  let x : IpmIn ℕ I.n I.m I.J f.count I.K :=
    { base with
      inc := fun v => (List.finRange I.m).filter fun e => I.G.tail e = v ∨ I.G.head e = v
      cuts := fun k => Buckets.row f.rows k }
  have hx_tail : x.tail = I.G.tail := hcfg.base_tail
  have hx_head : x.head = I.G.head := hcfg.base_head
  have hx_inc : ∀ v e, e ∈ x.inc v ↔ x.tail e = v ∨ x.head e = v := fun v e => by
    rw [hx_tail, hx_head]; simp [x]
  have hx_inc_nd : ∀ v, (x.inc v).Nodup := fun v => (List.nodup_finRange I.m).filter _
  have hx_ov : ∀ u : Fin (I.n + I.m),
      (Finset.univ.filter fun k : Fin f.count => u ∈ x.cuts k).card ≤ cutOverlap (Rpub : ℝ) := by
    intro u
    have h1 := hsg.overlap u
    have hlen : (Tape.Installed.familyCuts (some f)).length = f.count := by
      simp [Tape.Installed.familyCuts]
    have hcard : (Finset.univ.filter fun k : Fin f.count => u ∈ x.cuts k).card =
        (Finset.univ.filter fun k : Fin (Tape.Installed.familyCuts (some f)).length =>
          u ∈ (Tape.Installed.familyCuts (some f)).get k).card := by
      refine Finset.card_bij (fun k _ => ⟨k.val, hlen.symm ▸ k.isLt⟩)
        (fun k hk => ?_) (fun k1 _ k2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun k hk => ⟨⟨k.val, hlen ▸ k.isLt⟩, ?_, Fin.ext rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simp only [List.get_eq_getElem, Tape.Installed.familyCuts, List.getElem_map,
          Vector.getElem_toList]
        exact List.mem_toFinset.mpr hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simp only [List.get_eq_getElem, Tape.Installed.familyCuts, List.getElem_map,
          Vector.getElem_toList] at hk
        exact List.mem_toFinset.mp hk
    rw [hcard]
    exact h1
  have hvol : Point.volume x ≤ (2 * I.n + 6 * I.m) * cutOverlap (Rpub : ℝ) :=
    point_volume_le x hx_tail hx_head hx_inc hx_inc_nd hnodup hx_ov
  let α : Fraction := ⟨αw.1, αw.2, hα⟩
  let hf_frac : Fraction := ⟨hw_f.1, hw_f.2, hh⟩
  let rFn : Fin (I.m + (I.m + I.J)) → Parts := fun i => Coordinates.read y.1.1 i.val
  let vFn : Fin (f.count + I.J) → Parts := fun i => FixedGrid.normalize (Storage.read y.1.2.1 i.val).1
  have hrIn_eq : rIn = StageRegion.Readout.sourceInput x q S N α hf_frac rFn vFn := by
    have hst : cfg.readoutStatic = StageRegion.Readout.sourceStatic x := by
      rw [hcfg.readoutStatic]; rfl
    have hpr : extractPrimalWords' I.m I.J y = List.ofFn rFn := by
      apply List.ext_getElem
      · simp [extractPrimalWords']; omega
      · intro idx hi hj
        simp [extractPrimalWords', rFn]
    have hprc : extractPriceWords' cuts.1.length I.J y = List.ofFn vFn := by
      apply List.ext_getElem
      · simp [extractPriceWords', hcuts_len_eq]
      · intro idx hi hj
        simp [extractPriceWords', vFn]
    unfold rIn StageRegion.Readout.sourceInput
    rw [hst, hpr, hprc]
    rfl
  -- Choose `W := 2 * w.ell + 20`: `I.n ≤ 2^W`, `I.m ≤ 2^W`, `f.count ≤ 2^W`!
  set W : ℕ := 2 * w.ell + 20
  have hnW : I.n ≤ 2 ^ W := (show I.n ≤ Rpub by omega).trans
    (hR_le_B.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hmW : I.m ≤ 2 ^ W := (show I.m ≤ Rpub by omega).trans
    (hR_le_B.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hfW : f.count ≤ 2 ^ W := by
    have hov_pow : cutOverlap (Rpub : ℝ) ≤ 2 ^ (w.ell + 20) := by
      have h1 : 135 * (w.ell + 1) ≤ 2 ^ 8 * 2 ^ (w.ell + 1) :=
        Nat.mul_le_mul (by norm_num) Nat.lt_two_pow_self.le
      rw [← pow_add] at h1
      exact hov_le.trans (h1.trans (Nat.pow_le_pow_right two_pos (by omega)))
    calc f.count ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) := hf_le
      _ ≤ 2 ^ w.ell * 2 ^ (w.ell + 20) := Nat.mul_le_mul (hIn_le_R.trans hR_le_B) hov_pow
      _ = 2 ^ W := by rw [← pow_add]; congr 1; omega
  have hwork := StageRegion.Readout.work_source x q hx_inc S N α hf_frac rFn vFn W hnW hmW hfW
  rw [← hrIn_eq] at hwork
  -- Bound `NaturalIncidence.Endpoint.work (I.n + I.m, 2 * I.m, [])`!
  have hend : NaturalIncidence.Endpoint.work (I.n + I.m, 2 * I.m, []) ≤
      500 * (I.n + I.m + 1) * (w.ell + 1) := by
    unfold NaturalIncidence.Endpoint.work
    dsimp only
    have harg : (I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m) ≤ 2 ^ (2 * w.ell + 4) := by
      have h1 : I.n + I.m ≤ 2 ^ w.ell := hIn_le_R.trans hR_le_B
      have h2 : 2 * (2 * I.m) + 1 ≤ 5 * 2 ^ w.ell := by
        have : 1 ≤ 2 ^ w.ell := Nat.one_le_two_pow
        omega
      have h3 : (I.n + I.m) * (2 * (2 * I.m) + 1) ≤ 5 * 2 ^ (2 * w.ell) := by
        calc (I.n + I.m) * (2 * (2 * I.m) + 1)
            ≤ 2 ^ w.ell * (5 * 2 ^ w.ell) := Nat.mul_le_mul h1 h2
          _ = 5 * (2 ^ w.ell * 2 ^ w.ell) := by ring
          _ = 5 * 2 ^ (2 * w.ell) := by rw [← pow_add, show w.ell + w.ell = 2 * w.ell by ring]
      have h4 : 2 * (2 * I.m) ≤ 4 * 2 ^ (2 * w.ell) := by
        have : 2 ^ w.ell ≤ 2 ^ (2 * w.ell) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have h5 : 9 * 2 ^ (2 * w.ell) ≤ 2 ^ (2 * w.ell + 4) := by
        rw [pow_add]; norm_num; omega
      omega
    have hlog2 : ((I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m)).log2 + 1 ≤ 2 * w.ell + 5 := by
      have hlt : (I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m) < 2 ^ (2 * w.ell + 5) :=
        lt_of_le_of_lt harg (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rcases Nat.eq_zero_or_pos ((I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m)) with h0 | hpos
      · rw [h0]; simp
      · have h2 := (Nat.log2_lt hpos.ne').mpr hlt
        omega
    have hmul : (((I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m)).log2 + 1) *
        (5 * (2 * (2 * I.m)) + 18) ≤ 100 * (w.ell + 1) * (I.n + I.m + 1) := by
      have h1 : 2 * w.ell + 5 ≤ 5 * (w.ell + 1) := by omega
      have h2 : 5 * (2 * (2 * I.m)) + 18 ≤ 20 * (I.n + I.m + 1) := by omega
      calc (((I.n + I.m) * (2 * (2 * I.m) + 1) + 2 * (2 * I.m)).log2 + 1) *
            (5 * (2 * (2 * I.m)) + 18)
          ≤ (5 * (w.ell + 1)) * (20 * (I.n + I.m + 1)) := Nat.mul_le_mul (hlog2.trans h1) h2
        _ = 100 * (w.ell + 1) * (I.n + I.m + 1) := by ring
    have hlin : 3 * (2 * (2 * I.m)) + 11 + 10 * (2 * (2 * I.m)) + 2 * (I.n + I.m) + 24 +
        10 * (2 * I.m) + 8 ≤ 100 * (I.n + I.m + 1) * (w.ell + 1) := by
      have h1 : 100 * (I.n + I.m + 1) ≤ 100 * (I.n + I.m + 1) * (w.ell + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    have heq1 : 100 * (w.ell + 1) * (I.n + I.m + 1) = 100 * ((I.n + I.m + 1) * (w.ell + 1)) := by ring
    have heq2 : 100 * (I.n + I.m + 1) * (w.ell + 1) = 100 * ((I.n + I.m + 1) * (w.ell + 1)) := by ring
    have heq5 : 500 * (I.n + I.m + 1) * (w.ell + 1) = 500 * ((I.n + I.m + 1) * (w.ell + 1)) := by ring
    omega
  -- Bound `readoutStaticCopy.plan.cost cfg.readoutStatic`
  have hcopy : readoutStaticCopy.plan.cost cfg.readoutStatic ≤ 10 * I.m + 30 := by
    have h1 := readoutStaticCopy_cost cfg.readoutStatic
    have hlen : cfg.readoutStatic.2.length = I.m := by
      rw [hcfg.readoutStatic]; change (List.ofFn fun e : Fin I.m => ((base.tail e).val, (base.head e).val)).length = I.m
      simp
    rw [hlen] at h1
    omega
  -- Combine everything into `10 ^ 6 * (I.n + I.m + 1) * w.smallSum ^ 2`!
  set U := (I.n + I.m + 1) * w.smallSum ^ 2
  have h1S : w.ell + 1 ≤ w.smallSum ^ 2 := by
    have h2 : w.smallSum ≤ w.smallSum ^ 2 := by
      calc w.smallSum = w.smallSum * 1 := (Nat.mul_one _).symm
        _ ≤ w.smallSum * w.smallSum := Nat.mul_le_mul_left _ hS_pos
        _ = w.smallSum ^ 2 := (sq _).symm
    omega
  have hW_vol : (30 * W + 140) * Point.volume x ≤ 6 * 10 ^ 5 * U := by
    have h1 : 30 * W + 140 ≤ 740 * w.smallSum := by unfold W; omega
    have h2 : Point.volume x ≤ 810 * (I.n + I.m + 1) * w.smallSum := by
      calc Point.volume x
          ≤ (2 * I.n + 6 * I.m) * cutOverlap (Rpub : ℝ) := hvol
        _ ≤ (6 * (I.n + I.m + 1)) * (135 * w.smallSum) :=
            Nat.mul_le_mul (by omega) (hov_le.trans (Nat.mul_le_mul_left 135 hell_le))
        _ = 810 * (I.n + I.m + 1) * w.smallSum := by ring
    calc (30 * W + 140) * Point.volume x
        ≤ (740 * w.smallSum) * (810 * (I.n + I.m + 1) * w.smallSum) := Nat.mul_le_mul h1 h2
      _ = 599400 * ((I.n + I.m + 1) * (w.smallSum * w.smallSum)) := by ring
      _ = 599400 * U := by rw [← sq]
      _ ≤ 6 * 10 ^ 5 * U := Nat.mul_le_mul_right U (by norm_num)
  have hf_U : f.count ≤ 135 * U := by
    calc f.count ≤ (I.n + I.m) * cutOverlap (Rpub : ℝ) := hf_le
      _ ≤ (I.n + I.m + 1) * (135 * (w.ell + 1)) := Nat.mul_le_mul (by omega) hov_le
      _ ≤ (I.n + I.m + 1) * (135 * w.smallSum ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 135 h1S)
      _ = 135 * U := by unfold U; ring
  have hend_U : NaturalIncidence.Endpoint.work (I.n + I.m, 2 * I.m, []) ≤ 500 * U := by
    calc NaturalIncidence.Endpoint.work (I.n + I.m, 2 * I.m, [])
        ≤ 500 * (I.n + I.m + 1) * (w.ell + 1) := hend
      _ ≤ 500 * (I.n + I.m + 1) * w.smallSum ^ 2 := Nat.mul_le_mul_left _ h1S
      _ = 500 * U := by unfold U; ring
  have h1_U : I.n + I.m + 1 ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ hS_pos)
  have hW_U : W ≤ 22 * U := by
    have : W ≤ 22 * (w.ell + 1) := by unfold W; omega
    calc W ≤ 22 * (w.ell + 1) := this
      _ ≤ 22 * w.smallSum ^ 2 := Nat.mul_le_mul_left 22 h1S
      _ = 22 * (1 * w.smallSum ^ 2) := by ring
      _ ≤ 22 * ((I.n + I.m + 1) * w.smallSum ^ 2) :=
          Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right _ (by omega))
  rw [hcuts_len_eq]
  have hgoal_eq : 10 ^ 6 * (I.n + I.m + 1) * w.smallSum ^ 2 = 10 ^ 6 * U := by unfold U; ring
  rw [hgoal_eq]
  omega

set_option maxHeartbeats 600000 in
-- Large 8-piece assembly over all 6 sub-regions of `compiledRefineRegion`.
/-- Complete assembled good-call cost bound for `compiledRefineRegion`, combining all 6
sub-regions (`Prepare`, `Params`, `setupPrep`, `Setup`, `Trial`, `Readout`). -/
theorem refine_cost_core {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    (E : Evaluator Store) (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (setupReg : VerifiedRegion setupBuild) (A_s e_s : ℕ)
    (liftProv : VerifiedRegion
      (fun y : Setup.FullCtx Store × Selected => (y, Setup.liftProvider E y)))
    (solve : VerifiedRegion (fun y : Store × BlockStep.Packet => (y, BlockStep.answer E y.1 y.2)))
    (A_g e_g A_b e_b : ℕ)
    (hsolve : ∀ (F : Eval.Family) (s : Store) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
      Implements E F s κ W₀ T Hx →
      ∀ {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
        (k : ℕ), BlockWidth I k →
      ∀ {l : ℕ} (i : Fin c.saddle.q) (order : Fiber c.saddle i ≃ Fin l)
        (r : Fin c.saddle.N → ℝ) (v : Fin c.saddle.p → ℝ), c.saddle.Dom r →
        (∑ a, |r a|) + ∑ j, |v j| < cutoff (initialBound c) →
      ∀ (x : BlockStep.Packet), BlockStep.Gathered c k i order r v x →
        ((src c i order).loads = true → 0 < l →
          ∃ (B : Fin F.K) (hw : F.width B = l),
            BlockStep.Calls (S := Store) (F := F) c k κ W₀ i B
              (order.trans (finCongr hw.symm)) r v x) →
      ∀ w : ℕ, x.Bounded w →
        solve.plan.cost (s, x) ≤ BlockStep.stepWork A_b e_b (T x.width x.bits) x w)
    (hlift_empty : ∀ y : Setup.FullCtx Store × Selected,
      (Segments.slice y.1.1.2.2.2 (BlockStep.blockOf y.2)).length = 0 →
      liftProv.plan.cost y ≤ 20)
    (hlift_gb : ∀ y w, BlockStep.GatherBounded w (Setup.inner y) →
      liftProv.plan.cost y ≤ solve.plan.cost (y.1.1.1, BlockStep.packetAt (Setup.inner y)) +
        A_g * (BlockStep.blockSize (Setup.inner y) + 1) *
          (w + 2 ^ (BlockStep.packetAt (Setup.inner y)).fuelH + 1) ^ e_g + 22)
    (paramsReg : VerifiedRegion (fun x : Params.Input => (x, Params.params x))) (A_p e_p : ℕ)
    (hparams : ∀ x : Params.Input, paramsReg.plan.cost x ≤ A_p * x.size ^ e_p)
    (readoutReg : VerifiedRegion StageRegion.Readout.output)
    (hreadout : ∀ x, readoutReg.plan.cost x ≤ StageRegion.Readout.work x)
    (A_setup C_V : ℕ) (hCV1 : 1 ≤ C_V) :
    ∃ (C_ref e_ref : ℕ), 4 ≤ C_ref ∧
      ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (a_hier C_w : ℕ) (w : WideSeeds)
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
        let resReg : VerifiedRegion
          (fun y : Setup.FullCtx Store × Mutable => (y, Residual.residualF E y)) :=
          (Residual.Region.fullRegion E).congr (fun _ => rfl)
        CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg →
        C_price ≤ 2 ^ (10000000 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1)) →
        c.left = r + 1 →
        BlockFlow.Word.Live d τ C_price S c →
        BlockFlow.Word.TrimReady d τ C_price S c q →
        ∀ (hsg : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (q.primal S))
            (Tape.Installed.familyCuts (some f))
            (cutQuality d.R a_hier) (cutOverlap d.R)),
        (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.1 = cuts →
        ∀ (call : Call d (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
          (wData V : ℕ) (m : Mount d (Setup.FullCtx Store) call (ci_blockWidth ci num)),
          let l := m.mounted (Residual.residualF E)
          Setup.Meets call E ci.family ci.store ci.κ ci.W₀ (ci_blockWidth ci num)
            A_s (cutDegree a_hier) w.kappaBits wData V sWords head →
          m.ctx = head.ctx →
          m.n = sWords.n →
          m.slot = Setup.ascSlot call →
          head = headOf m.ctx l m.slot →
          m.Valid (Residual.residualF E) →
          Reads (Setup.liftProvider E) head m.oracle →
          Residual.Fine call l.trial ci.κ ci.W₀ (Setup.ascSize call) (Setup.ascOrder call)
            m.n m.ctx →
          setupReg.plan.cost (ci.store, sWords) ≤
            A_s * (Setup.volume call + 1) * V ^ e_s +
              I.K * ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 →
          0 < pOut.stepAlpha.2 ∧ 0 < pOut.stepH.2 →
          1 ≤ V →
          V ≤ C_V * w.smallSum ^ 2 →
          sWords.n ≤ 2 ^ V →
          sWords.ctxScalars.1.1 = w.unit →
          sWords.ctxScalars.1.2.2 = 4 * w.unit →
          sWords.ctxScalars.2.1.1 = w.unit →
          2 ^ sWords.ctxScalars.2.1.2.1 ≤ 200 * w.smallSum →
          sWords.res.1.1 = sWords.n →
          sWords.res.2.1.1 ≤ 2 ^ V →
          sWords.res.2.1.2.1 ≤ 2 ^ V →
          sWords.res.2.1.2.2 ≤ sWords.n * 2 ^ V →
          sWords.res.2.2.1 = 4 * w.unit →
          sWords.res.2.2.2.2 = 4 * w.unit →
          sWords.fine.1.1 = w.unit →
          sWords.fine.1.2.2 = 4 * w.unit →
          ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊ ≤ 2 ^ V →
          2 * m.n * l.table.1 ≤ 2 ^ V →
          head.fuel * (2 * m.n * ⌈(m.n : ℝ) * priceBound l.trial.U⌉₊) ≤ 2 ^ V →
          ⌈(m.n : ℝ) ^ 2 * ((call.saddle.N : ℝ) + cutoff l.trial.U + l.trial.U)⌉₊ ≤ 2 ^ V →
          (callPlan call ci.arity).bits ≤ 100 * C_V * w.smallSum ^ 2 →
          l.layout.h ≤ 100 * C_V * w.smallSum ^ 2 →
          l.layout.H ≤ 100 * C_V * w.smallSum ^ 2 →
          cutoff l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
          priceBound l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
          l.trial.U ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
          l.precision.M ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
          rate l.trial.U (l.trial.s * l.trial.k) ≤ (2 : ℝ) ^ (100 * C_V * w.smallSum ^ 2) →
          cutOverlap (Rpub : ℝ) ≤ 100 * C_V * w.smallSum ^ 2 →
          ∀ (T_q : ℕ),
            (∀ W b, W ≤ 4 * w.smallSum → b ≤ 4 * w.smallSum → ci.queryWork W b ≤ T_q) →
            (compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost state ≤
              C_ref * (w.reps + 1) *
                (copyStore.plan.cost ci.store +
                  (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) +
                    I.K * (1 + T_q) + 1) *
                  ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                  (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                w.smallSum ^ e_ref := by
  obtain ⟨C_W, e_W, C_T, e_T, hTrial⟩ :=
    trial_width_and_cost E copyStore liftProv solve A_g e_g A_b e_b hsolve hlift_empty hlift_gb
  obtain ⟨C_h, e_h, hHier⟩ := prepare_cost_joint_poly
  let e_ref : ℕ := max (max e_T (max e_h (2 * e_p))) (2 * e_s + 3)
  let C_par : ℕ := A_p * (20 * (A_setup + 100)) ^ e_p
  let C_set : ℕ := A_s * C_V ^ e_s * 5000
  let C_tr : ℕ := C_T * C_V ^ (max e_b e_g + 10)
  let C_ref : ℕ := C_tr + 2 * (C_h * 3 ^ e_h) + C_par + C_set + 10 ^ 7
  refine ⟨C_ref, e_ref, by unfold C_ref; omega, ?_⟩
  intro ci hm Rpub hR2 hRdims hRcurv hE a_hier C_w w hw num base static params cfg C_price c q r
    xs i f I d τ S state cuts pIn pOut sWords head resReg hcfg hCpr hleft hlive htrim hsg hcuts_eq
    call wData V m l hMeets hm_ctx hm_n hm_slot hhead hvalid hreads hresFine hsetup_cost
    hpOut_pos hV1 hV_le hn_le hsc_bits hsc_width hsc_B hsc_fh hres_n hres_M hres_T hres_V hres_b
    hres_w hfine_b hfine_w hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut hprB hU hQM hrate
    hov T_q hTq
  have hS_pos : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hk1 : 1 ≤ ci.arity := (ci_blockWidth ci num).1
  have hI_J : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hIn_le_2m : I.n ≤ 2 * I.m := BlockFlow.Ipm.Nonlinear.Work.size_le d.connected hm
  have hLrat_spec := ratio_L_sqrtEps_le ci hm Rpub hR2 hRdims hRcurv num
  set L_rat := ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)
  have hLrat1 : 1 ≤ L_rat := Nat.mul_pos hLrat_spec.2 (Nat.succ_pos _)
  set D_inst := I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1
  have hD1 : 1 ≤ D_inst := by omega
  have hIm_D : I.m ≤ D_inst := by
    have h1 : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) :=
      Nat.mul_pos (Nat.pow_pos hk1) (by have := Nat.pow_pos (n := 2) hk1; omega)
    have h2 : I.m ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := Nat.le_mul_of_pos_right _ h1
    have h3 : I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) = I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) := by ring
    omega
  have hIK_D : I.K ≤ D_inst := by
    have : I.K ≤ I.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hIKT_D : I.K * T_q ≤ D_inst := by
    have : I.K * T_q ≤ I.K * (1 + T_q) := Nat.mul_le_mul_left _ (by omega)
    omega
  set M_base := copyStore.plan.cost ci.store + D_inst * L_rat + 1
  have hMbase_D : D_inst ≤ M_base := (Nat.le_mul_of_pos_right D_inst hLrat1).trans (by omega)
  have hMbase1 : 1 ≤ M_base := by omega
  have hreps1 : 1 ≤ w.reps + 1 := Nat.succ_pos _
  -- Check range guard and hierarchy flag!
  have hInR : InRange I d.R (q.primal S) :=
    BlockFlow.Word.trimReady_inRange d τ (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      hleft hlive htrim
  have hS_ge_B260 : w.B ^ 260 ≤ S := by
    change w.B ^ 260 ≤ ci.net.U * ci.net.U * w.B ^ 260
    have hU1 : 1 ≤ ci.net.U := Nat.succ_le_of_lt (by exact_mod_cast ci.valid.U_pos)
    have : 1 ≤ ci.net.U * ci.net.U := Nat.mul_pos hU1 hU1
    calc w.B ^ 260 = 1 * w.B ^ 260 := (Nat.one_mul _).symm
      _ ≤ (ci.net.U * ci.net.U) * w.B ^ 260 := Nat.mul_le_mul_right _ this
  have hS_pos_call : 0 < S :=
    lt_of_lt_of_le (Nat.pow_pos (by rw [hw.B_eq]; exact Nat.two_pow_pos _)) hS_ge_B260
  have hB25_eq : ((w.B ^ 25 : ℕ) : ℝ) = dyadicScale d.R ^ 25 := by
    push_cast; rw [hw.B_eq]; unfold dyadicScale
    change ((2 ^ w.ell : ℕ) : ℝ) ^ 25 = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 25
    rw [hw.ell_eq]; push_cast; rfl
  have hB10_eq : ((w.B ^ 10 : ℕ) : ℝ) = dyadicScale d.R ^ 10 := by
    push_cast; rw [hw.B_eq]; unfold dyadicScale
    change ((2 ^ w.ell : ℕ) : ℝ) ^ 10 = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 10
    rw [hw.ell_eq]; push_cast; rfl
  have hguard : rangeGuardOK' state.2.2.2.1.1.2 state.2.2.2.2.1.B25 state.2.2.2.2.1.B10
      state.1.2.1.1 = true := by
    have h1 := rangeGuardOK_of_inRange d (S := S) (B25 := w.B ^ 25) (B10 := w.B ^ 10)
      hS_pos_call hB25_eq hB10_eq q hInR
    change rangeGuardOK' S cfg.B25 cfg.B10 (StageWords.encodePoint q).1 = true
    rw [hcfg.B25, hcfg.B10]
    exact h1
  have hsplit_eq : splitNumerators' I.m S cfg.B25 state.1.2.1.1 =
      List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)) := by
    have h1 := splitNumerators_eq_ofFn d (S := S) (B25 := w.B ^ 25)
      hS_pos_call hB25_eq q
    change splitNumerators' I.m S cfg.B25 (StageWords.encodePoint q).1 = _
    rw [hcfg.B25]
    exact h1
  have hhIn_eq : hierInputOf state =
      (cfg.hierControls, cfg.hierGraph,
        List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)), xs, i) := by
    unfold hierInputOf
    have hm_st : cfg.setupStatic.1.2.1 = I.m := by rw [hcfg.static_dims]
    change (cfg.hierControls, cfg.hierGraph,
      splitNumerators' cfg.setupStatic.1.2.1 S cfg.B25 state.1.2.1.1, xs, i) = _
    rw [hm_st, hsplit_eq]
  obtain ⟨f', j', _, hf'_inv, hf'_nd, _⟩ := invoke_flag_and_nodup d a_hier (q.primal S) hInR xs i
  have hinv_eq : Native.Hierarchy.Prepare.invoke (hierInputOf state) =
      ((1, Impl.Hierarchy.DriverWords.familyWords f', j'), hierInputOf state) := by
    rw [hhIn_eq, hcfg.hierControls, hcfg.hierGraph]
    change Native.Hierarchy.Prepare.invoke
        (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), scaleBits (Rpub : ℝ),
            BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
            2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)), xs, i) =
      ((1, Impl.Hierarchy.DriverWords.familyWords f', j'),
        ((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), scaleBits (Rpub : ℝ),
            BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
            2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)), xs, i) at hf'_inv
    simpa only [hw.ell_eq] using hf'_inv
  have hflag : (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.1 = 1 := by
    rw [hinv_eq]
  have hnodup : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
    have hfeq : Impl.Hierarchy.DriverWords.familyWords f' = cuts := by
      have h1 : (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.1 =
          Impl.Hierarchy.DriverWords.familyWords f' := by
        rw [hinv_eq]
      exact h1.symm.trans hcuts_eq
    intro k
    have hlen : f'.count = f.count := by
      have h1 := congrArg (fun z : Setup.CutWords => z.1.length) hfeq
      have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
        intro b ls; induction ls generalizing b with
        | nil => rfl
        | cons _ _ ih => simp [Segments.endsFrom, ih]
      simp only [Impl.Hierarchy.DriverWords.familyWords, cuts, Segments.encode, hends,
        List.length_ofFn] at h1
      exact h1
    have hrow : (Buckets.row f.rows k).map Fin.val =
        Segments.slice (Impl.Hierarchy.DriverWords.familyWords f') k.val := by
      have h1 := congrArg (fun z : Setup.CutWords => Segments.slice z k.val) hfeq
      have hs2 : Segments.slice cuts k.val = (Buckets.row f.rows k).map Fin.val := by
        unfold cuts Impl.Hierarchy.DriverWords.familyWords
        rw [Segments.slice_encode (by simp [k.isLt])]
        simp
      rw [hs2] at h1
      exact h1.symm
    have hnd_map : ((Buckets.row f.rows k).map Fin.val).Nodup := by
      rw [hrow]
      exact hf'_nd ⟨k.val, hlen.symm ▸ k.isLt⟩
    exact List.Nodup.of_map Fin.val hnd_map
  -- Apply `compiledRefineRegion_cost_good`!
  have htop := compiledRefineRegion_cost_good E copyStore setupBuild setupReg liftProv resReg
    paramsReg readoutReg state hguard hflag
  dsimp only at htop
  rw [hcuts_eq] at htop
  have hm_eq : cfg.setupStatic.1.2.1 = I.m := by rw [hcfg.static_dims]
  have hJ_eq : cfg.setupStatic.1.2.2.1 = I.J := by rw [hcfg.static_dims]
  have hreps_eq : cfg.reps = w.reps := hcfg.reps
  -- Bound each of the 8 summands cleanly!
  -- 1. `state.1.2.1.1.length + 6 * m ≤ 9 * D_inst`
  have hc1 : state.1.2.1.1.length + 6 * cfg.setupStatic.1.2.1 ≤ 9 * M_base := by
    have hlen : state.1.2.1.1.length = I.m + (I.m + I.J) := by
      change (StageWords.encodePoint q).1.length = I.m + (I.m + I.J)
      simp only [StageWords.encodePoint, List.length_ofFn]; rfl
    rw [hlen, hm_eq]
    omega
  -- 2. `Prepare.call.region.plan.cost ≤ C_h * 3^e_h * M_base * w.smallSum^e_ref`
  have ha_le_S : a_hier ≤ w.smallSum := by
    have h1 := hw.unit_ge
    have h2 : cutDegree a_hier + 1 ≤ w.unit :=
      (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ _)).trans h1
    have h3 : a_hier ≤ cutDegree a_hier := by unfold cutDegree; omega
    unfold WideSeeds.smallSum; omega
  have hc2 : Native.Hierarchy.Prepare.call.region.plan.cost (hierInputOf state) ≤
      (C_h * 3 ^ e_h) * 2 * M_base * w.smallSum ^ e_ref := by
    have h1 := hHier d a_hier (q.primal S) hInR xs i
    rw [hhIn_eq, hcfg.hierControls, hcfg.hierGraph]
    have h1' : Native.Hierarchy.Prepare.call.region.plan.cost
        (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), w.ell,
            BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom w.ell,
            2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width w.ell (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)), xs, i) ≤
        C_h * (I.m + 1) * (w.ell + a_hier + 1) ^ e_h := by
      change Native.Hierarchy.Prepare.call.region.plan.cost
        (((cutSize (Rpub : ℝ), BlockFlow.Approx.Level.gameExponent (a_hier + 1), scaleBits (Rpub : ℝ),
            BlockFlow.Ipm.Nonlinear.Native.Hierarchy.inputDenom (scaleBits (Rpub : ℝ)),
            2 ^ BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width (scaleBits (Rpub : ℝ)) (a_hier + 1)),
          Tape.Installed.installedHierarchyBudget d a_hier),
         NaturalIncidence.Endpoint.finiteInput I.G.tail I.G.head,
         List.ofFn (BlockFlow.Ipm.Nonlinear.Native.Hierarchy.numerators d (q.primal S)), xs, i) ≤
        C_h * (I.m + 1) * (scaleBits (Rpub : ℝ) + a_hier + 1) ^ e_h at h1
      simpa only [hw.ell_eq] using h1
    have hsum3 : w.ell + a_hier + 1 ≤ 3 * w.smallSum := by unfold WideSeeds.smallSum at *; omega
    have hpow : (w.ell + a_hier + 1) ^ e_h ≤ 3 ^ e_h * w.smallSum ^ e_ref := by
      calc (w.ell + a_hier + 1) ^ e_h
          ≤ (3 * w.smallSum) ^ e_h := Nat.pow_le_pow_left hsum3 e_h
        _ = 3 ^ e_h * w.smallSum ^ e_h := mul_pow _ _ _
        _ ≤ 3 ^ e_h * w.smallSum ^ e_ref :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega))
    calc _ ≤ C_h * (I.m + 1) * (w.ell + a_hier + 1) ^ e_h := h1'
      _ ≤ C_h * (2 * M_base) * (3 ^ e_h * w.smallSum ^ e_ref) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C_h (by omega)) hpow
      _ = (C_h * 3 ^ e_h) * 2 * M_base * w.smallSum ^ e_ref := by ring
  -- 3. `paramsReg.plan.cost pIn ≤ C_par * M_base * w.smallSum ^ e_ref`
  have hcuts_len_le : cuts.1.length ≤ cutOverlap (Rpub : ℝ) * (I.n + I.m) := by
    have h1 := (sparse_cuts_card_le hsg).1
    have h2 : cuts.1.length = (Tape.Installed.familyCuts (some f)).length := by
      simp only [cuts, Impl.Hierarchy.DriverWords.familyWords, Segments.encode,
        Tape.Installed.familyCuts, List.length_map, Vector.length_toList]
      have hends : ∀ (b : ℕ) (ls : List (List ℕ)), (Segments.endsFrom b ls).length = ls.length := by
        intro b ls; induction ls generalizing b with
        | nil => rfl
        | cons _ _ ih => simp [Segments.endsFrom, ih]
      rw [hends, List.length_ofFn]
    rw [h2, mul_comm]
    exact h1
  have hc3 : paramsReg.plan.cost pIn ≤ C_par * M_base * w.smallSum ^ e_ref := by
    have hleft_le : state.1.1.2.2 ≤ 169 * w.ell := by
      have h1 : state.1.1.2.2 = c.left := rfl
      rw [h1]
      have h2 := hlive.shape.left_le
      change c.left ≤ 169 * scaleBits (Rpub : ℝ) at h2
      rw [← hw.ell_eq] at h2; exact h2
    have hpsz := params_size_le ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
      hcfg hcuts_len_le hleft_le
    have hcd_le : cutDegree a_hier + 1 ≤ w.smallSum := by
      have h1 := hw.unit_ge
      have h2 : cutDegree a_hier + 1 ≤ w.unit :=
        (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ _)).trans h1
      unfold WideSeeds.smallSum; omega
    have hpsz_S : pIn.size ≤ 20 * (A_setup + 100) * w.smallSum ^ 2 := by
      calc pIn.size
          ≤ 20 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1) := hpsz
        _ ≤ 20 * (A_setup + 100) * w.smallSum * w.smallSum :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hcd_le) (by unfold WideSeeds.smallSum; omega)
        _ = 20 * (A_setup + 100) * w.smallSum ^ 2 := by rw [sq]; ring
    calc paramsReg.plan.cost pIn
        ≤ A_p * pIn.size ^ e_p := hparams pIn
      _ ≤ A_p * (20 * (A_setup + 100) * w.smallSum ^ 2) ^ e_p :=
          Nat.mul_le_mul_left A_p (Nat.pow_le_pow_left hpsz_S e_p)
      _ = C_par * w.smallSum ^ (2 * e_p) := by
          unfold C_par; rw [mul_pow, ← pow_mul]; ring
      _ ≤ C_par * 1 * w.smallSum ^ e_ref := by
          rw [Nat.mul_one]
          exact Nat.mul_le_mul_left C_par (Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega))
      _ ≤ C_par * M_base * w.smallSum ^ e_ref :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_par hMbase1)
  -- 4. `setupPrepRegion.plan.cost prepIn ≤ 50000 * M_base * w.smallSum`
  have hov_le : cutOverlap (Rpub : ℝ) ≤ 135 * (w.ell + 1) := by
    have := cutOverlap_le_ell (Rpub : ℝ); rw [← hw.ell_eq] at this; exact this
  have hcuts_flat_le : cuts.2.length ≤ cutOverlap (Rpub : ℝ) * (I.n + I.m) := by
    have h1 := (sparse_cuts_card_le hsg).2
    have h2 : cuts.2.length = ((Tape.Installed.familyCuts (some f)).map Finset.card).sum := by
      simp only [cuts, Impl.Hierarchy.DriverWords.familyWords, Segments.encode,
        Tape.Installed.familyCuts, List.length_flatten, List.map_ofFn, Function.comp_def,
        List.length_map, List.map_map]
      have hvec : (List.ofFn fun i : Fin f.count => (Buckets.row f.rows i).length) =
          f.rows.toList.map (fun r => r.toFinset.card) := by
        apply List.ext_getElem
        · simp
        · intro idx hi hj
          simp only [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList]
          exact (List.toFinset_card_of_nodup (hnodup ⟨idx, by simpa using hi⟩)).symm
      rw [hvec]
    rw [h2, mul_comm]; exact h1
  have hc4 : setupPrepRegion.plan.cost
      (cfg.setupStatic, state.1.2.1, state.1.2.2, cuts, S, pOut,
        cfg.stepScales, cfg.resScales, cfg.fineScales) ≤
      50000 * M_base * w.smallSum := by
    have h1 := setupPrepRegion_cost
      (cfg.setupStatic, state.1.2.1, state.1.2.2, cuts, S, pOut,
        cfg.stepScales, cfg.resScales, cfg.fineScales)
    have hst_len : setupStaticLen cfg.setupStatic ≤ 15 * M_base := by
      unfold setupStaticLen
      have h_ends : cfg.setupStatic.2.1.length = I.m := by rw [hcfg.static_ends]; exact List.length_ofFn
      have h_blks : cfg.setupStatic.2.2.1.length = I.J := by rw [hcfg.static_blocks]; exact List.length_ofFn
      have h_inc1 : cfg.setupStatic.2.2.2.1.1.length = I.n := hcfg.static_inc_length
      have h_inc2 : cfg.setupStatic.2.2.2.1.2.length ≤ 2 * I.m := hcfg.static_inc_flat_len
      have h_coeff : cfg.setupStatic.2.2.2.2.2.1.length = I.m := hcfg.static_coeff.1
      have h_dem : cfg.setupStatic.2.2.2.2.2.2.1.length = I.n := hcfg.static_demand.1
      have h_cap : cfg.setupStatic.2.2.2.2.2.2.2.length = I.m := hcfg.static_cap.1
      omega
    have hstage_len : state.1.2.2.2.1.length = I.m ∧ state.1.2.2.2.2.1.length = I.m ∧
        state.1.2.2.2.2.2.length = I.J := by
      change (StageRegion.encodeBlockStage c.stage).2.1.length = I.m ∧
        (StageRegion.encodeBlockStage c.stage).2.2.1.length = I.m ∧
        (StageRegion.encodeBlockStage c.stage).2.2.2.length = I.J
      exact ⟨List.length_ofFn, List.length_ofFn, List.length_ofFn⟩
    have hcuts_S : cuts.1.length + cuts.2.length ≤ 1000 * M_base * w.smallSum := by
      have h1 : cutOverlap (Rpub : ℝ) * (I.n + I.m) ≤ (135 * w.smallSum) * (3 * M_base) :=
        Nat.mul_le_mul (hov_le.trans (Nat.mul_le_mul_left 135 (by unfold WideSeeds.smallSum; omega)))
          (by omega)
      have h2 : (135 * w.smallSum) * (3 * M_base) = 405 * (M_base * w.smallSum) := by ring
      have h3 : 1000 * M_base * w.smallSum = 1000 * (M_base * w.smallSum) := by ring
      omega
    have hn_eq : cfg.setupStatic.1.1 = I.n := by rw [hcfg.static_dims]
    have hM_S : M_base ≤ M_base * w.smallSum := Nat.le_mul_of_pos_right _ hS_pos
    have h50k : 50000 * M_base * w.smallSum = 50000 * (M_base * w.smallSum) := by ring
    have h1k : 1000 * M_base * w.smallSum = 1000 * (M_base * w.smallSum) := by ring
    dsimp only at h1
    rw [hn_eq, hm_eq, hJ_eq, hstage_len.1, hstage_len.2.1, hstage_len.2.2] at h1
    omega
  -- 5. `setupReg.plan.cost (ci.store, sWords) ≤ (C_set + 1) * M_base * w.smallSum ^ e_ref`
  have hc5 : setupReg.plan.cost (ci.store, sWords) ≤ (C_set + 1) * M_base * w.smallSum ^ e_ref := by
    have hvol := setup_volume_le call
    have hN_eq : call.saddle.N = 2 * I.m + I.J := by have h := Setup.card_N call; dsimp only [I]; omega
    have hvol_le : Setup.volume call + 1 ≤ 5000 * M_base * w.smallSum := by
      change Setup.volume call ≤ I.n + I.m + I.J + I.K + (I.n + 5 * I.m) * cutOverlap (Rpub : ℝ) +
        call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1) at hvol
      have h1 : (I.n + 5 * I.m) * cutOverlap (Rpub : ℝ) ≤ (7 * M_base) * (135 * w.smallSum) :=
        Nat.mul_le_mul (by omega) (hov_le.trans (Nat.mul_le_mul_left 135 (by unfold WideSeeds.smallSum; omega)))
      have h2 : call.saddle.N * (2 * cutOverlap (Rpub : ℝ) + 1) ≤ (3 * M_base) * (271 * w.smallSum) := by
        have hS_ell : w.ell + 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
        exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : (7 * M_base) * (135 * w.smallSum) = 945 * (M_base * w.smallSum) := by ring
      have h4 : (3 * M_base) * (271 * w.smallSum) = 813 * (M_base * w.smallSum) := by ring
      have h5 : 5000 * M_base * w.smallSum = 5000 * (M_base * w.smallSum) := by ring
      have hM_S : M_base ≤ M_base * w.smallSum := Nat.le_mul_of_pos_right _ hS_pos
      omega
    have hV_pow : V ^ e_s ≤ C_V ^ e_s * w.smallSum ^ (2 * e_s) := by
      calc V ^ e_s ≤ (C_V * w.smallSum ^ 2) ^ e_s := Nat.pow_le_pow_left hV_le e_s
        _ = C_V ^ e_s * w.smallSum ^ (2 * e_s) := by rw [mul_pow, ← pow_mul]
    have hTq_f : ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 ≤ T_q := by
      rw [hfine_w, hfine_b]
      exact hTq _ _ (by unfold WideSeeds.smallSum; omega) (by unfold WideSeeds.smallSum; omega)
    have hK_T : I.K * ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 ≤ M_base * w.smallSum ^ e_ref := by
      have h1 : I.K * ci.queryWork sWords.fine.1.2.2 sWords.fine.1.1 ≤ I.K * T_q :=
        Nat.mul_le_mul_left I.K hTq_f
      have h2 : I.K * T_q ≤ M_base := hIKT_D.trans hMbase_D
      exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS_pos))
    have hpart1 : A_s * (Setup.volume call + 1) * V ^ e_s ≤ C_set * M_base * w.smallSum ^ e_ref := by
      calc A_s * (Setup.volume call + 1) * V ^ e_s
          ≤ A_s * (5000 * M_base * w.smallSum) * (C_V ^ e_s * w.smallSum ^ (2 * e_s)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left A_s hvol_le) hV_pow
        _ = C_set * M_base * (w.smallSum ^ (2 * e_s) * w.smallSum) := by unfold C_set; ring
        _ = C_set * M_base * w.smallSum ^ (2 * e_s + 1) := by rw [← pow_succ]
        _ ≤ C_set * M_base * w.smallSum ^ e_ref :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega))
    have hadd : (C_set + 1) * M_base * w.smallSum ^ e_ref =
        C_set * M_base * w.smallSum ^ e_ref + M_base * w.smallSum ^ e_ref := by ring
    omega
  -- 6. `copyStore.plan.cost head.ctx.1.1 ≤ M_base`
  have hc6 : copyStore.plan.cost head.ctx.1.1 ≤ M_base := by
    rw [hMeets.1]; omega
  -- 7. `Trial.trialRegion` bound via `hTrial`!
  have hc7 : (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
      ((head, 2 * cfg.reps, head.width), (i + (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.2, xs)) ≤
      C_tr * (w.reps + 1) * M_base * w.smallSum ^ e_ref := by
    have h1 := (hTrial ci hm Rpub hR2 hRdims hRcurv hE a_hier A_setup C_w w hw call
      A_s (cutDegree a_hier) wData V sWords head m rfl hMeets hm_ctx hm_n hm_slot hhead hvalid
      hreads hresFine C_V hCV1 hV1 hV_le hn_le hsc_bits hsc_width hsc_B hsc_fh hres_n
      hres_M hres_T hres_V hres_b hres_w hP_le htab_le hfuelP_le hcw_le hcbits hlh hlH hcut
      hprB hU hQM hrate hov T_q hTq).2
      (i + (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.2) xs
    rw [hreps_eq]
    calc _ ≤ C_T * C_V ^ (max e_b e_g + 10) * (w.reps + 1) * M_base * w.smallSum ^ e_T := h1
      _ ≤ C_tr * (w.reps + 1) * M_base * w.smallSum ^ e_ref :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega))
  -- 8. `Readout` branch bound via `readout_branch_cost_le`!
  set tOut := Engine.FlagRetry.reservedOutput
    (Trial.attempt (Setup.liftProvider E) (Residual.residualF E))
    ((head, 2 * cfg.reps, head.width),
      (i + (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.2, xs))
  have hc8 : (if tOut.1.2 = 1 then
        readoutStaticCopy.plan.cost cfg.readoutStatic +
        (3 * (2 * cfg.setupStatic.1.2.1 + cfg.setupStatic.1.2.2.1) + 4) +
        (3 * (cuts.1.length + cfg.setupStatic.1.2.2.1) + 4) +
        readoutReg.plan.cost
          (cfg.readoutStatic, state.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
            extractPrimalWords' cfg.setupStatic.1.2.1 cfg.setupStatic.1.2.2.1 tOut.1.1,
            extractPriceWords' cuts.1.length cfg.setupStatic.1.2.2.1 tOut.1.1)
      else 0) ≤ 4 * 10 ^ 6 * M_base * w.smallSum ^ e_ref := by
    split_ifs with ht
    · rw [hm_eq, hJ_eq]
      have hr1 := hreadout (cfg.readoutStatic, state.1.2.1, cuts,
        (S, pOut.n, pOut.stepAlpha, pOut.stepH),
        extractPrimalWords' I.m I.J tOut.1.1, extractPriceWords' cuts.1.length I.J tOut.1.1)
      have hr2 := readout_branch_cost_le ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw
        base cfg hcfg q f hsg hnodup S pOut.n pOut.stepAlpha pOut.stepH
        hpOut_pos.1 hpOut_pos.2 tOut.1.1
      have h1 : 10 ^ 6 * (I.n + I.m + 1) * w.smallSum ^ 2 ≤
          4 * 10 ^ 6 * M_base * w.smallSum ^ e_ref := by
        have hnm : I.n + I.m + 1 ≤ 4 * M_base := by omega
        have hp2 : w.smallSum ^ 2 ≤ w.smallSum ^ e_ref :=
          Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega)
        calc 10 ^ 6 * (I.n + I.m + 1) * w.smallSum ^ 2
            ≤ 10 ^ 6 * (4 * M_base) * w.smallSum ^ e_ref :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm) hp2
          _ = 4 * 10 ^ 6 * M_base * w.smallSum ^ e_ref := by ring
      change readoutStaticCopy.plan.cost cfg.readoutStatic +
        (3 * (2 * I.m + I.J) + 4) + (3 * (cuts.1.length + I.J) + 4) +
        readoutReg.plan.cost _ ≤ _
      exact ((Nat.add_le_add_left hr1 _).trans hr2).trans h1
    · exact Nat.zero_le _
  -- Combine all 8 bounds cleanly!
  set U_fin := (w.reps + 1) * M_base * w.smallSum ^ e_ref
  have hUfin1 : 1 ≤ U_fin := Nat.mul_pos (Nat.mul_pos hreps1 hMbase1) (Nat.one_le_pow _ _ hS_pos)
  have hM_to_U : M_base ≤ U_fin := by
    unfold U_fin
    calc M_base = 1 * M_base * 1 := by ring
      _ ≤ (w.reps + 1) * M_base * w.smallSum ^ e_ref :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hreps1) (Nat.one_le_pow _ _ hS_pos)
  have hMS_to_U : M_base * w.smallSum ≤ U_fin := by
    unfold U_fin
    calc M_base * w.smallSum = 1 * M_base * w.smallSum ^ 1 := by ring
      _ ≤ (w.reps + 1) * M_base * w.smallSum ^ e_ref :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hreps1)
            (Nat.pow_le_pow_right hS_pos (by unfold e_ref; omega))
  have hMSe_to_U : M_base * w.smallSum ^ e_ref ≤ U_fin := by
    unfold U_fin
    calc M_base * w.smallSum ^ e_ref = 1 * M_base * w.smallSum ^ e_ref := by ring
      _ ≤ (w.reps + 1) * M_base * w.smallSum ^ e_ref :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hreps1)
  have hgoal_eq : C_ref * (w.reps + 1) *
      (copyStore.plan.cost ci.store +
        (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
        ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
        (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
      w.smallSum ^ e_ref = C_ref * U_fin := by
    unfold U_fin M_base D_inst L_rat; ring
  rw [hgoal_eq]
  have hcoeff_sum : (9 + 2 * (C_h * 3 ^ e_h) + C_par + 50000 + (C_set + 1) + 1 + C_tr +
      4 * 10 ^ 6 + 100) ≤ C_ref := by
    unfold C_ref; omega
  have hcomb :
      9 * U_fin + (C_h * 3 ^ e_h) * 2 * U_fin + C_par * U_fin + 50000 * U_fin +
      (C_set + 1) * U_fin + U_fin + C_tr * U_fin + 4 * 10 ^ 6 * U_fin + 100 * U_fin ≤
      C_ref * U_fin := by
    have hlhs : 9 * U_fin + (C_h * 3 ^ e_h) * 2 * U_fin + C_par * U_fin + 50000 * U_fin +
        (C_set + 1) * U_fin + U_fin + C_tr * U_fin + 4 * 10 ^ 6 * U_fin + 100 * U_fin =
        (9 + 2 * (C_h * 3 ^ e_h) + C_par + 50000 + (C_set + 1) + 1 + C_tr + 4 * 10 ^ 6 + 100) *
          U_fin := by ring
    rw [hlhs]
    exact Nat.mul_le_mul_right U_fin hcoeff_sum
  have h1' : state.1.2.1.1.length + 6 * cfg.setupStatic.1.2.1 ≤ 9 * U_fin :=
    hc1.trans (Nat.mul_le_mul_left 9 hM_to_U)
  have h2' : Native.Hierarchy.Prepare.call.region.plan.cost (hierInputOf state) ≤
      (C_h * 3 ^ e_h) * 2 * U_fin :=
    hc2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left ((C_h * 3 ^ e_h) * 2) hMSe_to_U)
  have h3' : paramsReg.plan.cost pIn ≤ C_par * U_fin :=
    hc3.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left C_par hMSe_to_U)
  have h4' : setupPrepRegion.plan.cost
      (cfg.setupStatic, state.1.2.1, state.1.2.2, cuts, S, pOut,
        cfg.stepScales, cfg.resScales, cfg.fineScales) ≤ 50000 * U_fin :=
    hc4.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 50000 hMS_to_U)
  have h5' : setupReg.plan.cost (ci.store, sWords) ≤ (C_set + 1) * U_fin :=
    hc5.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (C_set + 1) hMSe_to_U)
  have h6' : copyStore.plan.cost head.ctx.1.1 ≤ U_fin := hc6.trans hM_to_U
  have h7' : (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
      ((head, 2 * cfg.reps, head.width),
        (i + (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.2, xs)) ≤ C_tr * U_fin := by
    simpa only [U_fin, Nat.mul_assoc] using hc7
  have h8' : (if tOut.1.2 = 1 then
        readoutStaticCopy.plan.cost cfg.readoutStatic +
        (3 * (2 * cfg.setupStatic.1.2.1 + cfg.setupStatic.1.2.2.1) + 4) +
        (3 * (cuts.1.length + cfg.setupStatic.1.2.2.1) + 4) +
        readoutReg.plan.cost
          (cfg.readoutStatic, state.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
            extractPrimalWords' cfg.setupStatic.1.2.1 cfg.setupStatic.1.2.2.1 tOut.1.1,
            extractPriceWords' cuts.1.length cfg.setupStatic.1.2.2.1 tOut.1.1)
      else 0) ≤ 4 * 10 ^ 6 * U_fin := by
    have h46 : 4 * 10 ^ 6 * M_base * w.smallSum ^ e_ref ≤ 4 * 10 ^ 6 * U_fin := by
      calc 4 * 10 ^ 6 * M_base * w.smallSum ^ e_ref
          = (4 * 10 ^ 6) * (M_base * w.smallSum ^ e_ref) := by ring
        _ ≤ (4 * 10 ^ 6) * U_fin := Nat.mul_le_mul_left _ hMSe_to_U
    exact hc8.trans h46
  have h100' : 100 ≤ 100 * U_fin := Nat.le_mul_of_pos_right 100 hUfin1
  change (compiledRefineRegion E copyStore setupBuild setupReg liftProv resReg paramsReg readoutReg).plan.cost state ≤
    state.1.2.1.1.length + 6 * cfg.setupStatic.1.2.1 +
    Native.Hierarchy.Prepare.call.region.plan.cost (hierInputOf state) +
    paramsReg.plan.cost pIn +
    setupPrepRegion.plan.cost (cfg.setupStatic, state.1.2.1, state.1.2.2, cuts, S, pOut,
      cfg.stepScales, cfg.resScales, cfg.fineScales) +
    setupReg.plan.cost (ci.store, sWords) +
    copyStore.plan.cost head.ctx.1.1 +
    (Trial.trialRegion (copyFullCtxRegion copyStore) liftProv resReg).plan.cost
      ((head, 2 * cfg.reps, head.width),
        (i + (Native.Hierarchy.Prepare.invoke (hierInputOf state)).1.2.2, xs)) +
    (if tOut.1.2 = 1 then
      readoutStaticCopy.plan.cost cfg.readoutStatic +
      (3 * (2 * cfg.setupStatic.1.2.1 + cfg.setupStatic.1.2.2.1) + 4) +
      (3 * (cuts.1.length + cfg.setupStatic.1.2.2.1) + 4) +
      readoutReg.plan.cost
        (cfg.readoutStatic, state.1.2.1, cuts, (S, pOut.n, pOut.stepAlpha, pOut.stepH),
          extractPrimalWords' cfg.setupStatic.1.2.1 cfg.setupStatic.1.2.2.1 tOut.1.1,
          extractPriceWords' cuts.1.length cfg.setupStatic.1.2.2.1 tOut.1.1)
    else 0) + 100 at htop
  omega

end BlockFlow.Word.Program.RefineRegion.RefineCostCore
