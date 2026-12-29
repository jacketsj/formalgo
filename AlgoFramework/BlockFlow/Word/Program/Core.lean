import BlockFlow.Word.Program.RefineRegion
import BlockFlow.Word.Program.Core.StageRegions
import BlockFlow.Word.Program.Core.Pipeline
import MachineKit.Wide.Simulator
import MachineKit.Wide.Extraction
import MachineKit.WordOutputTime
import Engine.WordMetric

/-!
# WP6: two-stage wide-interpreter pipeline and generic core theorem (`T-core`)

Mirrors `BlockFlow/MaxFlow/Public/{Pipeline,Execute,Work,Trials,Width}.lean` for an
arbitrary `CoreProvider α Store` (so WP7 instantiates `T-core` directly for `T-lin`,
`T-quad`, `T-pow`, and the subproblem of `T-high` without duplicating the solver pipeline).

## Two-stage wide-interpreter architecture

1. **Stage 0 (Small-word front, `m = 0` shortcut, schedule, and binary bank seeding):**
   - Reads the flat raw stream `Code.encode (PublicInput.encode x)` and binary tape `xs`,
   - Calls `P.frontRegion` to obtain `(ParsedCore, Store)`,
   - If `m = 0`, invokes `emptyEdge_region` directly in `O(n + 1)` time (certifying `AcceptsDual`),
   - Otherwise computes the monomial wide widths `(L_solve, L_check)`, step clocks
     `(T_solve, T_check)`, and startup seed exponents `(ell, U_unit, a_κ, ...)`, and seeds
     the Stage 1 wide VM bank (`MachineKit.Wide.seed`) with `B = 2^ell`, `Z = 2^U_unit`,
     `K_pow = 2^a_κ` written directly as binary words (Rule 6).
2. **Stage 1 (Producer wide VM — `Engine.Wide.VM.region` with hard clock `T_solve`):**
   - Executes `wideStartup` + `StageRegion.stageLoop_region` (with `compiledRefine`),
   - Always halts within `T_solve * (VM.fee + 2) + 2` small-word steps on EVERY tape (good or bad!),
   - On every good tape (probability `≥ 1 - 1 / R^a`), runs exact by `MachineKit.Wide.extract`
     and `MachineKit.Wide.execute`, returning `stopped = 1` and the accepting Stage 1 `Exit.Reply`.
3. **Stage 2 (Independent verifier wide VM — `Engine.Wide.VM.region` with clock `T_check`):**
   - If Stage 1 did not halt with `acceptFlag = 1`, emits `(0, 1, [], [])` immediately,
   - Otherwise clamps Stage 1's candidate `(flowOut, priceW)` to `< 2^L_solve` and lengths
     `(m, k)`, and runs `wideCheckPrep` + `Exit.exit_region E` (with the real `collapse` map),
   - `Exit.Ready` holds UNCONDITIONALLY on every clamped candidate, so Stage 2 ALWAYS halts
     within `T_check` wide steps and `Exit.exit_sound` + `BlockInstance.restoreWith_certified`
     guarantees UNCONDITIONAL soundness on every tape!
   - On every good tape, idempotence (`wideCheckPrep_idempotent`) guarantees Stage 2 accepts.
4. **Stage 3 (Small-word output codec & logarithmic width):**
   - Decodes `(flag, μ, flows, prices)` from Stage 2's bank with fixed-exponent cap
     `(2 * R) ^ (E_out a)` (polynomial in `inputMetric t` since `bits.factor ≥ 1`),
   - `WordMetric.wordSize_le` yields `program.wordSize t ≤ B * logScale t.input`,
   - Assembles `Formalgo.Algorithms.BlockConvexFlow.Word.Witness` and `tCore`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program

open Engine Engine.Library Engine.FixedGrid Engine.Wide
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.BlockInstance BlockFlow.Ipm BlockFlow.Ipm.Nonlinear
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open scoped ENNReal

/-! ## 1. Unconditional wide-VM step cost bound -/

/-- Every tick of `VM.binaryArithmetic` costs `O((L + 1)^2)` on ANY bank state (even on
bad tapes where the simulated program does not halt within `T` steps). -/
theorem wideVM_unconditional_cost (x : VM.State) :
    (VM.region VM.binaryArithmetic).plan.cost x ≤
      VM.fuel x * (300 * (VM.width x.1 + 1) ^ 2 + 10 * VM.width x.1 + 30) + 1 := by
  have hstep : ∀ y : VM.State,
      (VM.stepCode VM.binaryArithmetic).plan.cost y + 2 ≤
        300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30 := by
    intro y
    set L := VM.width y.1
    rw [VM.step_cost]
    set args := (VM.arguments y).1
    have hL : args.2.2.1 = L := rfl
    have hl1 : args.2.2.2.1.length = L := VM.read_length _
    have hl2 : args.2.2.2.2.length = L := VM.read_length _
    have hdisp : VM.binaryArithmetic.code.plan.cost args =
        1 + (VM.dispatchRegion VM.mulProvider VM.divProvider).plan.cost args + (3 * L + 5) := by
      change (VM.code VM.mulProvider VM.divProvider).plan.cost args = _
      rw [VM.dispatch_work, hL]
    let U := 240 * (L + 1) ^ 2 + 20 * L + 20
    have hraw : (VM.dispatchRegion VM.mulProvider VM.divProvider).plan.cost args ≤ U + 7 := by
      refine VM.dispatch_region_le VM.mulProvider VM.divProvider args U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro _; rw [VM.literal_region_work, hL]; dsimp only [U]; omega
      · intro _
        rw [VM.operand_region_work]
        have h := Bits.addCost (VM.arithmeticPair args)
        change Bits.addRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) ≤
          3 * args.2.2.2.1.length + 9 at h
        rw [hl1] at h
        dsimp only [U]
        change 1 + Bits.addRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) + 1 ≤ _
        omega
      · intro _
        rw [VM.operand_region_work]
        have h := Bits.subCost (VM.arithmeticPair args)
        change Bits.subRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) ≤
          3 * args.2.2.2.1.length + 9 at h
        rw [hl1] at h
        dsimp only [U]
        change 1 + Bits.subRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) + 1 ≤ _
        omega
      · intro _
        rw [VM.operand_region_work]
        have h := Bits.mulCost (VM.arithmeticPair args)
        change Bits.mulRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) ≤
          40 * (args.2.2.2.1.length + 1) ^ 2 at h
        rw [hl1] at h
        dsimp only [U]
        change 1 + Bits.mulRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) + 1 ≤ _
        nlinarith only [h]
      · intro _
        rw [VM.operand_region_work]
        have h := Bits.divCost (VM.arithmeticPair args)
        change Bits.divRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) ≤
          60 * (args.2.2.2.1.length + args.2.2.2.2.length + 1) ^ 2 at h
        rw [hl1, hl2] at h
        have hsq : 60 * (L + L + 1) ^ 2 ≤ 240 * (L + 1) ^ 2 := by nlinarith
        dsimp only [U]
        change 1 + Bits.divRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) + 1 ≤ _
        omega
      · intro _
        rw [VM.operand_region_work]
        have h := Bits.lessCost (VM.arithmeticPair args)
        change Bits.lessRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) ≤
          6 * args.2.2.2.1.length + 13 at h
        rw [hl1] at h
        dsimp only [U]
        change 1 + Bits.lessRegion.plan.cost (args.2.2.2.1, args.2.2.2.2) + 1 ≤ _
        omega
      · intro _
        rw [VM.equality_region_work, hl1]
        dsimp only [U]; omega
      · rw [VM.copy_region_work]; dsimp only [U]; omega
    rw [hdisp]
    dsimp only [U] at hraw
    nlinarith only [hraw]
  suffices h : ∀ k (y : VM.State),
      Countdown.charge VM.flag (VM.step VM.binaryArithmetic)
        (VM.stepCode VM.binaryArithmetic).plan.cost k y ≤
        k * (300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30) + 1 from
    h (VM.fuel x) x
  intro k
  induction k with
  | zero =>
    intro y
    simp [Countdown.charge]
  | succ k ih =>
    intro y
    rw [Countdown.charge]
    split_ifs
    · have hs := hstep y
      have hih := ih (VM.step VM.binaryArithmetic y)
      change Countdown.charge VM.flag (VM.step VM.binaryArithmetic)
          (VM.stepCode VM.binaryArithmetic).plan.cost k (VM.step VM.binaryArithmetic y) ≤
        k * (300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30) + 1 at hih
      have hmul : (k + 1) * (300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30) =
          (300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30) +
          k * (300 * (VM.width y.1 + 1) ^ 2 + 10 * VM.width y.1 + 30) := by ring
      omega
    · omega

/-! ## 2. Inner Stage 1 and Stage 2 wide `VerifiedRegion`s -/

section InnerWide

variable {Store : Type}
  [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
  [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
  [ClonePlan Store] [RawMetricPlan.Measure Store]

/-- Stage 1 wide source function: `wideStartup` followed by `StageRegion.Loop.output`,
returning `(acceptFlag, exitReply)`. -/
noncomputable def stage1Fn (E : Evaluator Store)
    (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
    (inp : Stage1Input Store) : Stage1Output :=
  let dec := Loop.output E (compiledRefine E setupBuild) (wideStartup inp)
  if dec.1 = 2 then (1, dec.2.1) else (0, emptyReply)

/-- Compiled Stage 1 wide `VerifiedRegion` (to be compiled to a portable `Prog` for
`MachineKit.Wide`). -/
theorem stage1_region (E : Evaluator Store)
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (measureStore : VerifiedRegion (fun s : Store => (s, RawMetricPlan.measure s))) :
    ∃ (setupBuild : Store × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx Store))
      (R1 : VerifiedRegion (stage1Fn E setupBuild))
      (A_setup C_w C1 e1 : ℕ),
      ∀ (a : ℕ) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (w : WideSeeds) (hw : SeedsValid a A_setup C_w Rpub ci.κ ci.W₀ w),
        let g : ArcRowsWords.Input :=
          (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))
        ∀ (num : ci.inst.G.Hub ≃ Fin (collapseGraph g).1),
          (∀ u : Fin ci.net.n,
            (collapseGraph g).2.getD u.val 0 = (ci.inst.G.collapseWith num u).val) →
          let I := ci.inst.joinWith ci.net.startFlow num
          ∃ (tapeNeed : ℕ) (goodTape : List (Fin 2) → Prop),
            tapeNeed ≤ C1 * (w.reps + 1) *
              (I.n + I.m * ci.arity + I.K + 1) *
              ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
              (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
              (w.ell + w.unit + w.kappaBits + w.widthBase + 1) ^ e1 ∧
            (∀ N : ℕ, tapeNeed ≤ N →
              ENNReal.ofReal (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
                (fun bs => ¬ goodTape (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
                ENNReal.ofReal (1 / (Rpub : ℝ) ^ a)) ∧
            (∀ (bits : List (Fin 2)), tapeNeed ≤ bits.length → goodTape bits →
              ∀ (T_q : ℕ),
                (∀ W b, W ≤ C1 * w.smallSum → b ≤ C1 * w.smallSum →
                  ci.queryWork W b ≤ T_q) →
                let xs := bits.map Fin.val
                let inp : Stage1Input Store := (ci.toParsed Rpub, w, ci.store, xs)
                C1 * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e1 ≤
                    w.metricCap →
                let out := stage1Fn E setupBuild inp
                out.1 = 1 ∧
                Exit.flag out.2 = 1 ∧
                (∃ x1 : Exit.Call,
                  out.2 = (Exit.exitRun E (ci.store, x1)).2 ∧
                  ExitStaticMatch x1.1
                    (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.1 ∧
                  x1.2.1 = (wideCheckPrep (ci.toParsed Rpub, w, ci.store, [], [])).2.2.1 ∧
                  Exit.collapse x1 = List.range x1.1.1.1) ∧
                R1.plan.cost inp ≤
                  C1 * (w.reps + 1) *
                    (copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
                      (ci.net.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
                      ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
                      (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1) *
                    w.smallSum ^ e1 +
                  C1 * w.fuel * (xs.length + 1)) := by
  obtain ⟨R_st, C_st, e_st, h_st⟩ := wideStartup_region (Store := Store)
  obtain ⟨setupBuild, R_loop, A_setup, C_w, C_loop, e_loop, h_loop⟩ :=
    stageLoop_good_replay_and_cost E copyStore measureStore
  let R1 : VerifiedRegion (stage1Fn E setupBuild) :=
    ((R_st.thenDo R_loop).thenDo CoreStages.stage1PostRegion).congr (fun _ => rfl)
  let C1 := C_loop + 10 * C_st + 20
  let e1 := max e_loop e_st
  refine ⟨setupBuild, R1, A_setup, C_w, C1, e1, ?_⟩
  intro a ci hm Rpub hR2 hRdims hRcurv hE w hw g num hcol I
  obtain ⟨tapeNeed, goodTape, htape, hfrac, hgood⟩ :=
    h_loop a ci hm Rpub hR2 hRdims hRcurv hE w hw num hcol
  have hS1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have he_loop : e_loop ≤ e1 := le_max_left _ _
  have he_st : e_st ≤ e1 := le_max_right _ _
  have hpow_loop : w.smallSum ^ e_loop ≤ w.smallSum ^ e1 :=
    Nat.pow_le_pow_right hS1 he_loop
  have hpow_st : w.smallSum ^ e_st ≤ w.smallSum ^ e1 :=
    Nat.pow_le_pow_right hS1 he_st
  refine ⟨tapeNeed, goodTape, ?_, hfrac, ?_⟩
  · calc
      tapeNeed ≤ C_loop * (w.reps + 1) *
          (I.n + I.m * ci.arity + I.K + 1) *
          ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
          (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
          w.smallSum ^ e_loop := htape
      _ ≤ C1 * (w.reps + 1) *
          (I.n + I.m * ci.arity + I.K + 1) *
          ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
          (Nat.sqrt (ci.net.U / ci.net.eps) + 1) *
          w.smallSum ^ e1 := by
        refine Nat.mul_le_mul ?_ hpow_loop
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  · intro bits hlen hgb T_q hTq xs inp hcap
    have hTq' : ∀ W b, W ≤ C_loop * w.smallSum → b ≤ C_loop * w.smallSum →
        ci.queryWork W b ≤ T_q := fun W b hW hb =>
      hTq W b (hW.trans (Nat.mul_le_mul_right _ (by omega)))
        (hb.trans (Nat.mul_le_mul_right _ (by omega)))
    have hbase1 : 1 ≤ inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale := by
      unfold WideSeeds.baseScale; omega
    have hcap' : C_loop * (inputMetric (ci.toParsed Rpub, ci.store, xs) + w.baseScale) ^ e_loop ≤
        w.metricCap := by
      refine le_trans ?_ hcap
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hbase1 he_loop)
    obtain ⟨hdec2, hflag1, hex, hloopCost⟩ := hgood bits hlen hgb T_q hTq' hcap'
    have hout_eq : stage1Fn E setupBuild inp = (1, (Loop.output E (compiledRefine E setupBuild)
        (wideStartup inp)).2.1) := by
      unfold stage1Fn
      rw [if_pos hdec2]
    refine ⟨by rw [hout_eq], by rw [hout_eq]; exact hflag1, by rw [hout_eq]; exact hex, ?_⟩
    dsimp only [R1]
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost]
    have hst := h_st inp
    have hpost := CoreStages.stage1Post_cost
      (Loop.output E (compiledRefine E setupBuild) (wideStartup inp))
    have hIn : I.n ≤ ci.net.n := ci.inst.G.joinedWith_size num hm
    have hJ : ci.J ≤ ci.net.m := by
      have hcard := Fintype.card_le_of_surjective ci.group ci.onto
      simpa using hcard
    have hIm : I.m = ci.net.m := rfl
    have hIK : I.K = ci.K := rfl
    have harity : 1 ≤ ci.arity := le_max_left _ _
    have hD1 : 1 ≤ (ci.Lnum + ci.Lden - 1) / ci.Lden := by
      have h1 := ci.Lden_pos
      have h2 := ci.L_one_le
      exact (Nat.le_div_iff_mul_le h1).mpr (by omega)
    have hsq1 : 1 ≤ Nat.sqrt (ci.net.U / ci.net.eps) + 1 := Nat.succ_pos _
    have hreps1 : 1 ≤ w.reps + 1 := Nat.succ_pos _
    have hpow1 : 1 ≤ w.smallSum ^ e1 := Nat.one_le_pow _ _ hS1
    set B := ci.net.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1
    set M := copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
      B * ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hB_ge : ci.net.n + I.m + I.K + 1 ≤ B := by
      have h1 : 1 ≤ ci.arity ^ 2 * (ci.arity ^ 2 + T_q) := by
        have ha2 : 1 ≤ ci.arity ^ 2 := Nat.one_le_pow _ _ harity
        exact Nat.mul_pos ha2 (Nat.lt_of_lt_of_le ha2 (Nat.le_add_right _ _))
      have h2 : I.m ≤ I.m * (ci.arity ^ 2 * (ci.arity ^ 2 + T_q)) :=
        Nat.le_mul_of_pos_right _ h1
      have h3 : I.K ≤ I.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [B]; rw [Nat.mul_assoc]; omega
    have hB_le_M : B ≤ M := by
      have h1 : 1 ≤ ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
          (Nat.sqrt (ci.net.U / ci.net.eps) + 1) := Nat.mul_pos hD1 hsq1
      have h2 : B ≤ B * (((ci.Lnum + ci.Lden - 1) / ci.Lden) *
          (Nat.sqrt (ci.net.U / ci.net.eps) + 1)) := Nat.le_mul_of_pos_right _ h1
      dsimp only [M]; rw [Nat.mul_assoc]; omega
    have hst_len : (ci.toParsed Rpub).n + (ci.toParsed Rpub).m + (ci.toParsed Rpub).J +
        (ci.toParsed Rpub).K + (ci.toParsed Rpub).edges.length +
        (ci.toParsed Rpub).demands.length + (ci.toParsed Rpub).blocks.length + 1 ≤ 8 * B := by
      have hn : (ci.toParsed Rpub).n = ci.net.n := rfl
      have hm' : (ci.toParsed Rpub).m = ci.net.m := rfl
      have hJ' : (ci.toParsed Rpub).J = ci.J := rfl
      have hK' : (ci.toParsed Rpub).K = ci.K := rfl
      have hel : (ci.toParsed Rpub).edges.length = ci.net.m := List.length_ofFn
      have hdl : (ci.toParsed Rpub).demands.length = ci.net.n := List.length_ofFn
      have hbl : (ci.toParsed Rpub).blocks.length = ci.J := List.length_ofFn
      rw [hn, hm', hJ', hK', hel, hdl, hbl]
      omega
    have hst_le : R_st.plan.cost inp ≤ (8 * C_st) * (w.reps + 1) * M * w.smallSum ^ e1 := by
      refine hst.trans ?_
      have h1 : C_st * ((ci.toParsed Rpub).n + (ci.toParsed Rpub).m + (ci.toParsed Rpub).J +
          (ci.toParsed Rpub).K + (ci.toParsed Rpub).edges.length +
          (ci.toParsed Rpub).demands.length + (ci.toParsed Rpub).blocks.length + 1) ≤
          8 * C_st * M := by
        have h := Nat.mul_le_mul_left C_st (hst_len.trans (Nat.mul_le_mul_left 8 hB_le_M))
        have heq : C_st * (8 * M) = 8 * C_st * M := by ring
        rwa [heq] at h
      have h2 : 8 * C_st * M ≤ 8 * C_st * (w.reps + 1) * M := by
        have := Nat.mul_le_mul_right M (Nat.mul_le_mul_left (8 * C_st) hreps1)
        simpa [Nat.mul_one] using this
      exact Nat.mul_le_mul (h1.trans h2) hpow_st
    have hloop_le : R_loop.plan.cost (wideStartup inp) ≤
        C_loop * (w.reps + 1) * M * w.smallSum ^ e1 + C_loop * w.fuel * (xs.length + 1) := by
      refine hloopCost.trans (Nat.add_le_add_right ?_ _)
      have hBI : I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1 ≤ B := by
        dsimp only [B]; omega
      have hMI : copyStore.plan.cost ci.store + measureStore.plan.cost ci.store +
          (I.n + I.m * ci.arity ^ 2 * (ci.arity ^ 2 + T_q) + I.K * (1 + T_q) + 1) *
            ((ci.Lnum + ci.Lden - 1) / ci.Lden) *
            (Nat.sqrt (ci.net.U / ci.net.eps) + 1) + 1 ≤ M := by
        dsimp only [M]
        have := Nat.mul_le_mul_right (Nat.sqrt (ci.net.U / ci.net.eps) + 1)
          (Nat.mul_le_mul_right ((ci.Lnum + ci.Lden - 1) / ci.Lden) hBI)
        omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (C_loop * (w.reps + 1)) hMI) hpow_loop
    have hpost_le : 15 ≤ 15 * (w.reps + 1) * M * w.smallSum ^ e1 := by
      have h1 : 1 ≤ (w.reps + 1) * M * w.smallSum ^ e1 :=
        Nat.mul_pos (Nat.mul_pos hreps1 hM1) hpow1
      simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_right 15 h1
    have htail : C_loop * w.fuel * (xs.length + 1) ≤ C1 * w.fuel * (xs.length + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hmain : (C_loop + 8 * C_st + 15) * (w.reps + 1) * M * w.smallSum ^ e1 ≤
        C1 * (w.reps + 1) * M * w.smallSum ^ e1 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have hsum :
        (8 * C_st) * (w.reps + 1) * M * w.smallSum ^ e1 +
        C_loop * (w.reps + 1) * M * w.smallSum ^ e1 +
        15 * (w.reps + 1) * M * w.smallSum ^ e1 =
        (C_loop + 8 * C_st + 15) * (w.reps + 1) * M * w.smallSum ^ e1 := by ring
    omega

/-- Stage 2 wide source function: `wideCheckPrep` followed by `Exit.exitRun E`,
converted to `WordSpec.Output`. -/
noncomputable def stage2Fn (E : Evaluator Store) (inp : Stage2Input Store) : Stage2Output :=
  replyToOutput (Exit.exitRun E (wideCheckPrep inp)).2

/-- Compiled Stage 2 wide `VerifiedRegion`, with an UNCONDITIONAL cost bound on every
candidate `(flowOut, priceW)` (since `Exit.Ready` holds unconditionally via
`wideCheckPrep_ready`). -/
theorem stage2_region (E : Evaluator Store) :
    ∃ (R2 : VerifiedRegion (stage2Fn E)) (C2 e2 : ℕ),
      ∀ (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
        (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
        (hRcurv : ci.L ≤ Rpub)
        (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
        (a_hier A_setup C_w : ℕ) (w : WideSeeds)
        (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
        (flowOut priceW : List Parts),
        let inp : Stage2Input Store := (ci.toParsed Rpub, w, ci.store, flowOut, priceW)
        ∀ (T_q : ℕ),
          (∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci.queryWork W b ≤ T_q) →
          R2.plan.cost inp ≤
            C2 * (ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) +
              flowOut.length + priceW.length + 1) *
              w.smallSum ^ e2 := by
  obtain ⟨R_prep, C_prep, e_prep, h_prep⟩ := wideCheckPrep_region (Store := Store)
  obtain ⟨X, A, hX⟩ := Exit.exit_region (Store := Store) E
  let R2 : VerifiedRegion (stage2Fn E) :=
    ((R_prep.thenDo X).thenDo
      ((CoreStages.dropStoreRegion (Store := Store)).thenDo
        CoreStages.replyToOutputRegion)).congr (fun _ => rfl)
  let C2 := 4 * C_prep + 4000 * A + 400
  let e2 := max e_prep 1
  refine ⟨R2, C2, e2, ?_⟩
  intro ci hm Rpub hR2 hRdims hRcurv hE a_hier A_setup C_w w hw flowOut priceW inp T_q hTq
  obtain ⟨hk, hkn, num, hlen_col, hcol, _⟩ := collapse_spec ci.inst.G hm
  have hready_all := wideCheckPrep_ready E ci hm Rpub hR2 hRdims hRcurv hE
    a_hier A_setup C_w w hw flowOut priceW num hcol
  obtain ⟨hstore, hparams, hready, hcoll⟩ := hready_all
  dsimp only [R2]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.thenDo_cost, CoreStages.dropStore_cost]
  have hprep := h_prep inp
  have hpost := CoreStages.replyToOutput_cost (Exit.exitRun E (wideCheckPrep inp)).2
  have hexit : X.plan.cost (wideCheckPrep inp) ≤
      Exit.exitWork A ci.queryWork (wideCheckPrep inp).2 := by
    have h1 := hX (ci.inst.joinWith ci.net.startFlow num)
      (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      ci.family (joinedBlockView ci num) ci.κ ci.W₀ ci.queryWork ci.queryExp
      ci.store (wideCheckPrep inp).2 hready
    have heq : (ci.store, (wideCheckPrep inp).2) = wideCheckPrep inp :=
      Prod.ext hstore.symm rfl
    rwa [heq] at h1
  set x := (wideCheckPrep inp).2
  have hS1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hpow_prep : w.smallSum ^ e_prep ≤ w.smallSum ^ e2 :=
    Nat.pow_le_pow_right hS1 (le_max_left _ _)
  have hpow_one : w.smallSum ≤ w.smallSum ^ e2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS1 (le_max_right e_prep 1)
  have hpow1 : 1 ≤ w.smallSum ^ e2 := hS1.trans hpow_one
  have hR_le_B : Rpub ≤ 2 ^ w.ell := by
    rw [hw.ell_eq]
    unfold BlockFlow.Gen.scaleBits
    have hceil : ⌈(Rpub : ℝ)⌉₊ = Rpub := Nat.ceil_natCast Rpub
    rw [hceil]
    exact Nat.le_pow_clog (by decide) Rpub
  have hlog2_le : ∀ n k : ℕ, n ≤ 2 ^ k → n.log2 ≤ k := by
    intro n k hn
    by_cases h0 : n = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr
        (hn.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))))
  have hbits_s : Exit.bits x ≤ 165 * w.smallSum := by
    change x.2.1.2.2.1 ≤ _
    rw [hparams]
    change w.kappaBits + 161 * w.ell + 1 ≤ _
    unfold WideSeeds.smallSum; omega
  have hwidth_s : Exit.width x ≤ 130 * w.smallSum := by
    change x.2.1.2.2.2.2.1 ≤ _
    rw [hparams]
    change w.widthBase + 125 * w.ell + 4 ≤ _
    unfold WideSeeds.smallSum; omega
  have hbits : Exit.bits x ≤ C2 * w.smallSum :=
    hbits_s.trans (Nat.mul_le_mul_right _ (by dsimp only [C2]; omega))
  have hwidth : Exit.width x ≤ C2 * w.smallSum :=
    hwidth_s.trans (Nat.mul_le_mul_right _ (by dsimp only [C2]; omega))
  have hTcall : ci.queryWork (Exit.width x) (Exit.bits x) ≤ T_q := hTq _ _ hwidth hbits
  have hZlog : (Exit.Z x).log2 ≤ 225 * w.smallSum := by
    change (x.2.1.2.2.2.2.2.1).log2 ≤ _
    rw [hparams]
    change (4 * (ci.net.U * w.B ^ 120) * w.B ^ 100).log2 ≤ _
    have hle : 4 * (ci.net.U * w.B ^ 120) * w.B ^ 100 ≤ 2 ^ (221 * w.ell + 2) := by
      rw [hw.B_eq]
      have hU : ci.net.U ≤ 2 ^ w.ell := (show ci.net.U ≤ Rpub by omega).trans hR_le_B
      calc
        4 * (ci.net.U * (2 ^ w.ell) ^ 120) * (2 ^ w.ell) ^ 100
            ≤ 2 ^ 2 * (2 ^ w.ell * (2 ^ w.ell) ^ 120) * (2 ^ w.ell) ^ 100 := by
          gcongr; norm_num
        _ = 2 ^ (221 * w.ell + 2) := by
          simp only [← pow_mul, ← pow_add]
          ring_nf
    have hlg := hlog2_le _ _ hle
    unfold WideSeeds.smallSum
    omega
  have hSlog : (Exit.sortCap x).log2 ≤ 275 * w.smallSum := by
    change (x.2.1.2.2.2.2.2.2.1).log2 ≤ _
    rw [hparams]
    change (2 * w.B ^ 272).log2 ≤ _
    have hle : 2 * w.B ^ 272 ≤ 2 ^ (272 * w.ell + 1) := by
      rw [hw.B_eq, ← pow_mul, pow_succ, Nat.mul_comm 2 _, Nat.mul_comm w.ell 272]
    have hlg := hlog2_le _ _ hle
    unfold WideSeeds.smallSum
    omega
  obtain ⟨hn_eq, hm_eq⟩ := Exit.graph_sizes hready.static
  have hgn : (Exit.graph x).1 ≤ ci.net.n := hn_eq.le.trans hkn
  have hgm : Exit.edges x = ci.net.m := hm_eq
  have hzlen : (Exit.zeros x).length = ci.J := by
    rw [hready.static.zeros, List.length_replicate]; rfl
  have hKeq : Exit.blockCount x = ci.K := hready.static.count.trans ci.view.count
  have hclen : (Exit.collapse x).length = ci.net.n := by
    rw [hcoll, List.length_ofFn]
  have hgnlog : (Exit.graph x).1.log2 ≤ w.ell :=
    hlog2_le _ _ (hgn.trans ((show ci.net.n ≤ Rpub by omega).trans hR_le_B))
  have hgmlog : (Exit.edges x).log2 ≤ w.ell :=
    hlog2_le _ _ (by rw [hgm]; exact (show ci.net.m ≤ Rpub by omega).trans hR_le_B)
  set D := ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) + flowOut.length + priceW.length + 1
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hK_le : ci.K ≤ ci.K * (1 + T_q) := Nat.le_mul_of_pos_right _ (by omega)
  have hKT_le : ci.K * T_q ≤ ci.K * (1 + T_q) :=
    Nat.mul_le_mul_left _ (by omega)
  have hexit_le : Exit.exitWork A ci.queryWork x ≤ (2000 * A + 1) * D * w.smallSum ^ e2 := by
    unfold Exit.exitWork
    have hdim : (Exit.graph x).1 + Exit.edges x + (Exit.zeros x).length + Exit.blockCount x +
        (Exit.collapse x).length + 1 ≤ 2 * D := by
      rw [hgm, hzlen, hKeq, hclen]; dsimp only [D]; omega
    have hlog : (Exit.sortCap x).log2 + (Exit.graph x).1.log2 + (Exit.edges x).log2 +
        (Exit.Z x).log2 + Exit.bits x + Exit.width x + 1 ≤ 800 * w.smallSum := by
      have : w.ell ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
      omega
    have h1 : A * ((Exit.graph x).1 + Exit.edges x + (Exit.zeros x).length + Exit.blockCount x +
        (Exit.collapse x).length + 1) *
        ((Exit.sortCap x).log2 + (Exit.graph x).1.log2 + (Exit.edges x).log2 +
          (Exit.Z x).log2 + Exit.bits x + Exit.width x + 1) ≤
        (1600 * A) * D * w.smallSum ^ e2 := by
      calc
        _ ≤ A * (2 * D) * (800 * w.smallSum) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left A hdim) hlog
        _ = (1600 * A) * D * w.smallSum := by ring
        _ ≤ (1600 * A) * D * w.smallSum ^ e2 := Nat.mul_le_mul_left _ hpow_one
    have h2 : Exit.blockCount x * ci.queryWork (Exit.width x) (Exit.bits x) ≤
        D * w.smallSum ^ e2 := by
      rw [hKeq]
      calc
        ci.K * ci.queryWork (Exit.width x) (Exit.bits x) ≤ ci.K * T_q :=
          Nat.mul_le_mul_left _ hTcall
        _ ≤ D := by dsimp only [D]; omega
        _ ≤ D * w.smallSum ^ e2 := Nat.le_mul_of_pos_right _ hpow1
    calc
      _ ≤ (1600 * A) * D * w.smallSum ^ e2 + D * w.smallSum ^ e2 := Nat.add_le_add h1 h2
      _ = (1600 * A + 1) * D * w.smallSum ^ e2 := by ring
      _ ≤ (2000 * A + 1) * D * w.smallSum ^ e2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hprep_le : R_prep.plan.cost inp ≤ (2 * C_prep) * D * w.smallSum ^ e2 := by
    refine hprep.trans ?_
    have hdim : (ci.toParsed Rpub).n + (ci.toParsed Rpub).m + (ci.toParsed Rpub).J +
        (ci.toParsed Rpub).K + (ci.toParsed Rpub).edges.length +
        (ci.toParsed Rpub).demands.length + (ci.toParsed Rpub).blocks.length +
        flowOut.length + priceW.length + 1 ≤ 2 * D := by
      have hn : (ci.toParsed Rpub).n = ci.net.n := rfl
      have hm' : (ci.toParsed Rpub).m = ci.net.m := rfl
      have hJ' : (ci.toParsed Rpub).J = ci.J := rfl
      have hK' : (ci.toParsed Rpub).K = ci.K := rfl
      have hel : (ci.toParsed Rpub).edges.length = ci.net.m := List.length_ofFn
      have hdl : (ci.toParsed Rpub).demands.length = ci.net.n := List.length_ofFn
      have hbl : (ci.toParsed Rpub).blocks.length = ci.J := List.length_ofFn
      rw [hn, hm', hJ', hK', hel, hdl, hbl]
      dsimp only [D]; omega
    calc
      _ ≤ C_prep * (2 * D) * w.smallSum ^ e2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_prep hdim) hpow_prep
      _ = (2 * C_prep) * D * w.smallSum ^ e2 := by ring
  have h16 : 16 ≤ 16 * D * w.smallSum ^ e2 := by
    have h1 : 1 ≤ D * w.smallSum ^ e2 := Nat.mul_pos hD1 hpow1
    simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_right 16 h1
  have htot : (2 * C_prep) * D * w.smallSum ^ e2 + (2000 * A + 1) * D * w.smallSum ^ e2 +
      16 * D * w.smallSum ^ e2 ≤ C2 * D * w.smallSum ^ e2 := by
    have : (2 * C_prep) * D * w.smallSum ^ e2 + (2000 * A + 1) * D * w.smallSum ^ e2 +
        16 * D * w.smallSum ^ e2 =
        (2 * C_prep + 2000 * A + 17) * D * w.smallSum ^ e2 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C2]; omega))
  refine (Nat.add_le_add (Nat.add_le_add hprep_le (hexit.trans hexit_le)) ?_).trans htot
  exact (Nat.add_le_add_left hpost 1).trans h16

end InnerWide

/-! ## 3. Raw public input stream loader & logarithmic word-size bound -/

/-- The standard input metric of a public `Trial α bits.eval` is bounded by `2 ^ (C * logScale)`,
mirroring `MaxFlow/Public/Width.lean`. -/
theorem trial_inputMetric_le {α : Type} [PublicInput α] {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store) (bits : Budget) :
    ∃ C : ℕ, ∀ t : Trial α bits.eval,
      inputMetric t ≤ 2 ^ (C * logScale t.input) := by
  let C1 := P.C_front + (2 * max P.C_size 1 + 2) * P.d_front + 2
  let C2 := bits.factor + 2 * P.C_size + bits.degree + 2
  refine ⟨max C1 C2 + 2, fun t => ?_⟩
  set x := t.input
  set v := logScale x
  have hv1 : 1 ≤ v := by unfold v logScale; omega
  have hR_pow : PublicInput.R x ≤ 2 ^ (Nat.clog 2 (PublicInput.R x)) :=
    Nat.le_pow_clog (by decide) _
  have hR2 : PublicInput.R x + 2 ≤ 2 ^ (2 * v) := by
    have h1 : 2 ^ (Nat.clog 2 (PublicInput.R x)) ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by decide) (by unfold v logScale; omega)
    have h2 : 2 ≤ 2 ^ v := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hv1
    calc
      PublicInput.R x + 2 ≤ 2 ^ v + 2 ^ v := Nat.add_le_add (hR_pow.trans h1) h2
      _ = 2 ^ (v + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : PublicInput.size x ≤ 2 ^ (2 * P.C_size * v) := by
    refine (P.size_le_R x).trans ?_
    calc
      (PublicInput.R x + 2) ^ P.C_size ≤ (2 ^ (2 * v)) ^ P.C_size :=
        Nat.pow_le_pow_left hR2 _
      _ = 2 ^ (2 * P.C_size * v) := by rw [← pow_mul]; ring_nf
  have henc_met : inputMetric (PublicInput.encode x) ≤ 2 ^ (C1 * v) := by
    refine (P.encode_metric x).trans ?_
    have hbase : PublicInput.R x + PublicInput.size x + 2 ≤
        2 ^ ((2 * max P.C_size 1 + 2) * v) := by
      have h1 : PublicInput.R x + 2 ≤ 2 ^ (2 * max P.C_size 1 * v) :=
        hR2.trans (Nat.pow_le_pow_right (by decide)
          (by have : 1 ≤ max P.C_size 1 := le_max_right _ _; nlinarith))
      have h2 : PublicInput.size x ≤ 2 ^ (2 * max P.C_size 1 * v) :=
        hsize.trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 (le_max_left _ _))))
      calc
        PublicInput.R x + PublicInput.size x + 2
            ≤ 2 ^ (2 * max P.C_size 1 * v) + 2 ^ (2 * max P.C_size 1 * v) := by omega
        _ = 2 ^ (2 * max P.C_size 1 * v + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ ((2 * max P.C_size 1 + 2) * v) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
    have hCf : P.C_front ≤ 2 ^ (P.C_front * v) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ hv1))
    calc
      P.C_front * (PublicInput.R x + PublicInput.size x + 2) ^ P.d_front
          ≤ 2 ^ (P.C_front * v) * (2 ^ ((2 * max P.C_size 1 + 2) * v)) ^ P.d_front :=
        Nat.mul_le_mul hCf (Nat.pow_le_pow_left hbase _)
      _ = 2 ^ ((P.C_front + (2 * max P.C_size 1 + 2) * P.d_front) * v) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (C1 * v) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right v (by dsimp only [C1]; omega))
  have hbits_le : bits.eval x ≤ 2 ^ (C2 * v) := by
    unfold Budget.eval
    have hf : bits.factor ≤ 2 ^ (bits.factor * v) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_right _ hv1))
    have hv_pow : v ^ bits.degree ≤ 2 ^ (bits.degree * v) := by
      calc
        v ^ bits.degree ≤ (2 ^ v) ^ bits.degree := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (bits.degree * v) := by rw [← pow_mul, Nat.mul_comm]
    calc
      bits.factor * PublicInput.size x * v ^ bits.degree
          ≤ 2 ^ (bits.factor * v) * 2 ^ (2 * P.C_size * v) * 2 ^ (bits.degree * v) :=
        Nat.mul_le_mul (Nat.mul_le_mul hf hsize) hv_pow
      _ = 2 ^ ((bits.factor + 2 * P.C_size + bits.degree) * v) := by
        rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (C2 * v) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right v (by dsimp only [C2]; omega))
  set M := 2 ^ ((max C1 C2 + 2) * v)
  have hM1 : 2 ^ (C1 * v) ≤ 2 ^ (max C1 C2 * v) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right v (le_max_left _ _))
  have hM2 : 2 ^ (C2 * v) ≤ 2 ^ (max C1 C2 * v) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right v (le_max_right _ _))
  have hsumM : 2 ^ (max C1 C2 * v) + 2 ^ (max C1 C2 * v) + 2 ≤ M := by
    have h2 : 2 ≤ 2 ^ (max C1 C2 * v) := by
      have hpos : 1 ≤ max C1 C2 * v := Nat.mul_pos (by dsimp only [C1]; omega) hv1
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
    calc
      2 ^ (max C1 C2 * v) + 2 ^ (max C1 C2 * v) + 2
          ≤ 2 ^ (max C1 C2 * v) * 4 := by omega
      _ = 2 ^ (max C1 C2 * v + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ ((max C1 C2 + 2) * v) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hfold : ∀ (ws : List ℕ) (a : ℕ), a ≤ M → (∀ w ∈ ws, w ≤ M) → ws.foldr max a ≤ M := by
    intro ws a ha hw
    induction ws with
    | nil => exact ha
    | cons w ws ih =>
      simp only [List.foldr_cons]
      exact max_le (hw w List.mem_cons_self)
        (ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)))
  change (Code.encode (Value := ℕ) (Trial.data t)).foldr max
    (Code.encode (Value := ℕ) (Trial.data t)).length ≤ M
  have hcode : Code.encode (Value := ℕ) (Trial.data t) =
      Code.encode (Value := ℕ) (PublicInput.encode x) ++
      ((List.ofFn fun i => (t.bits i).val).length ::
        (List.ofFn fun i => (t.bits i).val)) := by
    unfold Trial.data
    rw [List.map_ofFn]
    change Code.encode (Value := ℕ) (PublicInput.encode x) ++
      Code.encode (Value := ℕ) (List.ofFn fun i => (t.bits i).val) = _
    congr 1
    change [(List.ofFn fun i => (t.bits i).val).length] ++
      (List.ofFn fun i => (t.bits i).val).flatMap (fun n => [n]) = _
    simp
  rw [hcode]
  have hbits_eq : bits.eval t.input = bits.eval x := rfl
  apply hfold
  · rw [List.length_append, List.length_cons, List.length_ofFn, hbits_eq]
    have hl1 : (Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
        inputMetric (PublicInput.encode x) := length_le_inputMetric _
    omega
  · intro w hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · exact ((le_inputMetric (PublicInput.encode x) hw1).trans henc_met).trans (by omega)
    · rcases List.mem_cons.mp hw2 with rfl | hw3
      · rw [List.length_ofFn, hbits_eq]; omega
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw3
        have : (t.bits i).val < 2 := (t.bits i).isLt
        omega

/-! ## 4. Generic Core Witness & Core Theorem (`T-core` and `T-core-post`, D82) -/

/-- Any `CoreProvider` composed with a compiled small-word output post-processor
`postRegion` discharges `Formalgo.Algorithms.BlockConvexFlow.Word.Witness` (D82).
Used directly for `TMinCost` (flipping reversed-edge flows) and `TKMultiflow` without
word-RAM virtualization. -/
theorem coreWitnessPost {α : Type} [PublicInput α] {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    {post : List ℕ × Formalgo.Algorithms.BlockConvexFlow.Word.Output →
      Formalgo.Algorithms.BlockConvexFlow.Word.Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post : ℕ)
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (hpost_cost : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      postRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (hpost_metric : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      inputMetric (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    {accepts : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
      accepts x (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)))
    (a : ℕ) :
    Nonempty (Witness α accepts a) :=
  CorePipeline.coreWitnessPost_aux P postRegion C_post d_post hpost_flag hpost_cost
    hpost_metric hacc a wideVM_unconditional_cost
    (stage1_region P.evaluator P.copyStore P.measureStore)
    (stage2_region P.evaluator) (trial_inputMetric_le P)

/-- **Internal `T-core-post` (D82):** `tCore` with a compiled small-word output
post-processor `postRegion`. -/
theorem tCorePost {α : Type} [PublicInput α] {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    {post : List ℕ × Formalgo.Algorithms.BlockConvexFlow.Word.Output →
      Formalgo.Algorithms.BlockConvexFlow.Word.Output}
    (postRegion : VerifiedRegion post)
    (C_post d_post : ℕ)
    (hpost_flag : ∀ raw y, (post (raw, y)).1 = y.1)
    (hpost_cost : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      postRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y) ≤
        C_post * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) *
          (logScale x) ^ d_post)
    (hpost_metric : ∀ (x : α) (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output),
      inputMetric (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)) ≤
        C_post * (inputMetric (PublicInput.encode x) + inputMetric y + 2) ^ d_post)
    {accepts : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y →
      accepts x (post (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), y)))
    (a : ℕ) :
    SolvesNearLinear α accepts a :=
  let ⟨w⟩ := coreWitnessPost P postRegion C_post d_post hpost_flag hpost_cost hpost_metric hacc a
  w.solves

/-- Any `CoreProvider` discharges `Formalgo.Algorithms.BlockConvexFlow.Word.Witness`
for `AcceptsDual` (and hence for any acceptance predicate implied by `AcceptsDual`). -/
theorem coreWitness {α : Type} [PublicInput α] {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    {accepts : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y → accepts x y)
    (a : ℕ) :
    Nonempty (Witness α accepts a) :=
  coreWitnessPost P
    (post := fun z : List ℕ × Formalgo.Algorithms.BlockConvexFlow.Word.Output => z.2)
    (verified_moving_action (fun z : List ℕ × Formalgo.Algorithms.BlockConvexFlow.Word.Output => z.2))
    1 1 (fun _ _ => rfl)
    (fun x y => by
      change 1 ≤ 1 * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) * (logScale x) ^ 1
      have h1 : 1 ≤ logScale x := by unfold logScale; omega
      have h2 : 1 ≤ PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1 := Nat.succ_pos _
      simpa only [one_mul, pow_one] using Nat.succ_le_of_lt (Nat.mul_pos h2 h1))
    (fun x y => by
      simp only [pow_one, one_mul]
      omega)
    hacc a

/-- **Internal `T-core`:** for any risk exponent `a` and any `CoreProvider α Store`
(evaluator `E` with `Implements`, compiled front codec, and polynomial scale/size link),
the two-stage wide-interpreter pipeline solves `α` in near-linear time with logarithmic words
and rejection probability `≤ R⁻ᵃ`. -/
theorem tCore {α : Type} [PublicInput α] {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [MachineKit.Control.Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (P : CoreProvider α Store)
    {accepts : α → Formalgo.Algorithms.BlockConvexFlow.Word.Output → Prop}
    (hacc : ∀ x y, AcceptsDual (P.core x).inst (P.core x).net.ε (P.core x).net.δ y → accepts x y)
    (a : ℕ) :
    SolvesNearLinear α accepts a :=
  let ⟨w⟩ := coreWitness P hacc a
  w.solves

/-! ## 5. Helper for WP7: `AcceptsDual` implies `AcceptsCompare` -/

/-- Weak duality turns `AcceptsDual` (flows + certifying prices) into `AcceptsCompare`
(used by WP7 for `T-lin`, `T-quad`, and `T-pow`). -/
theorem acceptsCompare_of_acceptsDual {Store : Type} (ci : CoreInstance Store)
    (y : Formalgo.Algorithms.BlockConvexFlow.Word.Output)
    (h : AcceptsDual ci.inst ci.net.ε ci.net.δ y) :
    AcceptsCompare ci.net (fun f => ci.inst.objective f) ci.net.ε ci.net.δ y := by
  obtain ⟨hden, hfl, _, hfeas, hdual⟩ := h
  have hε : 0 ≤ ci.net.ε :=
    div_nonneg (Nat.cast_nonneg _) ci.valid.U_pos.le
  refine ⟨hden, hfl, hfeas, fun g hg => ?_⟩
  have hle : Certificate.dual ci.inst y.price ≤ ci.inst.objective g :=
    (Certificate.dual_le_OPT ci.inst y.price ⟨g, hg⟩).trans (ci.inst.OPT_le hg)
  have hmul : (1 + ci.net.ε) * Certificate.dual ci.inst y.price ≤
      (1 + ci.net.ε) * ci.inst.objective g :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  exact hdual.trans (add_le_add hmul le_rfl)

end BlockFlow.Word.Program
