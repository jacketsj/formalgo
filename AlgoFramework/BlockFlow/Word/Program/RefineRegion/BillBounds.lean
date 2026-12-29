import BlockFlow.Word.Program.RefineRegion.TrialCost
import BlockFlow.Word.Program.RefineRegion.SetupValid
import BlockFlow.Word.StageRegion

/-!
# WP6 helper: empty-block guarded provider, `stepWork` / `attemptBill` / `Readout.work` bounds,
and `updatePlan` cut-list permutation invariance

1. `guardEmptyLiftProvider`: wraps `SetupValid.liftProvider_with_solve` with an `O(1)` empty-slice
   check, computing `Setup.liftProvider E` identically on ALL inputs while costing `≤ 20` on empty
   blocks (`Segments.slice y.1.1.2.2.2 (blockOf y.2) = []`).
2. `stepWork_poly`: polynomial bound on `BlockStep.stepWork`.
3. `ratio_L_sqrtEps_le`: `d.L / Real.sqrt d.ε ≤ ((ci.Lnum + ci.Lden - 1) / ci.Lden) * (Nat.sqrt (ci.net.U / ci.net.eps) + 1)`.
4. `callPlan_K_poly` and `attemptBill_poly`: clean bounds on `(callPlan c k).K`, `Cap.limit`, and
   `Trial.attemptBill` in terms of `I.n, I.m, I.K, k, L/√ε, w.smallSum, A, R`.
5. `updatePlan_cuts_congr`: exact equality of `updatePlan` under cut-list reordering.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.BillBounds

open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.FlagRetry.Glue
open MachineKit.Control MachineKit.Portable Formalgo Formalgo.Lib.IR
open BlockFlow.Spec BlockFlow.Gen
open BlockFlow.BlockInstance BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Size BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Trial BlockFlow.Word.StageRegion
open BlockFlow.Word.Program BlockFlow.Word.Program.RefineRegion.SetupValid
open BlockFlow.Word.Program.RefineRegion.HierPoly
open Finset

/-! ## 1. `O(1)` empty-slice guard around `Setup.liftProvider E` -/

private abbrev SliceCheckIn := List ℕ × List BlockStep.CtxMember × ℕ × ℕ

private def sliceEmptyFlag (y : SliceCheckIn) : SliceCheckIn × ℕ :=
  let i := y.2.2.1 - y.2.2.2
  let stop := min y.2.1.length (y.1.getD i 0)
  let start := if i = 0 then 0 else y.1.getD (i - 1) 0
  (y, if stop ≤ start then 1 else 0)

private theorem sliceEmptyFlag_iff (y : SliceCheckIn) :
    (sliceEmptyFlag y).2 = 1 ↔
      (Segments.slice (y.1, y.2.1) (y.2.2.1 - y.2.2.2)).length = 0 := by
  unfold sliceEmptyFlag
  dsimp only
  set i := y.2.2.1 - y.2.2.2
  have hlen : (Segments.slice (y.1, y.2.1) i).length =
      min (y.1.getD i 0 - (if i = 0 then 0 else y.1.getD (i - 1) 0))
        (y.2.1.length - (if i = 0 then 0 else y.1.getD (i - 1) 0)) := by
    unfold Segments.slice Segments.size Segments.start Segments.stop
    simp only [List.length_take, List.length_drop, List.getD_eq_getElem?_getD]
  rw [hlen]
  by_cases h : min y.2.1.length (y.1.getD i 0) ≤ (if i = 0 then 0 else y.1.getD (i - 1) 0)
  · rw [if_pos h]
    exact iff_of_true rfl (by omega)
  · rw [if_neg h]
    exact iff_of_false (by norm_num) (by omega)

private noncomputable def sliceEmptyFlagRegion : VerifiedRegion sliceEmptyFlag :=
  verified_action(sliceEmptyFlag)

private theorem answer_eq_nil_of_size_zero {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (s : Store) (x : BlockStep.Packet) (h0 : x.size = 0) :
    BlockStep.answer E s x = [] := by
  unfold BlockStep.answer
  cases evalRat (BlockStep.solveQ E s x) with
  | none => rfl
  | some p =>
    rcases p with ⟨o, _⟩
    cases o with
    | none => rfl
    | some z =>
      change List.ofFn (fun j : Fin x.size => _) = []
      rw [List.eq_nil_iff_length_eq_zero, List.length_ofFn]
      exact h0

private theorem liftProvider_eq_nil_of_slice_empty {Store : Type} [Layout Store]
    [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (y : Setup.FullCtx Store × TickWords.Selected)
    (h0 : (Segments.slice y.1.1.2.2.2 (BlockStep.blockOf y.2)).length = 0) :
    Setup.liftProvider E y = [] := by
  unfold Setup.liftProvider BlockStep.provider
  refine answer_eq_nil_of_size_zero E y.1.1.1 (BlockStep.packetAt (Setup.inner y)) ?_
  change (BlockStep.gather y.1.1.2 y.2.2 y.2.1.2.2 (BlockStep.blockOf y.2)).2.length = 0
  unfold BlockStep.gather
  simp [h0]

/-- Empty-slice-guarded `liftProvider` region: computes `Setup.liftProvider E` identically on ALL
inputs, costs `≤ 20` whenever the selected block's member slice is empty, and costs
`≤ liftProv.plan.cost y + 20` otherwise. -/
theorem guardEmptyLiftProvider {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [Layout.MetricBound Store] (E : Evaluator Store) :
    ∃ (region : VerifiedRegion
        (fun y : Setup.FullCtx Store × TickWords.Selected => (y, Setup.liftProvider E y)))
      (solve : VerifiedRegion (fun y : Store × BlockStep.Packet => (y, BlockStep.answer E y.1 y.2)))
      (A_g e_g A_b e_b : ℕ),
      (∀ (F : Eval.Family) (s : Store) (κ : ℝ) (W₀ : ℕ) (T Hx : ℕ → ℕ → ℕ),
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
          solve.plan.cost (s, x) ≤ BlockStep.stepWork A_b e_b (T x.width x.bits) x w) ∧
      (∀ y : Setup.FullCtx Store × TickWords.Selected,
        (Segments.slice y.1.1.2.2.2 (BlockStep.blockOf y.2)).length = 0 →
        region.plan.cost y ≤ 20) ∧
      (∀ y w, BlockStep.GatherBounded w (Setup.inner y) →
        region.plan.cost y ≤ solve.plan.cost (y.1.1.1, BlockStep.packetAt (Setup.inner y)) +
          A_g * (BlockStep.blockSize (Setup.inner y) + 1) *
            (w + 2 ^ (BlockStep.packetAt (Setup.inner y)).fuelH + 1) ^ e_g + 22) := by
  obtain ⟨base, solve, A_g, e_g, A_b, e_b, hsolve, hbase⟩ := liftProvider_with_solve E
  let Rest := (Store × BlockStep.CtxScalars × List BlockStep.BlockHead × Setup.ResWords) ×
    TickWords.Selected
  let w1 : Engine.FlagRetry.Glue.Wire (fun y : Setup.FullCtx Store × TickWords.Selected =>
      (((y.1.1.2.2.2.1, y.1.1.2.2.2.2, y.2.1.1.1, y.2.1.2.1.1.1) : SliceCheckIn),
        (((y.1.1.1, y.1.1.2.1, y.1.1.2.2.1, y.1.2), y.2) : Rest))) :=
    let w := Engine.FlagRetry.Glue.Wire.id (Setup.FullCtx Store × TickWords.Selected)
    let ctx := w.fst.fst
    let sel := w.snd
    (ctx.snd.snd.snd.fst.pair (ctx.snd.snd.snd.snd.pair
      (sel.fst.fst.fst.pair sel.fst.snd.fst.fst.fst))).pair
      ((ctx.fst.pair (ctx.snd.fst.pair (ctx.snd.snd.fst.pair w.fst.snd))).pair sel)
  let w2 : Engine.FlagRetry.Glue.Wire (fun z : (SliceCheckIn × ℕ) × Rest =>
      (z.1.2,
        (((((z.2.1.1, (z.2.1.2.1, z.2.1.2.2.1, (z.1.1.1, z.1.1.2.1))), z.2.1.2.2.2) : Setup.FullCtx Store),
          z.2.2) : Setup.FullCtx Store × TickWords.Selected))) :=
    let w := Engine.FlagRetry.Glue.Wire.id ((SliceCheckIn × ℕ) × Rest)
    let sc := w.fst.fst
    let r := w.snd
    let cr := r.fst
    w.fst.snd.pair
      (((cr.fst.pair (cr.snd.fst.pair (cr.snd.snd.fst.pair
        (sc.fst.pair sc.snd.fst)))).pair cr.snd.snd.snd).pair r.snd)
  let w3 : Engine.FlagRetry.Glue.Wire (fun z : ℕ × (Setup.FullCtx Store × TickWords.Selected) => z.2) :=
    (Engine.FlagRetry.Glue.Wire.id (ℕ × (Setup.FullCtx Store × TickWords.Selected))).snd
  let drop := Trial.ContextLoop.wired w3 (by unfold w3; wire_nodup)
  let skip := Trial.ContextLoop.seq drop (Trial.ContextLoop.emptyRegion (Ctx := Setup.FullCtx Store))
    (fun _ => 4) (fun _ => le_rfl)
  letI := base.growth
  letI : Growth (fun z : ℕ × (Setup.FullCtx Store × TickWords.Selected) => base.plan.cost z.2) :=
    Growth.snd (A := ℕ) base.plan.cost
  let keep : VerifiedRegion (fun z : ℕ × (Setup.FullCtx Store × TickWords.Selected) =>
      (z.2, Setup.liftProvider E z.2)) :=
    Trial.ContextLoop.seq drop base (fun z => 1 + base.plan.cost z.2) (fun _ => le_rfl)
  let choose := VerifiedRegion.branch
    (fun z : ℕ × (Setup.FullCtx Store × TickWords.Selected) => z.1 = 1)
    (Trial.ContextLoop.flagProbe (Ctx := Setup.FullCtx Store)) skip keep
  let route := Trial.ContextLoop.seq
    (Trial.ContextLoop.seq
      (Trial.ContextLoop.wired w1 (by unfold w1; wire_nodup))
      (sliceEmptyFlagRegion.first Rest) (fun _ => 2) (fun _ => le_rfl))
    (Trial.ContextLoop.wired w2 (by unfold w2; wire_nodup))
    (fun _ => 3) (fun _ => le_rfl)
  letI : Growth (fun y : Setup.FullCtx Store × TickWords.Selected => base.plan.cost y + 20) :=
    Growth.add
  let reg : VerifiedRegion (fun y : Setup.FullCtx Store × TickWords.Selected =>
      (y, Setup.liftProvider E y)) :=
    (Trial.ContextLoop.seq route choose (fun y => base.plan.cost y + 20) (fun y => by
      change 3 + (1 + (if (sliceEmptyFlag _).2 = 1 then
        skip.plan.cost ((sliceEmptyFlag _).2, y)
      else keep.plan.cost ((sliceEmptyFlag _).2, y))) ≤ _
      dsimp only
      have h1 : ∀ z, skip.plan.cost z ≤ 4 := fun _ => le_rfl
      have h2 : ∀ z, keep.plan.cost z = 1 + base.plan.cost z.2 := fun _ => rfl
      split_ifs
      · have := h1 ((sliceEmptyFlag (y.1.1.2.2.2.1, y.1.1.2.2.2.2, y.2.1.1.1, y.2.1.2.1.1.1)).2, y)
        omega
      · rw [h2]; dsimp only; omega)).congr (fun y => by
        dsimp only
        split_ifs with h
        · have h0 := (sliceEmptyFlag_iff _).mp h
          exact Prod.ext rfl (liftProvider_eq_nil_of_slice_empty E y h0).symm
        · rfl)
  refine ⟨reg, solve, A_b, e_b, A_g, e_g, hsolve, ?_, ?_⟩
  · intro y h0
    have hf : (sliceEmptyFlag (y.1.1.2.2.2.1, y.1.1.2.2.2.2, y.2.1.1.1, y.2.1.2.1.1.1)).2 = 1 :=
      (sliceEmptyFlag_iff _).mpr h0
    change 3 + (1 + (if (sliceEmptyFlag _).2 = 1 then
      skip.plan.cost ((sliceEmptyFlag _).2, y)
    else keep.plan.cost ((sliceEmptyFlag _).2, y))) ≤ 20
    dsimp only
    rw [if_pos hf]
    have h1 : ∀ z, skip.plan.cost z ≤ 4 := fun _ => le_rfl
    have := h1 ((sliceEmptyFlag (y.1.1.2.2.2.1, y.1.1.2.2.2.2, y.2.1.1.1, y.2.1.2.1.1.1)).2, y)
    omega
  · intro y w hgb
    have hreg_le : reg.plan.cost y ≤ base.plan.cost y + 20 := by
      change 3 + (1 + (if (sliceEmptyFlag _).2 = 1 then
        skip.plan.cost ((sliceEmptyFlag _).2, y)
      else keep.plan.cost ((sliceEmptyFlag _).2, y))) ≤ _
      dsimp only
      have h1 : ∀ z, skip.plan.cost z ≤ 4 := fun _ => le_rfl
      have h2 : ∀ z, keep.plan.cost z = 1 + base.plan.cost z.2 := fun _ => rfl
      split_ifs
      · have := h1 ((sliceEmptyFlag (y.1.1.2.2.2.1, y.1.1.2.2.2.2, y.2.1.1.1, y.2.1.2.1.1.1)).2, y)
        omega
      · rw [h2]; dsimp only; omega
    have hb := hbase y w hgb
    omega

/-! ## 2. Polynomial bound on `BlockStep.stepWork` -/

/-- Bounds `BlockStep.stepWork A_b e_b T x V` by `C * (k^2 * (k^2 + T) + 1) * S^(e_b + 3)`. -/
theorem stepWork_poly (A_b e_b T k B V S : ℕ) (x : BlockStep.Packet)
    (hk : 1 ≤ k) (hS1 : 1 ≤ S)
    (hsize : x.size ≤ k) (hB : x.B ≤ B) (hB_S : B ≤ S)
    (hfh_S : 2 ^ x.fuelH ≤ S) (hV_S : V ≤ S) (hlog_S : Nat.clog 2 (k + 3) ≤ S) :
    BlockStep.stepWork A_b e_b T x V ≤
      A_b * 200000 * 5 ^ e_b * (k ^ 2 * (k ^ 2 + T) + 1) * S ^ (e_b + 3) := by
  unfold BlockStep.stepWork
  have h1 : BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.fuel (x.size + 2) (x.B + x.B) + 1 ≤
      200 * k ^ 2 * S := by
    unfold BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.fuel
      BlockFlow.Rbcd.Ellipsoid.Solver.roundedFuel
    have hs2 : x.size + 2 ≤ 3 * k := by omega
    have hs3 : x.size + 3 ≤ 4 * k := by omega
    have hprod : (x.size + 2) * (x.size + 3) ≤ 12 * k ^ 2 := by
      calc (x.size + 2) * (x.size + 3) ≤ (3 * k) * (4 * k) := Nat.mul_le_mul hs2 hs3
        _ = 12 * k ^ 2 := by ring
    have h2B : x.B + x.B ≤ 2 * S := by omega
    have hmul : 2 * (4 * (x.size + 2) * (x.size + 2 + 1) * (x.B + x.B) + 1) + 1 ≤
        192 * k ^ 2 * S + 3 := by
      have h1' : 4 * (x.size + 2) * (x.size + 2 + 1) * (x.B + x.B) ≤ 96 * k ^ 2 * S := by
        rw [show x.size + 2 + 1 = x.size + 3 by omega]
        calc 4 * (x.size + 2) * (x.size + 3) * (x.B + x.B)
            = 4 * ((x.size + 2) * (x.size + 3)) * (x.B + x.B) := by ring
          _ ≤ 4 * (12 * k ^ 2) * (2 * S) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hprod) h2B
          _ = 96 * k ^ 2 * S := by ring
      have h2_96 : 2 * (96 * k ^ 2 * S) = 192 * k ^ 2 * S := by ring
      omega
    have hkS : 1 ≤ k ^ 2 * S := Nat.mul_pos (Nat.pow_pos hk) hS1
    have h200 : 192 * k ^ 2 * S + 3 ≤ 200 * k ^ 2 * S := by
      have : 192 * (k ^ 2 * S) + 3 ≤ 200 * (k ^ 2 * S) := by omega
      simpa only [Nat.mul_assoc] using this
    exact hmul.trans h200
  have hfh_le : x.fuelH ≤ S := Nat.lt_two_pow_self.le.trans hfh_S
  have hlog2_le : Nat.log2 (x.size + 2) ≤ S := by
    have h1 : x.size + 2 ≤ k + 2 := by omega
    have h2 : Nat.log2 (x.size + 2) ≤ Nat.clog 2 (x.size + 2) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_le_clog 2 _
    exact (h2.trans (Nat.clog_mono_right 2 (by omega : x.size + 2 ≤ k + 3))).trans hlog_S
  have hroot : 4 * BlockFlow.Rbcd.Ellipsoid.Solver.Root.rounds
      (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.rootBits (x.size + 2))
      (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.tightRootCap (x.size + 2) x.B (x.B + x.B)) ≤
      900 * S := by
    unfold BlockFlow.Rbcd.Ellipsoid.Solver.Root.rounds
      BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.tightRootCap
      BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.rootCap
      BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.upperBits
      BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.rootBits
    have hrb : Nat.clog 2 (x.size + 2 + 1) ≤ S :=
      (Nat.clog_mono_right 2 (by omega : x.size + 2 + 1 ≤ k + 3)).trans hlog_S
    have hxB : x.B ≤ S := hB.trans hB_S
    have hmax : max x.B (x.B + 48 * (x.B + x.B) + 12 + Nat.clog 2 (x.size + 2 + 1)) ≤ 110 * S := by
      have : x.B + 48 * (x.B + x.B) + 12 + Nat.clog 2 (x.size + 2 + 1) ≤ 110 * S := by omega
      exact max_le (by omega) this
    omega
  have hmid : (x.size + 3) ^ 2 +
      4 * BlockFlow.Rbcd.Ellipsoid.Solver.Root.rounds
        (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.rootBits (x.size + 2))
        (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.tightRootCap (x.size + 2) x.B (x.B + x.B)) +
      (x.size + 2) * (x.fuelH + 2) ^ 2 + T + 1 ≤
      1000 * (k ^ 2 + T) * S ^ 2 := by
    have hs3 : (x.size + 3) ^ 2 ≤ 16 * k ^ 2 := by
      calc (x.size + 3) ^ 2 ≤ (4 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 16 * k ^ 2 := by ring
    have hf2 : (x.fuelH + 2) ^ 2 ≤ 9 * S ^ 2 := by
      calc (x.fuelH + 2) ^ 2 ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 9 * S ^ 2 := by ring
    have hxs2 : (x.size + 2) * (x.fuelH + 2) ^ 2 ≤ 27 * k ^ 2 * S ^ 2 := by
      have hk2 : x.size + 2 ≤ 3 * k ^ 2 := by
        have : k ≤ k ^ 2 := by nlinarith
        omega
      calc (x.size + 2) * (x.fuelH + 2) ^ 2 ≤ (3 * k ^ 2) * (9 * S ^ 2) := Nat.mul_le_mul hk2 hf2
        _ = 27 * k ^ 2 * S ^ 2 := by ring
    have hS2 : S ≤ S ^ 2 := by nlinarith
    have h1S2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
    have hk2_le : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
    have hT_le : T ≤ T * S ^ 2 := Nat.le_mul_of_pos_right T h1S2
    have h900 : 900 * S + 1 ≤ 901 * k ^ 2 * S ^ 2 := by nlinarith
    have h16 : 16 * k ^ 2 ≤ 16 * k ^ 2 * S ^ 2 := Nat.le_mul_of_pos_right _ h1S2
    nlinarith
  have hbase : V + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1 ≤ 5 * S := by omega
  have hpow : (V + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1) ^ e_b ≤ 5 ^ e_b * S ^ e_b := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hbase e_b
  have hprod_le :
      A_b * (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.fuel (x.size + 2) (x.B + x.B) + 1) *
      ((x.size + 3) ^ 2 + 4 * BlockFlow.Rbcd.Ellipsoid.Solver.Root.rounds
          (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.rootBits (x.size + 2))
          (BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.tightRootCap (x.size + 2) x.B (x.B + x.B)) +
        (x.size + 2) * (x.fuelH + 2) ^ 2 + T + 1) *
      (V + x.B + 2 ^ x.fuelH + Nat.log2 (x.size + 2) + 1) ^ e_b ≤
      A_b * (200 * k ^ 2 * S) * (1000 * (k ^ 2 + T) * S ^ 2) * (5 ^ e_b * S ^ e_b) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left A_b h1) hmid) hpow
  refine hprod_le.trans ?_
  have heq : A_b * (200 * k ^ 2 * S) * (1000 * (k ^ 2 + T) * S ^ 2) * (5 ^ e_b * S ^ e_b) =
      A_b * 200000 * 5 ^ e_b * (k ^ 2 * (k ^ 2 + T)) * S ^ (e_b + 3) := by
    rw [show e_b + 3 = e_b + 1 + 2 by omega, pow_add, pow_add, pow_one]; ring
  rw [heq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ 1))

/-! ## 3. `d.L / √d.ε`, `(callPlan c k).K`, and `Trial.attemptBill` bounds -/

/-- Exact integer ceiling / integer-sqrt upper bound on `d.L / Real.sqrt d.ε`. -/
theorem ratio_L_sqrtEps_le {Store : Type} (ci : CoreInstance Store)
    (hm : 1 ≤ ci.net.m) (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1) :
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    d.L / Real.sqrt d.ε ≤
      (((ci.Lnum + ci.Lden - 1) / ci.Lden * (Nat.sqrt (ci.net.U / ci.net.eps) + 1) : ℕ) : ℝ) ∧
    1 ≤ (ci.Lnum + ci.Lden - 1) / ci.Lden := by
  intro d
  have hLd_pos : 0 < ci.Lden := ci.Lden_pos
  have hLd_r : (0 : ℝ) < ci.Lden := by exact_mod_cast hLd_pos
  have hL_le : d.L ≤ (((ci.Lnum + ci.Lden - 1) / ci.Lden : ℕ) : ℝ) := by
    have hdL : d.L = (ci.Lnum : ℝ) / ci.Lden := rfl
    rw [hdL, div_le_iff₀ hLd_r]
    have hnat : ci.Lnum ≤ (ci.Lnum + ci.Lden - 1) / ci.Lden * ci.Lden := by
      have hdm := Nat.div_add_mod (ci.Lnum + ci.Lden - 1) ci.Lden
      have hml := Nat.mod_lt (ci.Lnum + ci.Lden - 1) hLd_pos
      rw [Nat.mul_comm] at hdm
      omega
    exact_mod_cast hnat
  have hL_ge1 : 1 ≤ (ci.Lnum + ci.Lden - 1) / ci.Lden :=
    (Nat.le_div_iff_mul_le hLd_pos).mpr (by have := ci.L_one_le; omega)
  have hU_pos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have heps_pos : 0 < ci.net.eps := by
    have hdε : (0 : ℝ) < (ci.net.eps : ℝ) / ci.net.U := d.eps_pos
    have hUR : (0 : ℝ) < ci.net.U := by exact_mod_cast hU_pos
    have : (0 : ℝ) < ci.net.eps := (div_pos_iff_of_pos_right hUR).mp hdε
    exact_mod_cast this
  have hinv_sqrt : 1 / Real.sqrt d.ε ≤ ((Nat.sqrt (ci.net.U / ci.net.eps) + 1 : ℕ) : ℝ) := by
    have hdε : d.ε = (ci.net.eps : ℝ) / ci.net.U := rfl
    have heR : (0 : ℝ) < ci.net.eps := by exact_mod_cast heps_pos
    have hUR : (0 : ℝ) < ci.net.U := by exact_mod_cast hU_pos
    have hsq_pos : 0 < Real.sqrt d.ε := Real.sqrt_pos.mpr d.eps_pos
    rw [div_le_iff₀ hsq_pos]
    have hq_nat : ci.net.U ≤ (Nat.sqrt (ci.net.U / ci.net.eps) + 1) ^ 2 * ci.net.eps := by
      have hdiv : ci.net.U < (ci.net.U / ci.net.eps + 1) * ci.net.eps := by
        have hdm := Nat.div_add_mod ci.net.U ci.net.eps
        have hml := Nat.mod_lt ci.net.U heps_pos
        rw [Nat.mul_comm] at hdm; rw [Nat.add_mul, Nat.one_mul]; omega
      have hsq : ci.net.U / ci.net.eps + 1 ≤ (Nat.sqrt (ci.net.U / ci.net.eps) + 1) ^ 2 := by
        have hlt := Nat.lt_succ_sqrt (ci.net.U / ci.net.eps)
        nlinarith
      exact (Nat.le_of_lt hdiv).trans (Nat.mul_le_mul_right ci.net.eps hsq)
    have hq_r : (ci.net.U : ℝ) ≤ (((Nat.sqrt (ci.net.U / ci.net.eps) + 1 : ℕ) : ℝ) ^ 2) * ci.net.eps := by
      exact_mod_cast hq_nat
    have hsq_le : (1 : ℝ) ≤ (((Nat.sqrt (ci.net.U / ci.net.eps) + 1 : ℕ) : ℝ) * Real.sqrt d.ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt d.eps_pos.le, hdε]
      rw [mul_div_assoc', one_le_div hUR]
      linarith
    have hnn : 0 ≤ ((Nat.sqrt (ci.net.U / ci.net.eps) + 1 : ℕ) : ℝ) * Real.sqrt d.ε := by positivity
    nlinarith [sq_nonneg (((Nat.sqrt (ci.net.U / ci.net.eps) + 1 : ℕ) : ℝ) * Real.sqrt d.ε - 1)]
  refine ⟨?_, hL_ge1⟩
  rw [Nat.cast_mul, div_eq_mul_one_div]
  exact mul_le_mul hL_le hinv_sqrt (by positivity) (Nat.cast_nonneg _)

private def htK0 : ℕ := 256 * 3234816 * 360 * 829440 ^ 6
private def htC1 : ℕ := 20000 * 220000 * 1244 * 8 * 113 ^ 2
private def htQ : ℕ := htK0 * 50 ^ 6 * 37 ^ 17 + 1

/-- Joint `(scaleBits d.R, a_hier)` polynomial bound on `Size.hierarchyTrialConstant a_hier`. -/
theorem hierarchyTrialConstant_poly :
    ∃ C_ht e_ht : ℕ, ∀ a : ℕ,
      Size.hierarchyTrialConstant a ≤ (C_ht : ℝ) * ((a + 1 : ℕ) : ℝ) ^ e_ht := by
  refine ⟨htC1 * 600 ^ 5 * 50 * htQ, 11, fun a => ?_⟩
  unfold Size.hierarchyTrialConstant Size.trialConstant
  have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
  have hcd : (cutDegree a : ℝ) ≤ 400 * ((a + 1 : ℕ) : ℝ) := by
    have hnat : cutDegree a ≤ 400 * (a + 1) := by unfold cutDegree; omega
    exact_mod_cast hnat
  have h115 : (cutDegree a : ℝ) + 115 ≤ 600 * ((a + 1 : ℕ) : ℝ) := by linarith
  have h30 : 30 * (cutDegree a : ℝ) + 872 ≤ 50 * 600 * ((a + 1 : ℕ) : ℝ) := by linarith
  have hqf : (qualityFactor a : ℝ) + 1 ≤ (htQ : ℝ) * ((a + 1 : ℕ) : ℝ) ^ 6 := by
    have hnat : qualityFactor a + 1 ≤ htQ * (a + 1) ^ 6 := by
      have hqf_eq : qualityFactor a = htK0 * (2 * a + 50) ^ 6 * 37 ^ 17 := rfl
      rw [hqf_eq]
      have h50 : 2 * a + 50 ≤ 50 * (a + 1) := by omega
      have hp6 := Nat.pow_le_pow_left h50 6
      rw [mul_pow] at hp6
      have h1 : 1 ≤ (a + 1) ^ 6 := Nat.one_le_pow 6 (a + 1) (Nat.succ_pos a)
      calc htK0 * (2 * a + 50) ^ 6 * 37 ^ 17 + 1
          ≤ htK0 * (50 ^ 6 * (a + 1) ^ 6) * 37 ^ 17 + (a + 1) ^ 6 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left htK0 hp6)) h1
        _ = htQ * (a + 1) ^ 6 := by unfold htQ; ring
    exact_mod_cast hnat
  have h4 : ((cutDegree a : ℝ) + 115) ^ 4 ≤ (600 * ((a + 1 : ℕ) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h115 4
  have hmul :
      (20000 * 220000 * 1244 * 8 * ((cutDegree a : ℝ) + 115) ^ 4 * (30 * (cutDegree a : ℝ) + 872)) *
        113 ^ 2 * ((qualityFactor a : ℝ) + 1) ≤
      (htC1 : ℝ) * (600 * ((a + 1 : ℕ) : ℝ)) ^ 4 * (50 * 600 * ((a + 1 : ℕ) : ℝ)) *
        ((htQ : ℝ) * ((a + 1 : ℕ) : ℝ) ^ 6) := by
    have hC1 : (htC1 : ℝ) = 20000 * 220000 * 1244 * 8 * 113 ^ 2 := by
      unfold htC1; norm_num
    have heq : (20000 * 220000 * 1244 * 8 * ((cutDegree a : ℝ) + 115) ^ 4 *
        (30 * (cutDegree a : ℝ) + 872)) * 113 ^ 2 * ((qualityFactor a : ℝ) + 1) =
        (htC1 : ℝ) * ((cutDegree a : ℝ) + 115) ^ 4 * (30 * (cutDegree a : ℝ) + 872) *
          ((qualityFactor a : ℝ) + 1) := by rw [hC1]; ring
    rw [heq]
    have h12 : (htC1 : ℝ) * ((cutDegree a : ℝ) + 115) ^ 4 ≤
        (htC1 : ℝ) * (600 * ((a + 1 : ℕ) : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    have h123 : (htC1 : ℝ) * ((cutDegree a : ℝ) + 115) ^ 4 * (30 * (cutDegree a : ℝ) + 872) ≤
        (htC1 : ℝ) * (600 * ((a + 1 : ℕ) : ℝ)) ^ 4 * (50 * 600 * ((a + 1 : ℕ) : ℝ)) :=
      mul_le_mul h12 h30 (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
    exact mul_le_mul h123 hqf (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)) (by positivity))
  refine hmul.trans_eq ?_
  have hcast : ∀ p q r s : ℕ, ((p * q * r * s : ℕ) : ℝ) = (p : ℝ) * (q : ℝ) * (r : ℝ) * (s : ℝ) := by
    intro p q r s; simp only [Nat.cast_mul]
  rw [hcast htC1 (600 ^ 5) 50 htQ]
  have h600 : ((600 ^ 5 : ℕ) : ℝ) = (600 : ℝ) ^ 5 := by norm_num
  have h50 : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
  rw [h600, h50]
  ring

/-- Joint polynomial bound on `(callPlan c k).K` and `Cap.limit (callPlan c k).K (2 / k)`. -/
theorem callPlan_K_and_fuel_poly :
    ∃ C_K e_K : ℕ, ∀ {I : BlockInstance} (d : Problem I) (a k : ℕ) (hk : 1 ≤ k)
      (c : Call d (cutQuality d.R a) (cutOverlap d.R)) (L_rat : ℕ)
      (hLrat : d.L / Real.sqrt d.ε ≤ (L_rat : ℝ)),
      (callPlan c k).K ≤ C_K * (I.n + I.m) * k * L_rat * (scaleBits d.R + a + 1) ^ e_K ∧
      Cap.limit (callPlan c k).K (2 / (k : ℝ)) ≤
        8 * C_K * (I.n + I.m) * L_rat * (scaleBits d.R + a + 1) ^ e_K := by
  obtain ⟨C_ht, e_ht, hht⟩ := hierarchyTrialConstant_poly
  refine ⟨C_ht, e_ht + 24, fun {I} d a k hk c L_rat hLrat => ?_⟩
  have hK := Size.hierarchy_trial_nearlinear a k hk c
  have hS : ((a + 1 : ℕ) : ℝ) ≤ ((scaleBits d.R + a + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show a + 1 ≤ scaleBits d.R + a + 1 by omega)
  have hsb : (scaleBits d.R : ℝ) ≤ ((scaleBits d.R + a + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show scaleBits d.R ≤ scaleBits d.R + a + 1 by omega)
  have hht' : Size.hierarchyTrialConstant a ≤
      (C_ht : ℝ) * ((scaleBits d.R + a + 1 : ℕ) : ℝ) ^ e_ht :=
    (hht a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS e_ht) (by positivity))
  have hK_r : ((callPlan c k).K : ℝ) ≤
      ((C_ht * (I.n + I.m) * k * L_rat * (scaleBits d.R + a + 1) ^ (e_ht + 24) : ℕ) : ℝ) := by
    refine hK.trans ?_
    have hpow24 : (scaleBits d.R : ℝ) ^ 24 ≤ ((scaleBits d.R + a + 1 : ℕ) : ℝ) ^ 24 :=
      pow_le_pow_left₀ (by positivity) hsb 24
    have h1 : Size.hierarchyTrialConstant a * ((I.n : ℝ) + I.m) * k *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ) ^ 24 ≤
        ((C_ht : ℝ) * ((scaleBits d.R + a + 1 : ℕ) : ℝ) ^ e_ht) * ((I.n : ℝ) + I.m) * k *
          (L_rat : ℝ) * ((scaleBits d.R + a + 1 : ℕ) : ℝ) ^ 24 := by
      have hnn : 0 ≤ d.L / Real.sqrt d.ε := div_nonneg (by linarith [d.curvature.1]) (Real.sqrt_nonneg _)
      gcongr
    refine h1.trans_eq ?_
    push_cast
    rw [pow_add]
    ring
  have hK_n : (callPlan c k).K ≤
      C_ht * (I.n + I.m) * k * L_rat * (scaleBits d.R + a + 1) ^ (e_ht + 24) := by
    exact_mod_cast hK_r
  refine ⟨hK_n, ?_⟩
  unfold Cap.limit
  refine Nat.floor_le_of_le ?_
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 4 * ((callPlan c k).K : ℝ) * (2 / (k : ℝ)) = 8 * ((callPlan c k).K : ℝ) / (k : ℝ) := by ring
  rw [h1, div_le_iff₀ hk0]
  have h2 := mul_le_mul_of_nonneg_left hK_r (show (0 : ℝ) ≤ 8 by norm_num)
  refine h2.trans_eq ?_
  push_cast; ring

/-- Clean upper bound on `Trial.attemptBill l head.fixed A R M` in terms of `A, R`, `(callPlan c k).K`,
`fuel`, `k`, `I.n, I.m, I.J, I.K`, and a single bit-width envelope `B_log`. -/
theorem attemptBill_bound {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) {hk : BlockWidth I k}
    {Ctx : Type} (ctx : Ctx) (l : CallSetup.ApproxLocal c hk) (slot : LocalBlock.Slots c.saddle)
    (A R B_log : ℕ) (M : ℝ)
    (hB1 : 1 ≤ B_log)
    (hM0 : 0 ≤ M)
    (hbits : (callPlan c k).bits ≤ B_log)
    (hlh : l.layout.h ≤ B_log)
    (hlH : l.layout.H ≤ B_log)
    (hcut : cutoff l.trial.U ≤ 2 ^ B_log)
    (hprB : priceBound l.trial.U ≤ 2 ^ B_log)
    (hU : l.trial.U ≤ 2 ^ B_log)
    (hQM : l.precision.M ≤ 2 ^ B_log)
    (hn : l.n ≤ 2 ^ B_log)
    (hrate : rate l.trial.U (l.trial.s * l.trial.k) ≤ 2 ^ B_log)
    (hM_le : M ≤ 2 ^ B_log)
    (hov : overlap ≤ B_log) :
    Trial.attemptBill l (headOf ctx l slot).fixed A R M ≤
      1000 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2 +
      100 * (callPlan c k).K * B_log +
      1000 * l.program.fuel * (A + (k + 1) * B_log ^ 2 + 1) +
      R + 100 := by
  unfold Trial.attemptBill
  have hlog2_le : ∀ m e : ℕ, m ≤ 2 ^ e → m.log2 ≤ e := fun m e h => by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans (by rw [Nat.log_pow (by norm_num)])
  have hclog_le : ∀ m e : ℕ, m ≤ 2 ^ e → Nat.clog 2 m ≤ e := fun m e h =>
    (Nat.clog_mono_right 2 h).trans (by rw [Nat.clog_pow _ _ (by norm_num)])
  have hsb_le : ∀ (r : ℝ) (e : ℕ), r ≤ (2 : ℝ) ^ e → scaleBits r ≤ e := fun r e h => by
    unfold scaleBits
    exact hclog_le _ e (Nat.ceil_le.mpr (by exact_mod_cast h))
  -- 1. `Reset.work l.program.initial`
  have hreset : Reset.work l.program.initial ≤
      100 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log + 20 := by
    unfold Reset.work Engine.NaturalMassTree.loadWork
    change c.saddle.N + 3 * (List.ofFn _).length +
      (2 * l.layout.N + 5 + (List.ofFn _).length * (2 * (l.layout.h + 1) + 10)) + 7 ≤ _
    simp only [List.length_ofFn]
    have hpad : l.layout.N ≤ 2 * (c.saddle.p + c.saddle.q + c.saddle.p) + 1 := by
      change BlockFlow.Gen.NaturalSampler.paddedCount (c.saddle.p + c.saddle.q + c.saddle.p) ≤ _
      unfold BlockFlow.Gen.NaturalSampler.paddedCount BlockFlow.Gen.NaturalSampler.height
      set s := c.saddle.p + c.saddle.q + c.saddle.p
      rcases Nat.eq_zero_or_pos s with hs | hs
      · simp [hs]
      · rcases Nat.eq_or_lt_of_le hs with hs1 | hs2
        · simp [← hs1]
        · have hp : 1 ≤ Nat.clog 2 s := Nat.clog_pos (by norm_num) hs2
          have hlt : 2 ^ (Nat.clog 2 s - 1) < s := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
          have hpow : 2 ^ Nat.clog 2 s = 2 * 2 ^ (Nat.clog 2 s - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hp]
          omega
    have hmul : (c.saddle.p + c.saddle.q + c.saddle.p) * (2 * (l.layout.h + 1) + 10) ≤
        (2 * c.saddle.p + c.saddle.q) * (14 * B_log) :=
      Nat.mul_le_mul (by omega) (by omega)
    -- Wait `14 * (2p + q) * B_log` could be `28 * p * B_log`, so use `100` in outer bound (we have `1000 * ... * B_log ^ 2`!)
    nlinarith
  -- 2. `selectorFee` + `priceFee`
  have hsel : TickWords.Resident.Loop.selectorFee (headOf ctx l slot).fixed ≤ 4 * B_log + 26 := by
    unfold TickWords.Resident.Loop.selectorFee
    change 2 * l.layout.h + 2 * l.layout.H + 26 ≤ _
    omega
  have hpf : priceFee l.precision l.table l.layout ≤ 12 * B_log + 50 := by
    unfold priceFee providerFee Engine.FixedGrid.Storage.priceWriteWork
    have h1 : (⌈l.precision.M + 1⌉₊ : ℕ).log2 ≤ B_log + 1 := by
      refine hlog2_le _ (B_log + 1) (Nat.ceil_le.mpr ?_)
      push_cast; rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      linarith
    have h2 : l.table.1.log2 ≤ B_log + 3 := by
      refine hlog2_le _ (B_log + 3) ?_
      change ⌈2 * (1 + priceBound l.trial.U)⌉₊ ≤ 2 ^ (B_log + 3)
      refine Nat.ceil_le.mpr ?_
      push_cast; rw [pow_add]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      norm_num; linarith
    change 4 * (⌈l.precision.M + 1⌉₊ : ℕ).log2 + 2 * (l.table.1.log2 + 1) + 20 +
      (4 * (l.layout.h + 1) + 15) ≤ _
    omega
  -- 3. `TransactionWords.fee` and `Lc`
  have hLc : l.trial.Lc ≤ 3 * k * B_log := by
    change k * (2 * overlap + 1) ≤ _
    calc k * (2 * overlap + 1) ≤ k * (3 * B_log) :=
          Nat.mul_le_mul_left k (by omega)
      _ = 3 * k * B_log := by ring
  have htr : TransactionWords.fee l.trial l.n k l.layout ≤ 500 * (k + 1) * B_log ^ 2 + 80 := by
    unfold TransactionWords.fee LocalEmitWords.Packed.batchUnit
      Engine.FixedGrid.Storage.priceWriteWork
    have hlv : LocalEmitWords.Packed.levelBits l.trial ≤ B_log + 1 := by
      unfold LocalEmitWords.Packed.levelBits
      refine hlog2_le _ (B_log + 1) (Nat.ceil_le.mpr ?_)
      push_cast; rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      linarith
    have hdl : LocalEmitWords.Packed.deltaBits l.trial l.n ≤ 3 * B_log + 1 := by
      unfold LocalEmitWords.Packed.deltaBits
      refine hsb_le _ (3 * B_log + 1) ?_
      have hnR : (l.n : ℝ) ≤ (2 : ℝ) ^ B_log := by exact_mod_cast hn
      have hpb0 : 0 ≤ priceBound l.trial.U := zero_le_one.trans (Correction.lower l.trial)
      calc (l.n : ℝ) ^ 2 * (2 * priceBound l.trial.U)
          ≤ ((2 : ℝ) ^ B_log) ^ 2 * (2 * (2 : ℝ) ^ B_log) := by gcongr
        _ = (2 : ℝ) ^ (3 * B_log + 1) := by rw [← pow_mul, pow_succ]; ring
    have hrt : LocalEmitWords.Packed.rateBits l.trial l.n ≤ 3 * B_log := by
      unfold LocalEmitWords.Packed.rateBits
      refine hsb_le _ (3 * B_log) ?_
      have hnR : (l.n : ℝ) ≤ (2 : ℝ) ^ B_log := by exact_mod_cast hn
      have hr0 : 0 ≤ rate l.trial.U (l.trial.s * l.trial.k) := by
        unfold rate
        have hU0 : 0 ≤ l.trial.U := by linarith [l.trial.initial.one_le]
        have hs0 : 0 ≤ l.trial.s := by linarith [l.trial.hs]
        have hk0 : 0 ≤ l.trial.k := by linarith [l.trial.hk]
        positivity
      calc (l.n : ℝ) ^ 2 * rate l.trial.U (l.trial.s * l.trial.k)
          ≤ ((2 : ℝ) ^ B_log) ^ 2 * (2 : ℝ) ^ B_log := by gcongr
        _ = (2 : ℝ) ^ (3 * B_log) := by rw [← pow_mul]; ring
    have hcp : LocalEmitWords.Packed.capBits l.trial ≤ B_log + 3 := by
      unfold LocalEmitWords.Packed.capBits
      refine hsb_le _ (B_log + 3) ?_
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      rw [pow_add]; norm_num; linarith
    have hunit : LocalEmitWords.Packed.batchUnit l.trial l.n + (4 * (l.layout.h + 1) + 15) + 22 ≤
        150 * B_log := by
      unfold LocalEmitWords.Packed.batchUnit
      omega
    have hprod := Nat.mul_le_mul hLc hunit
    have hB2' : B_log ≤ B_log ^ 2 := by
      calc B_log = B_log * 1 := (Nat.mul_one B_log).symm
        _ ≤ B_log * B_log := Nat.mul_le_mul_left B_log hB1
        _ = B_log ^ 2 := (sq B_log).symm
    change l.trial.Lc *
        (LocalEmitWords.Packed.batchUnit l.trial l.n + (4 * (l.layout.h + 1) + 15) + 22) +
        6 * k + 2 * (l.layout.h + 1) + 56 ≤ _
    have h450 : 3 * k * B_log * (150 * B_log) = 450 * k * B_log ^ 2 := by ring
    have h6k : 6 * k ≤ 6 * k * B_log ^ 2 :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ hB1)
    have hle1 : 450 * k * B_log ^ 2 + 6 * k * B_log ^ 2 + 8 * B_log ^ 2 ≤ 500 * (k + 1) * B_log ^ 2 := by
      calc 450 * k * B_log ^ 2 + 6 * k * B_log ^ 2 + 8 * B_log ^ 2
          = (456 * k + 8) * B_log ^ 2 := by ring
        _ ≤ (500 * (k + 1)) * B_log ^ 2 := Nat.mul_le_mul_right (B_log ^ 2) (by omega)
    omega
  -- 4. `CombinedWords.sparseFee`
  have hsp : CombinedWords.sparseFee c.saddle (c.saddle.N * (2 * overlap + 1))
      (ResidualWords.LiveCost.levelBits l.precision)
      (PrimalWords.LiveCost.rawBits l.precision l.n M)
      (ResidualWords.LiveCost.rawBits l.precision l.n) ≤
      500 * (c.saddle.N + c.saddle.p + 1) * B_log := by
    unfold CombinedWords.sparseFee
    have hlv : ResidualWords.LiveCost.levelBits l.precision ≤ B_log + 1 := by
      unfold ResidualWords.LiveCost.levelBits
      refine hlog2_le _ (B_log + 1) (Nat.ceil_le.mpr ?_)
      push_cast; rw [pow_succ]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      linarith
    have hpr : PrimalWords.LiveCost.rawBits l.precision l.n M ≤ 3 * B_log + 3 := by
      unfold PrimalWords.LiveCost.rawBits
      refine hclog_le _ (3 * B_log + 3) (Nat.ceil_le.mpr ?_)
      have hnR : (l.n : ℝ) ≤ (2 : ℝ) ^ B_log := by exact_mod_cast hn
      have hM1 : 0 ≤ l.precision.M := by
        have hc : 0 ≤ cutoff l.trial.U := by unfold cutoff; linarith [l.trial.initial.one_le]
        have hcov := l.precision.cover
        linarith [l.trial.initial.one_le]
      calc (l.n : ℝ) ^ 2 * (M + 6 * l.precision.M)
          ≤ ((2 : ℝ) ^ B_log) ^ 2 * ((2 : ℝ) ^ B_log + 6 * (2 : ℝ) ^ B_log) := by gcongr
        _ = 7 * (2 : ℝ) ^ (3 * B_log) := by rw [← pow_mul]; ring
        _ ≤ 8 * (2 : ℝ) ^ (3 * B_log) := by
            have h2p : (0 : ℝ) < (2 : ℝ) ^ (3 * B_log) := by positivity
            linarith
        _ = ((2 ^ (3 * B_log + 3) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
    have hres : ResidualWords.LiveCost.rawBits l.precision l.n ≤ 3 * B_log + 4 := by
      unfold ResidualWords.LiveCost.rawBits
      refine hclog_le _ (3 * B_log + 4) (Nat.ceil_le.mpr ?_)
      have hnR : (l.n : ℝ) ≤ (2 : ℝ) ^ B_log := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ B_log := one_le_pow₀ one_le_two
      have hU0 : 0 ≤ l.trial.U := by linarith [l.trial.initial.one_le]
      have hM1 : 0 ≤ l.precision.M := by
        have hc : 0 ≤ cutoff l.trial.U := by unfold cutoff; linarith [l.trial.initial.one_le]
        have hcov := l.precision.cover
        linarith [l.trial.initial.one_le]
      calc (l.n : ℝ) ^ 2 * (l.trial.U + 8 * l.precision.M + 1)
          ≤ ((2 : ℝ) ^ B_log) ^ 2 * ((2 : ℝ) ^ B_log + 8 * (2 : ℝ) ^ B_log + (2 : ℝ) ^ B_log) := by gcongr
        _ = 10 * (2 : ℝ) ^ (3 * B_log) := by rw [← pow_mul]; ring
        _ ≤ 16 * (2 : ℝ) ^ (3 * B_log) := by
            have h2p : (0 : ℝ) < (2 : ℝ) ^ (3 * B_log) := by positivity
            linarith
        _ = ((2 ^ (3 * B_log + 4) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
    have hnnz : 2 * (c.saddle.N * (2 * overlap + 1)) ≤ 6 * c.saddle.N * B_log := by
      have : 2 * overlap + 1 ≤ 3 * B_log := by omega
      calc 2 * (c.saddle.N * (2 * overlap + 1)) = 2 * c.saddle.N * (2 * overlap + 1) := by ring
        _ ≤ 2 * c.saddle.N * (3 * B_log) := Nat.mul_le_mul_left _ this
        _ = 6 * c.saddle.N * B_log := by ring
    have hmul_p := Nat.mul_le_mul_left c.saddle.p (show 30 + 4 * ResidualWords.LiveCost.levelBits l.precision +
      4 * ResidualWords.LiveCost.rawBits l.precision l.n ≤ 66 * B_log by omega)
    have hmul_N := Nat.mul_le_mul_left c.saddle.N (show 37 + 4 * ResidualWords.LiveCost.levelBits l.precision +
      4 * PrimalWords.LiveCost.rawBits l.precision l.n M ≤ 69 * B_log by omega)
    have h4ov : c.saddle.N * overlap * 4 ≤ c.saddle.N * (4 * B_log) := by
      have := Nat.mul_le_mul_left c.saddle.N (show overlap * 4 ≤ 4 * B_log by omega)
      simpa only [Nat.mul_assoc] using this
    calc CombinedWords.sparseFee c.saddle (c.saddle.N * (2 * overlap + 1))
            (ResidualWords.LiveCost.levelBits l.precision)
            (PrimalWords.LiveCost.rawBits l.precision l.n M)
            (ResidualWords.LiveCost.rawBits l.precision l.n)
        = 18 + c.saddle.N * (37 + 4 * ResidualWords.LiveCost.levelBits l.precision +
              4 * PrimalWords.LiveCost.rawBits l.precision l.n M) +
            c.saddle.N * overlap * 4 +
            c.saddle.p * (30 + 4 * ResidualWords.LiveCost.levelBits l.precision +
              4 * ResidualWords.LiveCost.rawBits l.precision l.n) := by
              unfold CombinedWords.sparseFee; ring
      _ ≤ 18 + c.saddle.N * (69 * B_log) + c.saddle.N * (4 * B_log) + c.saddle.p * (66 * B_log) := by
          omega
      _ ≤ 500 * (c.saddle.N + c.saddle.p + 1) * B_log := by
          have h18 : 18 ≤ 18 * B_log := Nat.le_mul_of_pos_right 18 hB1
          have : 18 * B_log + c.saddle.N * (69 * B_log) + c.saddle.N * (4 * B_log) +
              c.saddle.p * (66 * B_log) ≤ 500 * (c.saddle.N + c.saddle.p + 1) * B_log := by
            calc 18 * B_log + c.saddle.N * (69 * B_log) + c.saddle.N * (4 * B_log) +
                    c.saddle.p * (66 * B_log)
                = (73 * c.saddle.N + 66 * c.saddle.p + 18) * B_log := by ring
              _ ≤ (500 * (c.saddle.N + c.saddle.p + 1)) * B_log :=
                  Nat.mul_le_mul_right B_log (by omega)
          omega
  have hB2 : B_log ≤ B_log ^ 2 := by
    calc B_log = B_log * 1 := (Nat.mul_one B_log).symm
      _ ≤ B_log * B_log := Nat.mul_le_mul_left B_log hB1
      _ = B_log ^ 2 := (sq B_log).symm
  have h1B2 : 1 ≤ B_log ^ 2 := hB1.trans hB2
  have hK1 : (callPlan c k).K * (2 * (callPlan c k).bits + 1) ≤ (callPlan c k).K * (3 * B_log) :=
    Nat.mul_le_mul_left _ (by omega)
  have hK2 : (callPlan c k).K *
      (TickWords.Resident.Loop.selectorFee (headOf ctx l slot).fixed +
        priceFee l.precision l.table l.layout + 1) ≤
      (callPlan c k).K * (93 * B_log) :=
    Nat.mul_le_mul_left _ (by omega)
  have hfuel : l.program.fuel *
      (A + TransactionWords.fee l.trial l.n k l.layout + 3 * (k + 3 * l.trial.Lc) + 1) ≤
      l.program.fuel * (1000 * (A + (k + 1) * B_log ^ 2 + 1)) := by
    refine Nat.mul_le_mul_left _ ?_
    have hkB : k * B_log ≤ (k + 1) * B_log ^ 2 :=
      Nat.mul_le_mul (Nat.le_succ k) hB2
    have hkk : k ≤ (k + 1) * B_log ^ 2 :=
      (Nat.le_succ k).trans (Nat.le_mul_of_pos_right (k + 1) h1B2)
    have htr2 : TransactionWords.fee l.trial l.n k l.layout ≤ 500 * ((k + 1) * B_log ^ 2) + 80 := by
      have : 500 * (k + 1) * B_log ^ 2 = 500 * ((k + 1) * B_log ^ 2) := by ring
      omega
    have h3lc : 3 * (k + 3 * l.trial.Lc) ≤ 30 * ((k + 1) * B_log ^ 2) := by
      have h9 : 9 * l.trial.Lc ≤ 27 * (k * B_log) := by
        calc 9 * l.trial.Lc ≤ 9 * (3 * k * B_log) := Nat.mul_le_mul_left 9 hLc
          _ = 27 * (k * B_log) := by ring
      have h27 : 27 * (k * B_log) ≤ 27 * ((k + 1) * B_log ^ 2) := Nat.mul_le_mul_left 27 hkB
      omega
    omega
  have hsp2 : 500 * (c.saddle.N + c.saddle.p + 1) * B_log ≤
      500 * ((c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2) := by
    have := Nat.mul_le_mul (show 500 * (c.saddle.N + c.saddle.p + 1) ≤
      500 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) by omega) hB2
    have heq : 500 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2 =
        500 * ((c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2) := by ring
    omega
  have hres2 : 100 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ≤
      100 * ((c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2) := by
    have := Nat.mul_le_mul_left (100 * (c.saddle.N + c.saddle.p + c.saddle.q + 1)) hB2
    have heq : 100 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2 =
        100 * ((c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2) := by ring
    omega
  have hNp : c.saddle.N + c.saddle.p ≤ (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2 :=
    (by omega : c.saddle.N + c.saddle.p ≤ c.saddle.N + c.saddle.p + c.saddle.q + 1).trans
      (Nat.le_mul_of_pos_right _ h1B2)
  have h1000 : 1000 * (c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2 =
      1000 * ((c.saddle.N + c.saddle.p + c.saddle.q + 1) * B_log ^ 2) := by ring
  have hKsum : (callPlan c k).K * (3 * B_log) + (callPlan c k).K * (93 * B_log) ≤
      100 * (callPlan c k).K * B_log := by
    calc (callPlan c k).K * (3 * B_log) + (callPlan c k).K * (93 * B_log)
        = 96 * (callPlan c k).K * B_log := by ring
      _ ≤ 100 * (callPlan c k).K * B_log := by
          exact Nat.mul_le_mul_right B_log (Nat.mul_le_mul_right _ (by norm_num))
  have hfuel_eq : l.program.fuel * (1000 * (A + (k + 1) * B_log ^ 2 + 1)) =
      1000 * l.program.fuel * (A + (k + 1) * B_log ^ 2 + 1) := by ring
  omega

/-! ## 4. Cut-list permutation invariance of `Outer.updatePlan` (for `Replay.lean`) -/

/-- `Outer.updatePlan` returns the exact same `PointData` for any two layouts sharing `tail`, `head`,
`inc` membership, and cut finsets (independent of cut-list element ordering). -/
theorem updatePlan_cuts_congr {V₁ V₂ : Type} {n m J L K : ℕ}
    (p : PointData n m J)
    (x₁ : IpmIn V₁ n m J L K) (x₂ : IpmIn V₂ n m J L K)
    (htail : x₁.tail = x₂.tail) (hhead : x₁.head = x₂.head)
    (hinc₁ : ∀ v e, e ∈ x₁.inc v ↔ x₁.tail e = v ∨ x₁.head e = v)
    (hinc₂ : ∀ v e, e ∈ x₂.inc v ↔ x₂.tail e = v ∨ x₂.head e = v)
    (hcuts : ∀ k : Fin L, (x₁.cuts k).toFinset = (x₂.cuts k).toFinset)
    (S N : ℕ) (α h : Fraction) (r : Fin (m + (m + J)) → Parts) (v : Fin (L + J) → Parts) :
    (updatePlan p x₁ S N α h r v).value = (updatePlan p x₂ S N α h r v).value := by
  have hmem_cuts : ∀ (k : Fin L) (u : Fin (n + m)), u ∈ x₁.cuts k ↔ u ∈ x₂.cuts k := fun k u => by
    have := Finset.ext_iff.mp (hcuts k) u
    simpa [List.mem_toFinset] using this
  have hbd : (boundariesPlan x₁ p).value = (boundariesPlan x₂ p).value := by
    unfold boundariesPlan
    simp only [Charged.thenDo_value, Point.eventsPlan_value, Engine.Library.tabulatePlan_value]
    refine Vector.ext fun k hk => ?_
    simp only [Vector.getElem_ofFn]
    congr 2
    rw [Point.row_events, Point.row_events]
    unfold Point.reference
    refine List.filter_congr fun e _ => ?_
    have horig : Point.original x₁ e = Point.original x₂ e := by
      unfold Point.original; rw [htail, hhead]
    have hcross : Point.crosses x₁ (fun u => decide (u ∈ x₁.cuts ⟨k, hk⟩)) e =
        Point.crosses x₂ (fun u => decide (u ∈ x₂.cuts ⟨k, hk⟩)) e := by
      unfold Point.crosses
      rw [horig]
      simp only [hmem_cuts]
    have hinc_mem : ∀ u, e ∈ Point.incident x₁ u ↔ e ∈ Point.incident x₂ u := fun u => by
      unfold Point.incident
      by_cases hu : u.val < n
      · simp only [dif_pos hu, List.mem_flatMap, hinc₁, hinc₂, htail, hhead]
      · simp only [dif_neg hu]
    have hflat : e ∈ (x₁.cuts ⟨k, hk⟩).flatMap (Point.incident x₁) ↔
        e ∈ (x₂.cuts ⟨k, hk⟩).flatMap (Point.incident x₂) := by
      simp only [List.mem_flatMap, hmem_cuts, hinc_mem]
    simp only [hcross, hflat]
  have hpot : ∀ (q : Fin L → Parts),
      (potentialPlan x₁.cuts q).value = (potentialPlan x₂.cuts q).value := fun q => by
    unfold potentialPlan
    simp only [Charged.thenDo_value, Buckets.transposePlan_value, Engine.Library.tabulatePlan_value]
    refine Vector.ext fun u hu => ?_
    simp only [Vector.getElem_ofFn, Buckets.row_transpose]
    congr 2
    refine List.filter_congr fun k _ => ?_
    simp [hmem_cuts k ⟨u, hu⟩]
  unfold updatePlan priceMovePlan
  simp only [Charged.thenDo_value, Charged.pay_value, hbd, hpot, hhead]

end BlockFlow.Word.Program.RefineRegion.BillBounds
