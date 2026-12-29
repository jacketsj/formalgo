import BlockFlow.Word.Program.RefineRegion.SetupValid
import BlockFlow.Ipm.Nonlinear.Size.Precision
import BlockFlow.Ipm.Nonlinear.Size.Bits
import BlockFlow.Ipm.Nonlinear.Cache.Live.Source
import BlockFlow.Impl.Finite.OuterPriceBudget

/-!
# WP6 helper: `DataWidths`, `Setup.Words.Bounded`, `Setup.Fine`, `Residual.Fine`, `CallReads.reserve`

Discharges the precision, bit-width, and price-reserve contracts for one valid refinement call:
- `dataWidths_and_bounded`: `BlockStep.DataWidths` and `Setup.Words.Bounded wData vScales` with
  `wData` independent of `w.unit` and `w.kappaBits`;
- `setup_fine`: `Setup.Fine` on `mkSetupWords'`, including `fineMargin` (`decode = 1 / (4 * n)`)
  and `fineCost` (via `cbar := baseCost call / call.s.st.tau`);
- `residual_fine`: `Residual.Fine` on `mkResScales w` (`b_res = 4 * w.unit`, `M = w.Z^7`);
- `callReads_reserve`: `CallReads.reserve` for `C_price_ref ≤ 2 ^ (10000000 * (A_setup + 100) * (j+1) * (ell+1))`
  using the `floorScale := 1` projection of `Params.Input` so `A_p` never multiplies `A_setup`!
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.FineValid

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (encode decode)
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.SaddleSystem BlockFlow.Rbcd.BlockSolver BlockFlow.Rbcd.Budget
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup
open BlockFlow.Ipm.PriceRep
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.StageRegion
open BlockFlow.Word.Program
open BlockFlow.Word.Program.RefineRegion.Compose
open BlockFlow.Word.Program.RefineRegion.SetupValid

/-! ## 1. Fixed width formulas (`wData`, `vScales`, `cwMin`, `priceReserveCap`) -/

/-- Data bit-width bound for `Setup.Words.Bounded` and `BlockStep.DataWidths`
(completely independent of `w.unit` and `w.kappaBits`). -/
def wData (A_setup A_p j ell W₀ : ℕ) : ℕ :=
  (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (ell + 1) + W₀ + 1000

/-- Scale bit-width bound for `Setup.Words.Bounded`. -/
def vScales (A_setup A_p j ell W₀ unit : ℕ) : ℕ :=
  400 * unit + 2 * wData A_setup A_p j ell W₀ + 1000

/-- Minimum `C_w` constant in `SeedsValid` ensuring `10000 * sizeUnit ≤ w.unit`. -/
def cwMin (A_setup A_p : ℕ) : ℕ :=
  20000 * (10000000 + 25 * A_p + 2000) * (A_setup + 100)

/-- Concrete `C_price` cap used in `Replay.lean` (always `≤ 2 ^ (10000000 * (A_setup+100)*(j+1)*(ell+1))`). -/
def priceReserveCap (A_setup j ell : ℕ) : ℕ :=
  2 ^ (5000000 * (A_setup + 100) * (j + 1) * (ell + 1))

theorem priceReserveCap_le (A_setup j ell : ℕ) :
    priceReserveCap A_setup j ell ≤
      2 ^ (10000000 * (A_setup + 100) * (j + 1) * (ell + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by norm_num))))

/-! ## 2. Basic arithmetic & `sizeUnit` domination lemmas -/

theorem unit_ge_sizeUnit {a_hier A_setup A_p C_w Rpub W₀ : ℕ} {κ : ℝ} {w : WideSeeds}
    (hw : SeedsValid a_hier A_setup C_w Rpub κ W₀ w)
    (hCw : cwMin A_setup A_p ≤ C_w) :
    10000 * BlockStep.sizeUnit (Rpub : ℝ) (cutDegree a_hier)
      (wData A_setup A_p (cutDegree a_hier) w.ell W₀) w.kappaBits ≤ w.unit := by
  set j := cutDegree a_hier
  set K := 10000000 + 25 * A_p + 1000
  have hell : scaleBits (Rpub : ℝ) = w.ell := hw.ell_eq.symm
  have hW : wData A_setup A_p j w.ell W₀ + w.ell + w.kappaBits + 1 ≤
      (K + 2000) * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) := by
    unfold wData
    have h1 : K * (A_setup + 100) * (j + 1) * (w.ell + 1) ≤
        K * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : W₀ + 1000 + w.ell + w.kappaBits + 1 ≤
        2000 * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) := by
      have ha : 2000 ≤ 2000 * (A_setup + 100) := Nat.le_mul_of_pos_right _ (by omega)
      have hb : 2000 ≤ 2000 * (A_setup + 100) * (j + 1) :=
        ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hc := Nat.mul_le_mul_right (w.ell + w.kappaBits + W₀ + 1) hb
      calc W₀ + 1000 + w.ell + w.kappaBits + 1
          ≤ 2000 * (w.ell + w.kappaBits + W₀ + 1) := by omega
        _ ≤ 2000 * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) := hc
    have h3 : (K + 2000) * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) =
        K * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) +
        2000 * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) := by ring
    have hsum := (Nat.add_le_add h1 h2).trans_eq h3.symm
    change K * (A_setup + 100) * (j + 1) * (w.ell + 1) + W₀ + 1000 + w.ell + w.kappaBits + 1 ≤ _
    have hassoc : K * (A_setup + 100) * (j + 1) * (w.ell + 1) + W₀ + 1000 + w.ell + w.kappaBits + 1 =
        K * (A_setup + 100) * (j + 1) * (w.ell + 1) + (W₀ + 1000 + w.ell + w.kappaBits + 1) := by ring
    exact hassoc.le.trans hsum
  have hsu : BlockStep.sizeUnit (Rpub : ℝ) j (wData A_setup A_p j w.ell W₀) w.kappaBits =
      (j + 1) * (wData A_setup A_p j w.ell W₀ + w.ell + w.kappaBits + 1) := by
    unfold BlockStep.sizeUnit; rw [hell]
  have h1 : 10000 * BlockStep.sizeUnit (Rpub : ℝ) j (wData A_setup A_p j w.ell W₀) w.kappaBits ≤
      (j + 1) * (cwMin A_setup A_p * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := by
    rw [hsu]
    have hstep := Nat.mul_le_mul_left (10000 * (j + 1)) hW
    have hK : 10000 * (K + 2000) ≤ 20000 * (10000000 + 25 * A_p + 2000) := by
      unfold K; nlinarith
    have hKA := Nat.mul_le_mul_right (A_setup + 100) hK
    have hmul := Nat.mul_le_mul_right ((j + 1) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) hKA
    calc 10000 * ((j + 1) * (wData A_setup A_p j w.ell W₀ + w.ell + w.kappaBits + 1))
        = 10000 * (j + 1) * (wData A_setup A_p j w.ell W₀ + w.ell + w.kappaBits + 1) := by ring
      _ ≤ 10000 * (j + 1) *
            ((K + 2000) * (A_setup + 100) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := hstep
      _ = 10000 * (K + 2000) * (A_setup + 100) *
            ((j + 1) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := by ring
      _ ≤ 20000 * (10000000 + 25 * A_p + 2000) * (A_setup + 100) *
            ((j + 1) * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := hmul
      _ = (j + 1) * (cwMin A_setup A_p * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := by
            unfold cwMin; ring
  have h2 := hw.unit_ge
  have h3 : (j + 1) * (cwMin A_setup A_p * (j + 1) * (w.ell + w.kappaBits + W₀ + 1)) ≤
      (j + 1) * (C_w * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) +
        w.ell + w.kappaBits + W₀ + 1) := by
    refine Nat.mul_le_mul_left _ ?_
    have h4 := Nat.mul_le_mul_right ((j + 1) * (w.ell + w.kappaBits + W₀ + 1)) hCw
    have e1 : cwMin A_setup A_p * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) =
        cwMin A_setup A_p * ((j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := by ring
    have e2 : C_w * (j + 1) * (w.ell + w.kappaBits + W₀ + 1) =
        C_w * ((j + 1) * (w.ell + w.kappaBits + W₀ + 1)) := by ring
    omega
  exact h1.trans (h3.trans h2)

theorem frameBound_eq_mkStep (u Z : ℕ) (hZ : Z = 2 ^ u) :
    BlockStep.frameBound u = 2 ^ 52 * Z ^ 388 := by
  unfold BlockStep.frameBound BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.upperBits
  have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
  rw [h16, ← pow_mul, hZ, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem gridBase_eq_mkStep (u Z : ℕ) (hZ : Z = 2 ^ u) :
    64 * Z ^ 2 = 2 ^ (2 * u + 6) := by
  rw [hZ, ← pow_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]
  congr 1
  ring

/-- `priceAllowance` bound for any active cursor on `scheduleAt d τ`. -/
theorem priceAllowance_le_pow {I : BlockInstance} (d : Problem I) (τ : ℝ) (C_price : ℕ)
    (c : BlockCursor I) (hvalid : (scheduleAt d τ).Valid c.phase)
    (hleft : c.left ≤ (scheduleAt d τ).refinements) :
    let ell := scaleBits d.R
    priceAllowance (scheduleAt d τ) C_price c.phase c.left ≤
      2 ^ (32 * ell + 21) * C_price := by
  intro ell
  unfold priceAllowance spent
  have hdoub : doubles c.phase ≤ 12 * ell := by
    cases hph : c.phase with
    | penalty _ => simp [doubles]
    | objective k =>
      rw [hph] at hvalid
      exact hvalid
  have hrank : (scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements ≤
      2 ^ (20 * ell + 21) := by
    have h1 : (scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements =
        (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1 := by
      simp [Schedule.rank, Schedule.stagesLeft, scheduleAt, chosenScheduleAt, ell]
    rw [h1]
    have hpow2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
      intro n; induction n with | zero => norm_num | succ k ih => rw [pow_succ]; omega
    have ha : 20 * ell + 1 ≤ 2 ^ (5 + ell) := by
      have := hpow2 ell
      rw [pow_add]
      have : 2 ^ 5 = 32 := by norm_num
      omega
    have hb : 169 * ell + 1 ≤ 2 ^ (8 + ell) := by
      have := hpow2 ell
      rw [pow_add]
      have : 2 ^ 8 = 256 := by norm_num
      omega
    have hprod : (20 * ell + 1) * (169 * ell + 1) ≤ 2 ^ (13 + 2 * ell) := by
      calc (20 * ell + 1) * (169 * ell + 1)
          ≤ 2 ^ (5 + ell) * 2 ^ (8 + ell) := Nat.mul_le_mul ha hb
        _ = 2 ^ (13 + 2 * ell) := by rw [← pow_add]; congr 1; omega
    have hpow_le : 2 ^ (13 + 2 * ell) ≤ 2 ^ (20 * ell + 20) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlin : 169 * ell + 1 ≤ 2 ^ (20 * ell + 20) :=
      hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h21 : 2 ^ (20 * ell + 21) = 2 ^ (20 * ell + 20) + 2 ^ (20 * ell + 20) := by
      rw [pow_succ]; omega
    have hsum : (8 * ell + 12 * ell + 1) * (169 * ell + 1) = (20 * ell + 1) * (169 * ell + 1) := by
      ring
    omega
  have hsp : (scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements -
      (scheduleAt d τ).rank c.phase c.left ≤ 2 ^ (20 * ell + 21) :=
    (Nat.sub_le _ _).trans hrank
  calc 2 ^ doubles c.phase *
        (((scheduleAt d τ).rank (.penalty 0) (scheduleAt d τ).refinements -
          (scheduleAt d τ).rank c.phase c.left) * C_price)
      ≤ 2 ^ (12 * ell) * (2 ^ (20 * ell + 21) * C_price) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdoub) (Nat.mul_le_mul_right _ hsp)
    _ = 2 ^ (32 * ell + 21) * C_price := by
        rw [← Nat.mul_assoc, ← pow_add]; congr 2; omega

/-! ## 3. `pIn_zero` trick: `A_setup`-independent bounds on `denominatorBits`, `stepF`, `alphaF` -/

/-- Replace `floorScale` with `1` in `Params.Input` without altering `Params.Reads`, `stepF`,
or `alphaF`. -/
def withUnitFloor (x : Params.Input) : Params.Input :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, 1)

theorem params_reads_withUnitFloor {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    {c : Call d q overlap} {k : ℕ} {x : Params.Input} (h : Params.Reads c k x) :
    Params.Reads c k (withUnitFloor x) :=
  ⟨h.B, h.m, h.J, h.K, h.cuts, h.budget, h.left, h.quality, h.overlap, h.k, h.L, h.eps⟩

private theorem const_le_pow {v x : ℝ} {m : ℕ} (hx : 2 ≤ x) (hv : v ≤ 2 ^ m) : v ≤ x ^ m :=
  hv.trans (pow_le_pow_left₀ two_pos.le hx m)

/-- `A_setup`-independent bit-size bound on `withUnitFloor (mkParamsInput' cfg cutsLen left)`. -/
theorem withUnitFloor_size_le {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {cutsLen left : ℕ}
    (hcuts : cutsLen ≤ (cutOverlap (Rpub : ℝ)) * ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hleft : left ≤ 169 * w.ell) :
    (withUnitFloor (mkParamsInput' cfg cutsLen left)).size ≤
      20 * (cutDegree a_hier + 1) * (w.ell + 1) := by
  have hps := hcfg.paramsStatic
  have hell : w.ell = scaleBits (Rpub : ℝ) := hw.ell_eq
  have hR_le_B : Rpub ≤ w.B := by
    rw [hw.B_eq, hell]
    have h1 : (Rpub : ℝ) ≤ (2 : ℝ) ^ scaleBits (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    exact_mod_cast h1
  have hB1 : 1 ≤ w.B := by rw [hw.B_eq]; exact Nat.one_le_two_pow
  have h2R : (2 : ℝ) ≤ Rpub := by exact_mod_cast hR2
  have hqual_le : w.quality ≤ 2 ^ (cutDegree a_hier * w.ell) := by
    have h1 : cutQuality (Rpub : ℝ) a_hier ≤ dyadicScale (Rpub : ℝ) ^ cutDegree a_hier :=
      cutQuality_pow h2R a_hier
    rw [← hw.quality_eq] at h1
    have h2 : (dyadicScale (Rpub : ℝ) : ℝ) ^ cutDegree a_hier =
        ((2 ^ (cutDegree a_hier * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale; rw [← hell, ← pow_mul, mul_comm w.ell]; push_cast; rfl
    rw [h2] at h1; exact_mod_cast h1
  have hov_le : w.overlap ≤ 2 ^ (cutDegree a_hier * w.ell) := by
    have h1 : (cutOverlap (Rpub : ℝ) : ℝ) ≤ dyadicScale (Rpub : ℝ) ^ cutDegree a_hier :=
      cutOverlap_pow h2R a_hier
    rw [← hw.overlap_eq] at h1
    have h2 : (dyadicScale (Rpub : ℝ) : ℝ) ^ cutDegree a_hier =
        ((2 ^ (cutDegree a_hier * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale; rw [← hell, ← pow_mul, mul_comm w.ell]; push_cast; rfl
    rw [h2] at h1; exact_mod_cast h1
  have hLden : ci.Lden ≤ w.B ^ 2 :=
    ci.Lden_le.trans (Nat.pow_le_pow_left ((show ci.net.U ≤ Rpub by omega).trans hR_le_B) 2)
  have hLnum : ci.Lnum ≤ w.B ^ 3 := by
    have h1 : (ci.Lnum : ℝ) ≤ (Rpub : ℝ) * ci.Lden :=
      (div_le_iff₀ (by exact_mod_cast ci.Lden_pos)).mp hRcurv
    have h2 : ci.Lnum ≤ Rpub * ci.Lden := by exact_mod_cast h1
    calc ci.Lnum ≤ Rpub * ci.Lden := h2
      _ ≤ w.B * w.B ^ 2 := Nat.mul_le_mul hR_le_B hLden
      _ = w.B ^ 3 := by ring
  have hJ : ci.J ≤ ci.net.m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective ci.group ci.onto
  have hk_le : ci.arity ≤ ci.net.m := ci_arity_le_m ci hm num
  have hIn : (ci.inst.joinWith ci.net.startFlow num).n ≤ ci.net.n :=
    ci.inst.G.joinedWith_size num hm
  have hcuts_pow : cutsLen ≤ 2 ^ ((cutDegree a_hier + 1) * w.ell) := by
    have hnm : (ci.inst.joinWith ci.net.startFlow num).n +
        (ci.inst.joinWith ci.net.startFlow num).m ≤ w.B :=
      (show _ ≤ Rpub by change _ + ci.net.m ≤ Rpub; omega).trans hR_le_B
    calc cutsLen ≤ cutOverlap (Rpub : ℝ) * _ := hcuts
      _ = w.overlap * _ := by rw [hw.overlap_eq]
      _ ≤ 2 ^ (cutDegree a_hier * w.ell) * 2 ^ w.ell := Nat.mul_le_mul hov_le (hw.B_eq ▸ hnm)
      _ = 2 ^ ((cutDegree a_hier + 1) * w.ell) := by rw [← pow_add]; congr 1; ring
  set E := 10 * (cutDegree a_hier + 1) * (w.ell + 1) with hEdef
  have hpow : ∀ t, t ≤ E → 2 ^ t ≤ 2 ^ E := fun t ht => Nat.pow_le_pow_right (by norm_num) ht
  have h10w : 10 * (w.ell + 1) ≤ E := by
    rw [hEdef]
    have h1 := Nat.mul_le_mul_left 10 (show 1 ≤ cutDegree a_hier + 1 by omega)
    simpa using Nat.mul_le_mul_right (w.ell + 1) h1
  have hle_E : ∀ x : ℕ, x ≤ w.B → x ≤ 2 ^ E := fun x hx =>
    hx.trans (hw.B_eq ▸ hpow w.ell (by omega))
  have hB3 : w.B ^ 3 ≤ 2 ^ E := by
    rw [hw.B_eq, ← pow_mul]; exact hpow (w.ell * 3) (by omega)
  have hcd_le : (cutDegree a_hier + 1) * w.ell ≤ E := by
    rw [hEdef]
    have h1 : 1 * (cutDegree a_hier + 1) * w.ell ≤ 10 * (cutDegree a_hier + 1) * (w.ell + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    simpa using h1
  have hleft_le : left ≤ 2 ^ E := by
    have h3 : w.ell + 1 ≤ 2 ^ w.ell := by
      induction w.ell with | zero => norm_num | succ k ih => rw [pow_succ]; omega
    have h1 : 169 * w.ell ≤ 2 ^ (10 * (w.ell + 1)) := by
      calc 169 * w.ell ≤ 1024 * (w.ell + 1) := by omega
        _ = 2 ^ 10 * (w.ell + 1) := by norm_num
        _ ≤ 2 ^ 10 * 2 ^ w.ell := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (10 + w.ell) := (pow_add 2 10 w.ell).symm
        _ ≤ 2 ^ (10 * (w.ell + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (hleft.trans h1).trans (hpow _ h10w)
  have hsum :
      w.B + 1 + ci.net.m + ci.J + ci.K + cutsLen + left + w.quality + w.overlap +
        ci.arity + ci.Lnum + ci.Lden + ci.net.eps + ci.net.U ≤ 2 ^ (E + 4) := by
    have h1 : w.B ≤ 2 ^ E := hle_E w.B le_rfl
    have h2 : ci.net.m ≤ 2 ^ E := hle_E ci.net.m ((show ci.net.m ≤ Rpub by omega).trans hR_le_B)
    have h3 : ci.J ≤ 2 ^ E := hle_E ci.J ((hJ.trans (by omega : ci.net.m ≤ Rpub)).trans hR_le_B)
    have h4 : ci.K ≤ 2 ^ E := hle_E ci.K ((show ci.K ≤ Rpub by omega).trans hR_le_B)
    have h5 : cutsLen ≤ 2 ^ E := hcuts_pow.trans (hpow _ hcd_le)
    have h6 : w.quality ≤ 2 ^ E :=
      hqual_le.trans (hpow _ ((Nat.mul_le_mul_right _ (by omega)).trans hcd_le))
    have h7 : w.overlap ≤ 2 ^ E :=
      hov_le.trans (hpow _ ((Nat.mul_le_mul_right _ (by omega)).trans hcd_le))
    have h8 : ci.arity ≤ 2 ^ E := hle_E ci.arity ((hk_le.trans (by omega)).trans hR_le_B)
    have h9 : ci.Lnum ≤ 2 ^ E := hLnum.trans hB3
    have h10 : ci.Lden ≤ 2 ^ E := hLden.trans (le_trans (Nat.pow_le_pow_right hB1 (by norm_num)) hB3)
    have h11 : ci.net.eps ≤ 2 ^ E :=
      hle_E ci.net.eps ((ci.valid.eps_le.trans (by omega : ci.net.U ≤ Rpub)).trans hR_le_B)
    have h12 : ci.net.U ≤ 2 ^ E := hle_E ci.net.U ((show ci.net.U ≤ Rpub by omega).trans hR_le_B)
    have h16 : 2 ^ (E + 4) = 16 * 2 ^ E := by rw [pow_add]; ring
    have h1_le : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    omega
  have hsz : (withUnitFloor (mkParamsInput' cfg cutsLen left)).size ≤ E + 6 := by
    unfold Params.Input.size withUnitFloor
    simp only [mkParamsInput', Params.Input.B, Params.Input.m, Params.Input.J, Params.Input.K,
      Params.Input.cuts, Params.Input.left, Params.Input.quality, Params.Input.overlap,
      Params.Input.k, Params.Input.L, Params.Input.eps, Params.Input.floorScale, hps]
    have := nat_size_le_of_le_pow hsum
    omega
  have hE10 : 10 ≤ E := by
    rw [hEdef]
    have h1 := Nat.mul_le_mul_left 10 (show 1 ≤ cutDegree a_hier + 1 by omega)
    have h2 := Nat.mul_le_mul h1 (show 1 ≤ w.ell + 1 by omega)
    omega
  have h20 : 20 * (cutDegree a_hier + 1) * (w.ell + 1) = 2 * E := by rw [hEdef]; ring
  omega

/-- `CallReads.reserve` holds for `C_price := priceReserveCap A_setup (cutDegree a_hier) w.ell`
whenever `A_p ≤ A_setup` (so `A_p` NEVER multiplies `A_setup`!). -/
theorem callReads_reserve {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup A_p C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (hAp_le : A_p ≤ A_setup)
    (hpar_bnd : ∀ x : Params.Input,
      let y := Params.params x
      ∀ a ∈ [y.n, y.stepH.1, y.stepAlpha.1], a ≤ 2 ^ (A_p * x.size))
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ} {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (cuts : List (Finset (Fin ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      cuts (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ))) :
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let τ := certTau d.L ci.net.U
    let S := pointGrid (ci.toParsed Rpub) w
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price S hLive hTrim cuts hgood
    let pIn := mkParamsInput' cfg cuts.length c.left
    let pOut := Params.params pIn
    let j := cutDegree a_hier
    (2 * cutOverlap d.R + 1) *
      ((pOut.stepAlpha.1 * pOut.stepH.1) * S * S *
        ⌊(pOut.n : ℝ) * cutoff (initialBound call)⌋₊) ≤
      priceReserveCap A_setup j w.ell := by
  intro d τ S call pIn pOut j
  have hI_cuts : cuts.length ≤ cutOverlap (Rpub : ℝ) *
      ((ci.inst.joinWith ci.net.startFlow num).n +
        (ci.inst.joinWith ci.net.startFlow num).m) := by
    have h1 := hgood.overlap
    have hne := hgood.nonempty
    -- Sum of cut sizes ≤ overlap * (n + m), and each cut has size ≥ 1.
    have hsum : cuts.length ≤ (cuts.map Finset.card).sum := by
      have : ∀ l : List (Finset (Fin ((ci.inst.joinWith ci.net.startFlow num).n +
          (ci.inst.joinWith ci.net.startFlow num).m))),
          (∀ C ∈ l, 1 ≤ C.card) → l.length ≤ (l.map Finset.card).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hl x (by simp)
          have h2 := ih (fun y hy => hl y (by simp [hy]))
          omega
      exact this cuts fun C hC => Finset.card_pos.mpr (hne C hC)
    have hvol : (cuts.map Finset.card).sum ≤ cutOverlap (Rpub : ℝ) *
        ((ci.inst.joinWith ci.net.startFlow num).n +
          (ci.inst.joinWith ci.net.startFlow num).m) := by
      have hw1 := h1.weighted (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hw1
      have hlist : (cuts.map Finset.card).sum = ∑ k : Fin cuts.length, (cuts.get k).card := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [hlist]; exact hw1
    exact hsum.trans hvol
  have hleft : c.left ≤ 169 * w.ell := by
    have h1 := hLive.active.refinements_le
    change c.left ≤ 169 * scaleBits (Rpub : ℝ) at h1
    rwa [← hw.ell_eq] at h1
  have hsz0 := withUnitFloor_size_le ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
    hcfg hI_cuts hleft
  let p0 := withUnitFloor pIn
  have hReads_pIn := params_reads_of_cfg ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
    hcfg hLive hTrim cuts hgood
  have hPCorr_pIn := Params.params_correct call (ci_blockWidth ci num) pIn hReads_pIn
  have hPCorr_p0 := Params.params_correct call (ci_blockWidth ci num) p0
    (params_reads_withUnitFloor hReads_pIn)
  have hstepH : pOut.stepH.1 ≤ 2 ^ (A_p * p0.size) := by
    have heq : pOut.stepH = (Params.params p0).stepH := rfl
    rw [heq]
    exact hpar_bnd p0 _ (by simp)
  have hstepAlpha : pOut.stepAlpha.1 ≤ 2 ^ (A_p * p0.size) := by
    have heq : pOut.stepAlpha = (Params.params p0).stepAlpha := rfl
    rw [heq]
    exact hpar_bnd p0 _ (by simp)
  have hdenPow : CallSetup.denominator call (ci_blockWidth ci num) ≤ 2 ^ (A_p * p0.size) := by
    have h1 : (Params.params p0).n = 2 * max 1 (CallSetup.denominator call (ci_blockWidth ci num)) :=
      hPCorr_p0.1
    have h2 : CallSetup.denominator call (ci_blockWidth ci num) ≤ (Params.params p0).n := by
      rw [h1]; have := le_max_right 1 (CallSetup.denominator call (ci_blockWidth ci num)); omega
    exact h2.trans (hpar_bnd p0 _ (by simp))
  have hn_le : pOut.n ≤ 2 ^ (20 * (A_setup + 1) * (j + 1) * (w.ell + 1) + 1) := by
    have hfl_eq : pIn.floorScale = w.floorScale := by
      simp [pIn, mkParamsInput', Params.Input.floorScale, hcfg.paramsStatic]
    have h1 : pOut.n = 2 * max w.floorScale (CallSetup.denominator call (ci_blockWidth ci num)) := by
      rw [← hfl_eq]; exact hPCorr_pIn.1
    rw [h1]
    have hfl : w.floorScale ≤ 2 ^ (20 * (A_setup + 1) * (j + 1) * (w.ell + 1)) := by
      rw [hw.floorScale_eq]
      exact Nat.pow_le_pow_right (by norm_num) (by
        have ha : A_setup ≤ 20 * (A_setup + 1) := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) (by omega))
    have hd2 : CallSetup.denominator call (ci_blockWidth ci num) ≤
        2 ^ (20 * (A_setup + 1) * (j + 1) * (w.ell + 1)) := by
      refine hdenPow.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      calc A_p * p0.size ≤ A_p * (20 * (j + 1) * (w.ell + 1)) := Nat.mul_le_mul_left _ hsz0
        _ = 20 * A_p * (j + 1) * (w.ell + 1) := by ring
        _ ≤ 20 * (A_setup + 1) * (j + 1) * (w.ell + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hmx : max w.floorScale (CallSetup.denominator call (ci_blockWidth ci num)) ≤
        2 ^ (20 * (A_setup + 1) * (j + 1) * (w.ell + 1)) := max_le hfl hd2
    rw [pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 hmx
  have hS_le : S ≤ 2 ^ (262 * w.ell) := by
    have hU : ci.net.U ≤ 2 ^ w.ell := by
      have h1 : (ci.net.U : ℝ) ≤ (Rpub : ℝ) := by exact_mod_cast (show ci.net.U ≤ Rpub by omega)
      have h2 : (Rpub : ℝ) ≤ (2 : ℝ) ^ scaleBits (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
      rw [← hw.ell_eq] at h2
      exact_mod_cast (h1.trans h2)
    change ci.net.U * ci.net.U * w.B ^ 260 ≤ 2 ^ (262 * w.ell)
    rw [hw.B_eq, ← pow_mul]
    calc ci.net.U * ci.net.U * 2 ^ (w.ell * 260)
        ≤ 2 ^ w.ell * 2 ^ w.ell * 2 ^ (w.ell * 260) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hU hU)
      _ = 2 ^ (262 * w.ell) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hEnv := BlockFlow.Ipm.Nonlinear.Size.hierarchy_envelope a_hier call
  have hmass : 2 * cutOverlap d.R + 1 ≤ 2 ^ ((j + 2) * w.ell) := by
    have h1 : (2 * (cutOverlap d.R : ℝ) + 1) ≤ dyadicScale d.R ^ (j + 2) := hEnv.rowMass
    have h2 : dyadicScale d.R ^ (j + 2) = ((2 ^ ((j + 2) * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale; change ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ (j + 2) = _
      rw [← hw.ell_eq, ← pow_mul, mul_comm w.ell]; push_cast; rfl
    rw [h2] at h1
    exact_mod_cast h1
  have hcut_le : ⌊(pOut.n : ℝ) * cutoff (initialBound call)⌋₊ ≤
      pOut.n * 2 ^ ((j + 29) * w.ell) := by
    have hU : initialBound call ≤ dyadicScale d.R ^ (j + 20) := hEnv.U_upper
    have hB2 : (2 : ℝ) ≤ dyadicScale d.R := d.data.two_le.trans (le_dyadicScale d.R)
    have h260 : (260 : ℝ) ≤ dyadicScale d.R ^ 9 :=
      const_le_pow hB2 (by norm_num)
    have hc : cutoff (initialBound call) ≤ dyadicScale d.R ^ (j + 29) := by
      unfold cutoff
      rw [show j + 29 = 9 + (j + 20) by omega, pow_add]
      exact mul_le_mul h260 hU (by linarith [initialBound_one call]) (by positivity)
    have h2 : dyadicScale d.R ^ (j + 29) = ((2 ^ ((j + 29) * w.ell) : ℕ) : ℝ) := by
      unfold dyadicScale; change ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ (j + 29) = _
      rw [← hw.ell_eq, ← pow_mul, mul_comm w.ell]; push_cast; rfl
    rw [h2] at hc
    refine Nat.floor_le_of_le ?_
    calc (pOut.n : ℝ) * cutoff (initialBound call)
        ≤ (pOut.n : ℝ) * ((2 ^ ((j + 29) * w.ell) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = ((pOut.n * 2 ^ ((j + 29) * w.ell) : ℕ) : ℝ) := by push_cast; rfl
  have hAp_sz : A_p * p0.size ≤ 20 * (A_setup + 1) * (j + 1) * (w.ell + 1) := by
    calc A_p * p0.size ≤ A_p * (20 * (j + 1) * (w.ell + 1)) := Nat.mul_le_mul_left _ hsz0
      _ = 20 * A_p * (j + 1) * (w.ell + 1) := by ring
      _ ≤ 20 * (A_setup + 1) * (j + 1) * (w.ell + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  set B_exp := 20 * (A_setup + 1) * (j + 1) * (w.ell + 1) with hBexp
  have hstepAlpha' : pOut.stepAlpha.1 ≤ 2 ^ B_exp :=
    hstepAlpha.trans (Nat.pow_le_pow_right (by norm_num) hAp_sz)
  have hstepH' : pOut.stepH.1 ≤ 2 ^ B_exp :=
    hstepH.trans (Nat.pow_le_pow_right (by norm_num) hAp_sz)
  have hprice_cap : ⌊(pOut.n : ℝ) * cutoff (initialBound call)⌋₊ ≤
      2 ^ (B_exp + 1 + (j + 29) * w.ell) := by
    calc ⌊(pOut.n : ℝ) * cutoff (initialBound call)⌋₊
        ≤ pOut.n * 2 ^ ((j + 29) * w.ell) := hcut_le
      _ ≤ 2 ^ (B_exp + 1) * 2 ^ ((j + 29) * w.ell) := Nat.mul_le_mul_right _ hn_le
      _ = 2 ^ (B_exp + 1 + (j + 29) * w.ell) := (pow_add 2 _ _).symm
  calc (2 * cutOverlap d.R + 1) *
        (pOut.stepAlpha.1 * pOut.stepH.1 * S * S * ⌊(pOut.n : ℝ) * cutoff (initialBound call)⌋₊)
      ≤ 2 ^ ((j + 2) * w.ell) *
        (2 ^ B_exp * 2 ^ B_exp * 2 ^ (262 * w.ell) * 2 ^ (262 * w.ell) *
          2 ^ (B_exp + 1 + (j + 29) * w.ell)) := by
        refine Nat.mul_le_mul hmass ?_
        refine Nat.mul_le_mul ?_ hprice_cap
        refine Nat.mul_le_mul ?_ hS_le
        refine Nat.mul_le_mul ?_ hS_le
        exact Nat.mul_le_mul hstepAlpha' hstepH'
    _ = 2 ^ ((j + 2) * w.ell + B_exp + B_exp + 262 * w.ell + 262 * w.ell +
          (B_exp + 1 + (j + 29) * w.ell)) := by
        simp only [← pow_add]; congr 1; omega
    _ ≤ priceReserveCap A_setup j w.ell := by
        unfold priceReserveCap
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : B_exp ≤ 20 * (A_setup + 100) * (j + 1) * (w.ell + 1) := by
          rw [hBexp]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have h2 : (j + 2) * w.ell ≤ 2 * (j + 1) * (w.ell + 1) := by
          have : j + 2 ≤ 2 * (j + 1) := by omega
          exact Nat.mul_le_mul this (by omega)
        have h3 : (j + 29) * w.ell ≤ 29 * (j + 1) * (w.ell + 1) := by
          have : j + 29 ≤ 29 * (j + 1) := by omega
          exact Nat.mul_le_mul this (by omega)
        have h4 : 262 * w.ell ≤ 262 * (j + 1) * (w.ell + 1) := by
          have : 262 ≤ 262 * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          exact Nat.mul_le_mul this (by omega)
        have h5 : 1 ≤ (j + 1) * (w.ell + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have h6 : (j + 1) * (w.ell + 1) ≤ (A_setup + 100) * (j + 1) * (w.ell + 1) := by
          have := Nat.mul_le_mul_right ((j + 1) * (w.ell + 1)) (show 1 ≤ A_setup + 100 by omega)
          simpa [Nat.mul_assoc] using this
        have h7 : 5000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) =
            5000000 * ((A_setup + 100) * (j + 1) * (w.ell + 1)) := by ring
        have h8 : 20 * (A_setup + 100) * (j + 1) * (w.ell + 1) =
            20 * ((A_setup + 100) * (j + 1) * (w.ell + 1)) := by ring
        have h2' : 2 * (j + 1) * (w.ell + 1) ≤ 2 * ((A_setup + 100) * (j + 1) * (w.ell + 1)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h6
        have h3' : 29 * (j + 1) * (w.ell + 1) ≤ 29 * ((A_setup + 100) * (j + 1) * (w.ell + 1)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 29 h6
        have h4' : 262 * (j + 1) * (w.ell + 1) ≤ 262 * ((A_setup + 100) * (j + 1) * (w.ell + 1)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 262 h6
        omega

/-! ## 4. `DataWidths` and `Setup.Words.Bounded` -/

set_option maxHeartbeats 2000000 in
-- large case split over all fields of `DataWidths` and `Setup.Words.Bounded`
/-- `BlockStep.DataWidths`, `ci.W₀ ≤ 2 ^ wData`, and `sWords.Bounded wData vScales`. -/
theorem dataWidths_and_bounded {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup A_p C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (hpar_bnd : ∀ x : Params.Input,
      let y := Params.params x
      let z := y.head
      ∀ a ∈ [y.n, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
        z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2,
        y.h.1.1, y.h.2, y.alpha.1.1, y.alpha.2, y.radius.1.1, y.radius.2,
        y.omega.1.1, y.omega.2, y.rho.1.1, y.rho.2, y.mu.1, y.mu.2,
        y.stepH.1, y.stepH.2, y.stepAlpha.1, y.stepAlpha.2], a ≤ 2 ^ (A_p * x.size))
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {static : Exit.Static} {params : Exit.Params}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ}
    (hCprice : C_price ≤ 2 ^ (10000000 * (A_setup + 100) * (cutDegree a_hier + 1) * (w.ell + 1)))
    {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    (hStage : StageWordsBounded c.stage (2 ^ (60 * w.ell + 60)))
    {r : ℕ} (hr : c.left = r + 1)
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      (Tape.Installed.familyCuts (some f)) (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
    (hnodup : ∀ k : Fin f.count,
      (Segments.slice (Impl.Hierarchy.DriverWords.familyWords f) k.val).Nodup)
    (xs : List ℕ) (i : ℕ) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let τ := certTau d.L ci.net.U
    let S := pointGrid (ci.toParsed Rpub) w
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price S hLive hTrim (Tape.Installed.familyCuts (some f)) hgood
    let st := Loop.sourceState base static params w.ell S cfg ci.store { c with point := q } xs i
    let cutsW := Impl.Hierarchy.DriverWords.familyWords f
    let pOut := Params.params (mkParamsInput' cfg cutsW.1.length c.left)
    let sWords := mkSetupWords' st cutsW pOut
    let wd := wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀
    let vs := vScales A_setup A_p (cutDegree a_hier) w.ell ci.W₀ w.unit
    BlockStep.DataWidths call ci.arity (Setup.ascSize call) (Setup.ascOrder call) wd ∧
    ci.W₀ ≤ 2 ^ wd ∧
    sWords.Bounded wd vs := by
  intro I d τ S call st cutsW pOut sWords wd vs
  set j := cutDegree a_hier
  have hwd_pos : ∀ k, k ≤ wd → 2 ^ k ≤ 2 ^ wd := fun k hk => Nat.pow_le_pow_right (by norm_num) hk
  have hvs_pos : ∀ k, k ≤ vs → 2 ^ k ≤ 2 ^ vs := fun k hk => Nat.pow_le_pow_right (by norm_num) hk
  have hW0_le : ci.W₀ ≤ 2 ^ wd := by
    refine Nat.lt_two_pow_self.le.trans (hwd_pos ci.W₀ ?_)
    unfold wd wData
    have h1 : ci.W₀ ≤ (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) + ci.W₀ :=
      Nat.le_add_left _ _
    exact h1.trans (Nat.le_add_right _ _)
  have hU_le_B : ci.net.U ≤ 2 ^ w.ell := by
    have h1 : (ci.net.U : ℝ) ≤ (Rpub : ℝ) := by exact_mod_cast (show ci.net.U ≤ Rpub by omega)
    have h2 : (Rpub : ℝ) ≤ (2 : ℝ) ^ scaleBits (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    rw [← hw.ell_eq] at h2
    exact_mod_cast (h1.trans h2)
  have hU_pos : 0 < ci.net.U := by exact_mod_cast ci.valid.U_pos
  have hS_pos : 0 < S := by
    have hB : 0 < w.B := by rw [hw.B_eq]; exact Nat.two_pow_pos _
    change 0 < ci.net.U * ci.net.U * w.B ^ 260
    exact Nat.mul_pos (Nat.mul_pos hU_pos hU_pos) (Nat.pow_pos hB)
  have hS_le : S ≤ 2 ^ (262 * w.ell) := by
    change ci.net.U * ci.net.U * w.B ^ 260 ≤ 2 ^ (262 * w.ell)
    rw [hw.B_eq, ← pow_mul]
    calc ci.net.U * ci.net.U * 2 ^ (w.ell * 260)
        ≤ 2 ^ w.ell * 2 ^ w.ell * 2 ^ (w.ell * 260) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hU_le_B hU_le_B)
      _ = 2 ^ (262 * w.ell) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hR_le_B : Rpub ≤ 2 ^ w.ell := by
    have h1 : (Rpub : ℝ) ≤ (2 : ℝ) ^ scaleBits (Rpub : ℝ) := le_dyadicScale (Rpub : ℝ)
    rw [← hw.ell_eq] at h1
    exact_mod_cast h1
  have hIn : I.n ≤ ci.net.n := ci.inst.G.joinedWith_size num hm
  have hJ : I.J ≤ ci.net.m := by
    change ci.J ≤ ci.net.m
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective ci.group ci.onto
  -- Cuts volume and lengths
  have hcutsLen_eq : cutsW.1.length = (Tape.Installed.familyCuts (some f)).length := by
    simp [cutsW, Impl.Hierarchy.DriverWords.familyWords, Segments.encode, Tape.Installed.familyCuts]
  have hcuts_vol : (Tape.Installed.familyCuts (some f)).length ≤ cutOverlap (Rpub : ℝ) * (I.n + I.m) ∧
      cutsW.2.length ≤ cutOverlap (Rpub : ℝ) * (I.n + I.m) := by
    set cuts := Tape.Installed.familyCuts (some f)
    have h1 := hgood.overlap
    have hne := hgood.nonempty
    have hvol : (cuts.map Finset.card).sum ≤ cutOverlap (Rpub : ℝ) * (I.n + I.m) := by
      have hw1 := h1.weighted (fun _ => 1)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hw1
      have hlist : (cuts.map Finset.card).sum = ∑ k : Fin cuts.length, (cuts.get k).card := by
        rw [← List.sum_ofFn]
        congr 1
        apply List.ext_getElem <;> simp
      rw [hlist]; exact hw1
    have hsum_len : cuts.length ≤ (cuts.map Finset.card).sum := by
      have : ∀ l : List (Finset (Fin (I.n + I.m))),
          (∀ C ∈ l, 1 ≤ C.card) → l.length ≤ (l.map Finset.card).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := hl x (by simp)
          have hb := ih (fun y hy => hl y (by simp [hy]))
          omega
      exact this cuts fun C hC => Finset.card_pos.mpr (hne C hC)
    have hflat : cutsW.2.length = (cuts.map Finset.card).sum := by
      have hrow_nd : ∀ k : Fin f.count, (Buckets.row f.rows k).Nodup := by
        intro k
        have hnd := hnodup k
        unfold Impl.Hierarchy.DriverWords.familyWords at hnd
        rw [Segments.slice_encode (by simp [k.isLt])] at hnd
        simp only [List.getElem_ofFn] at hnd
        exact List.Nodup.of_map Fin.val hnd
      have h1 : cutsW.2.length = ∑ k : Fin f.count, (Buckets.row f.rows k).length := by
        unfold cutsW Impl.Hierarchy.DriverWords.familyWords Segments.encode
        simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
      have h2 : (cuts.map Finset.card).sum =
          ∑ k : Fin f.count, (Buckets.row f.rows k).toFinset.card := by
        have hlist : cuts.map Finset.card =
            List.ofFn (fun k : Fin f.count => (Buckets.row f.rows k).toFinset.card) := by
          apply List.ext_getElem
          · simp [cuts, Tape.Installed.familyCuts]
          · intro idx hi hj
            simp [cuts, Tape.Installed.familyCuts, Buckets.row]
        rw [hlist, List.sum_ofFn]
      rw [h1, h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (List.toFinset_card_of_nodup (hrow_nd k)).symm
    exact ⟨hsum_len.trans hvol, hflat ▸ hvol⟩
  have hleft : c.left ≤ 169 * w.ell := by
    have h1 := hLive.active.refinements_le
    change c.left ≤ 169 * scaleBits (Rpub : ℝ) at h1
    rwa [← hw.ell_eq] at h1
  have hsz := params_size_le ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
    hcfg (hcutsLen_eq ▸ hcuts_vol.1) hleft
  have hp_le_wd : A_p * (mkParamsInput' cfg cutsW.1.length c.left).size ≤ wd := by
    unfold wd wData
    have h1 := Nat.mul_le_mul_left A_p hsz
    have h3 : 20 * A_p * (A_setup + 100) * (j + 1) * (w.ell + 1) ≤
        (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    calc A_p * (mkParamsInput' cfg cutsW.1.length c.left).size
        ≤ A_p * (20 * (A_setup + 100) * (j + 1) * (w.ell + 1)) := h1
      _ = 20 * A_p * (A_setup + 100) * (j + 1) * (w.ell + 1) := by ring
      _ ≤ (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) := h3
      _ ≤ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hpOut_le : ∀ a ∈ [pOut.n, pOut.head.1, pOut.head.2.1, pOut.head.2.2.1, pOut.head.2.2.2.1,
      pOut.head.2.2.2.2.1, pOut.head.2.2.2.2.2.1, pOut.head.2.2.2.2.2.2.1,
      pOut.head.2.2.2.2.2.2.2,
      pOut.h.1.1, pOut.h.2, pOut.alpha.1.1, pOut.alpha.2, pOut.radius.1.1, pOut.radius.2,
      pOut.omega.1.1, pOut.omega.2, pOut.rho.1.1, pOut.rho.2, pOut.mu.1, pOut.mu.2,
      pOut.stepH.1, pOut.stepH.2, pOut.stepAlpha.1, pOut.stepAlpha.2], a ≤ 2 ^ wd := fun a ha =>
    (hpar_bnd _ a ha).trans (hwd_pos _ hp_le_wd)
  -- Key exponent helper: `10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 500 * (j + 1) * (w.ell + 1) + 500 ≤ wd`
  have hBase_le_wd : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
      500 * (j + 1) * (w.ell + 1) + 500 ≤ wd := by
    unfold wd wData
    have h1 : 500 * (j + 1) * (w.ell + 1) ≤
        500 * (A_setup + 100) * (j + 1) * (w.ell + 1) := by
      have ha : 500 ≤ 500 * (A_setup + 100) := Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    have h2 : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
        500 * (A_setup + 100) * (j + 1) * (w.ell + 1) ≤
        (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) := by
      have ha : (10000000 + 500) * (A_setup + 100) * (j + 1) * (w.ell + 1) ≤
          (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      calc _ = (10000000 + 500) * (A_setup + 100) * (j + 1) * (w.ell + 1) := by ring
        _ ≤ _ := ha
    have h3 : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
        500 * (j + 1) * (w.ell + 1) ≤
        (10000000 + 25 * A_p + 1000) * (A_setup + 100) * (j + 1) * (w.ell + 1) :=
      (Nat.add_le_add_left h1 _).trans h2
    exact Nat.add_le_add (h3.trans (Nat.le_add_right _ _)) (by norm_num)
  have h500_le_wd : 500 * (j + 1) * (w.ell + 1) + 500 ≤ wd := by omega
  have h500ell : 500 * (w.ell + 1) + 500 ≤ wd := by
    have : 500 * (w.ell + 1) ≤ 500 * (j + 1) * (w.ell + 1) := by
      have ha : 500 ≤ 500 * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact Nat.mul_le_mul_right _ ha
    omega
  -- Primal and price bounds
  have hInR : InRange I d.R (q.primal S) :=
    trimReady_inRange d τ (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv) hr hLive hTrim
  have h25 : ((w.B ^ 25 : ℕ) : ℝ) = dyadicScale d.R ^ 25 := by
    rw [hw.B_eq]; unfold dyadicScale; change (((2 ^ w.ell) ^ 25 : ℕ) : ℝ) = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 25
    rw [hw.ell_eq]; push_cast; rfl
  have h10 : ((w.B ^ 10 : ℕ) : ℝ) = dyadicScale d.R ^ 10 := by
    rw [hw.B_eq]; unfold dyadicScale; change (((2 ^ w.ell) ^ 10 : ℕ) : ℝ) = ((2 : ℝ) ^ scaleBits (Rpub : ℝ)) ^ 10
    rw [hw.ell_eq]; push_cast; rfl
  have hprimal_le : ∀ a : I.Coord, q.primalNum a ≤ 2 ^ (272 * w.ell) := by
    intro a
    have h1 := ((inRange_words d hS_pos h25 h10 q).mp hInR a).2
    have hB10 : w.B ^ 10 = 2 ^ (10 * w.ell) := by rw [hw.B_eq, ← pow_mul]; congr 1; ring
    calc q.primalNum a ≤ w.B ^ 10 * S := h1
      _ ≤ 2 ^ (10 * w.ell) * 2 ^ (262 * w.ell) := hB10 ▸ Nat.mul_le_mul_left _ hS_le
      _ = 2 ^ (272 * w.ell) := by rw [← pow_add]; congr 1; ring
  have hprice_allow : priceAllowance (scheduleAt d τ) C_price c.phase c.left ≤
      2 ^ (10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21) := by
    have hpa := priceAllowance_le_pow d τ C_price c hLive.active.valid hLive.active.refinements_le
    change priceAllowance (scheduleAt d τ) C_price c.phase c.left ≤
      2 ^ (32 * scaleBits (Rpub : ℝ) + 21) * C_price at hpa
    rw [← hw.ell_eq] at hpa
    calc priceAllowance (scheduleAt d τ) C_price c.phase c.left
        ≤ 2 ^ (32 * w.ell + 21) * C_price := hpa
      _ ≤ 2 ^ (32 * w.ell + 21) * 2 ^ (10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1)) :=
          Nat.mul_le_mul_left _ hCprice
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hPbound := hTrim.price
  have hReads := params_reads_of_cfg ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
    hcfg hLive hTrim (Tape.Installed.familyCuts (some f)) hgood
  have hReads' : Params.Reads call ci.arity (mkParamsInput' cfg cutsW.1.length c.left) := by
    rw [hcutsLen_eq]; exact hReads
  have hPCorr := Params.params_correct call (ci_blockWidth ci num) _ hReads'
  -- Part 1: `BlockStep.DataWidths`
  have hDW : BlockStep.DataWidths call ci.arity (Setup.ascSize call) (Setup.ascOrder call) wd := by
    have hRat : ∀ r : Ratio, 0 < r.2 → r.1.1 ≤ 2 ^ wd → r.1.2 = 0 → r.2 ≤ 2 ^ wd →
        ∃ q0 : ℚ, (q0 : ℝ) = (decode r : ℝ) ∧ SignedRatio.Fits (encode q0) wd := by
      intro r hrpos hr1 hr2 hrden
      refine ⟨(r.1.1 : ℚ) / r.2, ?_, signedRatio_fits_of_frac hrpos hr1 hrden⟩
      unfold Engine.RationalWords.decode
      rw [Rat.mkRat_eq_div]
      simp [MachineKit.Signed.domain, hr2]
    have h_h : ∃ q0 : ℚ, (q0 : ℝ) = call.params.h ∧ SignedRatio.Fits (encode q0) wd := by
      rw [← hPCorr.2.2.1.2]
      exact hRat pOut.h hPCorr.2.2.1.1 (hpOut_le _ (by simp)) rfl (hpOut_le _ (by simp))
    have h_al : ∃ q0 : ℚ, (q0 : ℝ) = call.params.alpha ∧ SignedRatio.Fits (encode q0) wd := by
      rw [← hPCorr.2.2.2.1.2]
      exact hRat pOut.alpha hPCorr.2.2.2.1.1 (hpOut_le _ (by simp)) rfl (hpOut_le _ (by simp))
    have h_R : ∃ q0 : ℚ, (q0 : ℝ) = BlockFlow.Ipm.Nonlinear.Cache.Live.R call ∧
        SignedRatio.Fits (encode q0) wd := by
      rw [← hPCorr.2.2.2.2.1.2]
      exact hRat pOut.radius hPCorr.2.2.2.2.1.1 (hpOut_le _ (by simp)) rfl (hpOut_le _ (by simp))
    have h_om : ∃ q0 : ℚ, (q0 : ℝ) = storedTolerance call ci.arity ∧
        SignedRatio.Fits (encode q0) wd := by
      rw [← hPCorr.2.2.2.2.2.1.2]
      exact hRat pOut.omega hPCorr.2.2.2.2.2.1.1 (hpOut_le _ (by simp)) rfl (hpOut_le _ (by simp))
    have h_rho : ∃ q0 : ℚ, (q0 : ℝ) = margin call ci.arity ∧
        SignedRatio.Fits (encode q0) wd := by
      rw [← hPCorr.2.2.2.2.2.2.1.2]
      exact hRat pOut.rho hPCorr.2.2.2.2.2.2.1.1 (hpOut_le _ (by simp)) rfl (hpOut_le _ (by simp))
    have h_tau : ∃ q0 : ℚ, (q0 : ℝ) = call.s.st.tau ∧ SignedRatio.Fits (encode q0) wd := by
      refine ⟨(c.stage.tau.num : ℚ) / c.stage.tau.den, ?_,
        signedRatio_fits_of_frac c.stage.tau.den_pos
          (hStage.1.trans (hwd_pos _ (by omega)))
          (hStage.2.1.trans (hwd_pos _ (by omega)))⟩
      have h1 : c.stage.tau.model = call.s.st.tau := hLive.stage.1
      rw [← h1]; unfold Fraction.model; push_cast; rfl
    refine ⟨fun blk idx a ha => ?_, fun a ha => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- base
        set co := Oracle.coordAt (eC := coordNum I) (eP := cutNum I call.cuts.length)
          (eB := blockNum I) call.hyp call.active.ipm.1.tau_pos.le ((Setup.ascOrder call blk).symm idx).val
        refine ⟨(q.primalNum co : ℚ) / S, ?_,
          signedRatio_fits_of_frac hS_pos ((hprimal_le co).trans (hwd_pos _ (by omega)))
            (hS_le.trans (hwd_pos _ (by omega)))⟩
        change (((q.primalNum co : ℚ) / S : ℚ) : ℝ) = q.primal S co
        push_cast; rfl
      · -- linear
        set co := Oracle.coordAt (eC := coordNum I) (eP := cutNum I call.cuts.length)
          (eB := blockNum I) call.hyp call.active.ipm.1.tau_pos.le ((Setup.ascOrder call blk).symm idx).val with hco
        have hc_eq : c.stage.coeff co = call.s.st.c co := hLive.stage.2 co
        have hlin_eq : (src call blk (Setup.ascOrder call blk)).linear idx = call.s.st.c co := rfl
        rw [hlin_eq, ← hc_eq]
        rcases co with e | (e | l)
        · refine ⟨((c.stage.flow[e.val]'(e.isLt)).num : ℚ) / (c.stage.flow[e.val]'(e.isLt)).den, ?_,
            signedRatio_fits_of_frac (c.stage.flow[e.val]'(e.isLt)).den_pos
              ((hStage.2.2.1 e).1.trans (hwd_pos _ (by omega)))
              ((hStage.2.2.1 e).2.trans (hwd_pos _ (by omega)))⟩
          simp only [BlockStage.coeff, Fraction.model]; push_cast; rfl
        · refine ⟨((c.stage.slack[e.val]'(e.isLt)).num : ℚ) / (c.stage.slack[e.val]'(e.isLt)).den, ?_,
            signedRatio_fits_of_frac (c.stage.slack[e.val]'(e.isLt)).den_pos
              ((hStage.2.2.2.1 e).1.trans (hwd_pos _ (by omega)))
              ((hStage.2.2.2.1 e).2.trans (hwd_pos _ (by omega)))⟩
          simp only [BlockStage.coeff, Fraction.model]; push_cast; rfl
        · refine ⟨((c.stage.load[l.val]'(l.isLt)).num : ℚ) / (c.stage.load[l.val]'(l.isLt)).den, ?_,
            signedRatio_fits_of_frac (c.stage.load[l.val]'(l.isLt)).den_pos
              ((hStage.2.2.2.2 l).1.trans (hwd_pos _ (by omega)))
              ((hStage.2.2.2.2 l).2.trans (hwd_pos _ (by omega)))⟩
          simp only [BlockStage.coeff, Fraction.model]; push_cast; rfl
      · -- price: `I.AT call.s.y co`
        set co := Oracle.coordAt (eC := coordNum I) (eP := cutNum I call.cuts.length)
          (eB := blockNum I) call.hyp call.active.ipm.1.tau_pos.le ((Setup.ascOrder call blk).symm idx).val with hco
        have hpr_eq : (src call blk (Setup.ascOrder call blk)).price idx = I.AT call.s.y co := rfl
        rw [hpr_eq]
        set PA := priceAllowance (scheduleAt d τ) C_price c.phase c.left
        have hPA_le : PA ≤ 2 ^ (10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21) :=
          hprice_allow
        have hS_wd : S ≤ 2 ^ wd := hS_le.trans (hwd_pos _ (by omega))
        have hSU_pos : 0 < S * ci.net.U := Nat.mul_pos hS_pos hU_pos
        have hSU_wd : S * ci.net.U ≤ 2 ^ wd := by
          calc S * ci.net.U ≤ 2 ^ (262 * w.ell) * 2 ^ w.ell := Nat.mul_le_mul hS_le hU_le_B
            _ = 2 ^ (263 * w.ell) := by rw [← pow_add]; congr 1; ring
            _ ≤ 2 ^ wd := hwd_pos _ (by omega)
        have hpart_abs : ∀ p : Parts, magnitude p ≤ PA →
            ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ PA := fun p hp => by
          unfold magnitude at hp; omega
        rcases co with e | (e | l)
        · -- flow coordinate: `(yBal head - yBal tail) + yCap e - (ci.coeff e / U) * yLoad (group e)`
          let ph := q.yBal[(I.G.head e).val]'(I.G.head e).isLt
          let pt := q.yBal[(I.G.tail e).val]'(I.G.tail e).isLt
          let pc := q.yCap[e.val]'e.isLt
          let pl := q.yLoad[(I.group e).val]'(I.group e).isLt
          let ih : ℤ := (ph.1 : ℤ) - ph.2
          let it : ℤ := (pt.1 : ℤ) - pt.2
          let ic : ℤ := (pc.1 : ℤ) - pc.2
          let il : ℤ := (pl.1 : ℤ) - pl.2
          let numZ : ℤ := (ci.net.U : ℤ) * ((ih - it) + ic) - (ci.coeff e : ℤ) * il
          refine ⟨(numZ : ℚ) / (S * ci.net.U : ℕ), ?_, signedRatio_fits_of_int_frac hSU_pos ?_ hSU_wd⟩
          · change (((numZ : ℚ) / (S * ci.net.U : ℕ) : ℚ) : ℝ) =
              (value S ph - value S pt) + value S pc - ((ci.coeff e : ℝ) / ci.net.U) * value S pl
            have hU0 : (ci.net.U : ℝ) ≠ 0 := by exact_mod_cast hU_pos.ne'
            have hS0 : (S : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
            simp only [numZ, ih, it, ic, il, FixedGrid.value, FixedGrid.raw]
            push_cast
            field_simp [hU0, hS0]
          · have h1 := hpart_abs ph (hPbound (.inl (I.G.head e)))
            have h2 := hpart_abs pt (hPbound (.inl (I.G.tail e)))
            have h3 := hpart_abs pc (hPbound (.inr (.inl e)))
            have h4 := hpart_abs pl (hPbound (.inr (.inr (I.group e))))
            have hc : ci.coeff e ≤ ci.net.U ^ 2 := ci.coeff_le e
            have hnum_le : numZ.natAbs ≤ (3 * ci.net.U + ci.net.U ^ 2) * PA := by
              have htri : numZ.natAbs ≤
                  ((ci.net.U : ℤ) * ((ih - it) + ic)).natAbs + ((ci.coeff e : ℤ) * il).natAbs :=
                Int.natAbs_sub_le ((ci.net.U : ℤ) * ((ih - it) + ic)) ((ci.coeff e : ℤ) * il)
              have ha : ((ci.net.U : ℤ) * ((ih - it) + ic)).natAbs ≤ 3 * ci.net.U * PA := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                have hsum3 : ((ih - it) + ic).natAbs ≤ 3 * PA := by
                  have ha1 := Int.natAbs_add_le (ih - it) ic
                  have ha2 := Int.natAbs_sub_le ih it
                  omega
                calc ci.net.U * ((ih - it) + ic).natAbs ≤ ci.net.U * (3 * PA) :=
                      Nat.mul_le_mul_left _ hsum3
                  _ = 3 * ci.net.U * PA := by ring
              have hb : ((ci.coeff e : ℤ) * il).natAbs ≤ ci.net.U ^ 2 * PA := by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.mul_le_mul hc h4
              calc numZ.natAbs ≤ 3 * ci.net.U * PA + ci.net.U ^ 2 * PA :=
                    htri.trans (Nat.add_le_add ha hb)
                _ = (3 * ci.net.U + ci.net.U ^ 2) * PA := by ring
            have hcoef : 3 * ci.net.U + ci.net.U ^ 2 ≤ 4 * 2 ^ (2 * w.ell) := by
              have hU2 : ci.net.U ^ 2 ≤ 2 ^ (2 * w.ell) := by
                calc ci.net.U ^ 2 ≤ (2 ^ w.ell) ^ 2 := Nat.pow_le_pow_left hU_le_B 2
                  _ = 2 ^ (2 * w.ell) := by rw [← pow_mul]; congr 1; ring
              have hU1 : ci.net.U ≤ 2 ^ (2 * w.ell) :=
                hU_le_B.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              omega
            calc numZ.natAbs ≤ 4 * 2 ^ (2 * w.ell) *
                  2 ^ (10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21) :=
                  hnum_le.trans (Nat.mul_le_mul hcoef hPA_le)
              _ = 2 ^ (10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 34 * w.ell + 23) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
              _ ≤ 2 ^ wd := hwd_pos _ (by
                  have h34 : 34 * w.ell + 23 ≤ 500 * (j + 1) * (w.ell + 1) + 500 := by
                    have h500 : 34 * (w.ell + 1) ≤ 500 * (j + 1) * (w.ell + 1) :=
                      Nat.mul_le_mul_right _ (by omega)
                    omega
                  have hlin : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 34 * w.ell + 23 ≤
                      10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
                        500 * (j + 1) * (w.ell + 1) + 500 := by omega
                  exact hlin.trans hBase_le_wd)
        · -- slack coordinate: `yCap e`
          refine ⟨(((q.yCap[e.val]'e.isLt).1 : ℚ) - (q.yCap[e.val]'e.isLt).2) / S, ?_,
            signedRatio_fits_of_parts hS_pos ((hPbound (.inr (.inl e))).trans (hPA_le.trans (hwd_pos _ (by
              have h32 : 32 * w.ell + 21 ≤ 500 * (j + 1) * (w.ell + 1) + 500 := by
                have := Nat.mul_le_mul_right (w.ell + 1) (show 32 ≤ 500 * (j + 1) by omega)
                omega
              have hlin : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21 ≤
                  10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
                    500 * (j + 1) * (w.ell + 1) + 500 := by omega
              exact hlin.trans hBase_le_wd)))) hS_wd⟩
          change (((((q.yCap[e.val]'e.isLt).1 : ℚ) - (q.yCap[e.val]'e.isLt).2) / S : ℚ) : ℝ) =
            value S (q.yCap[e.val]'e.isLt)
          unfold FixedGrid.value; push_cast; rfl
        · -- load coordinate: `yLoad l`
          refine ⟨(((q.yLoad[l.val]'l.isLt).1 : ℚ) - (q.yLoad[l.val]'l.isLt).2) / S, ?_,
            signedRatio_fits_of_parts hS_pos ((hPbound (.inr (.inr l))).trans (hPA_le.trans (hwd_pos _ (by
              have h32 : 32 * w.ell + 21 ≤ 500 * (j + 1) * (w.ell + 1) + 500 := by
                have := Nat.mul_le_mul_right (w.ell + 1) (show 32 ≤ 500 * (j + 1) by omega)
                omega
              have hlin : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21 ≤
                  10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
                    500 * (j + 1) * (w.ell + 1) + 500 := by omega
              exact hlin.trans hBase_le_wd)))) hS_wd⟩
          change (((((q.yLoad[l.val]'l.isLt).1 : ℚ) - (q.yLoad[l.val]'l.isLt).2) / S : ℚ) : ℝ) =
            value S (q.yLoad[l.val]'l.isLt)
          unfold FixedGrid.value; push_cast; rfl
      · -- mult: `I.mult co` (positive integer `≤ I.m + 1 ≤ 2 ^ (w.ell + 1)`)
        set co := Oracle.coordAt (eC := coordNum I) (eP := cutNum I call.cuts.length)
          (eB := blockNum I) call.hyp call.active.ipm.1.tau_pos.le ((Setup.ascOrder call blk).symm idx).val
        have hmu_eq : (src call blk (Setup.ascOrder call blk)).mult idx = I.mult co := rfl
        rw [hmu_eq]
        have hm_le : I.m + 1 ≤ 2 ^ wd := by
          have h1 : I.m ≤ 2 ^ w.ell := (show ci.net.m ≤ Rpub by omega).trans hR_le_B
          have h2 : I.m + 1 ≤ 2 ^ (w.ell + 1) := by rw [pow_succ]; omega
          exact h2.trans (hwd_pos _ (by omega))
        rcases co with e | (e | l)
        · refine ⟨(1 : ℚ) / 1, by push_cast; simp [BlockInstance.mult],
            signedRatio_fits_of_frac Nat.one_pos Nat.one_le_two_pow Nat.one_le_two_pow⟩
        · refine ⟨(1 : ℚ) / 1, by push_cast; simp [BlockInstance.mult],
            signedRatio_fits_of_frac Nat.one_pos Nat.one_le_two_pow Nat.one_le_two_pow⟩
        · have hgs : I.groupSize l ≤ I.m := by
            unfold BlockInstance.groupSize
            calc (Finset.univ.filter fun e : Fin I.m => I.group e = l).card
                ≤ Fintype.card (Fin I.m) := Finset.card_le_univ _
              _ = I.m := Fintype.card_fin _
          refine ⟨(I.groupSize l : ℚ) / 1, by push_cast; simp [BlockInstance.mult],
            signedRatio_fits_of_frac Nat.one_pos ((hgs.trans (by omega)).trans hm_le)
              Nat.one_le_two_pow⟩
      · exact h_h
      · exact h_al
      · exact h_tau
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact h_R
      · exact h_rho
      · exact h_om
  -- Part 2: `sWords.Bounded wd vs`
  have hBnd : sWords.Bounded wd vs := by
    have hwd_le_vs : wd ≤ vs := by unfold vs vScales; omega
    have hdim_le : ∀ x, x ≤ Rpub → x ≤ 2 ^ wd := fun x hx =>
      (hx.trans hR_le_B).trans (hwd_pos _ (by omega))
    have h10_wd : 2 ^ (10 * w.ell + 10) ≤ 2 ^ wd := hwd_pos _ (by omega)
    have h60_wd : 2 ^ (60 * w.ell + 60) ≤ 2 ^ wd := hwd_pos _ (by omega)
    have hPA_wd : priceAllowance (scheduleAt d τ) C_price c.phase c.left ≤ 2 ^ wd := by
      refine hprice_allow.trans (hwd_pos _ ?_)
      have h32 : 32 * w.ell + 21 ≤ 500 * (j + 1) * (w.ell + 1) + 500 := by
        have := Nat.mul_le_mul_right (w.ell + 1) (show 32 ≤ 500 * (j + 1) by omega)
        omega
      have hlin : 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) + 32 * w.ell + 21 ≤
          10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
            500 * (j + 1) * (w.ell + 1) + 500 := by omega
      exact hlin.trans hBase_le_wd
    have hcuts_entry_le : ∀ a ∈ cutsW.1 ++ cutsW.2, a ≤ 2 ^ wd := by
      intro a ha
      have htot : cutOverlap (Rpub : ℝ) * (I.n + I.m) ≤ 2 ^ wd := by
        have hov : cutOverlap (Rpub : ℝ) ≤ 2 ^ (j * w.ell) := by
          have h1 : (cutOverlap (Rpub : ℝ) : ℝ) ≤ dyadicScale (Rpub : ℝ) ^ j :=
            cutOverlap_pow (by exact_mod_cast hR2) a_hier
          have h2 : dyadicScale (Rpub : ℝ) ^ j = ((2 ^ (j * w.ell) : ℕ) : ℝ) := by
            unfold dyadicScale; rw [← hw.ell_eq, ← pow_mul, mul_comm w.ell]; push_cast; rfl
          rw [h2] at h1; exact_mod_cast h1
        have hnm : I.n + I.m ≤ 2 ^ w.ell :=
          (show I.n + I.m ≤ Rpub by change _ + ci.net.m ≤ Rpub; omega).trans hR_le_B
        calc cutOverlap (Rpub : ℝ) * (I.n + I.m) ≤ 2 ^ (j * w.ell) * 2 ^ w.ell :=
              Nat.mul_le_mul hov hnm
          _ = 2 ^ ((j + 1) * w.ell) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ wd := hwd_pos _ (by
              have h1 : (j + 1) * w.ell ≤ 500 * (j + 1) * (w.ell + 1) := by
                calc (j + 1) * w.ell = 1 * (j + 1) * w.ell := by ring
                  _ ≤ 500 * (j + 1) * (w.ell + 1) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_succ _)
              exact (by omega : (j + 1) * w.ell ≤ 10000000 * (A_setup + 100) * (j + 1) * (w.ell + 1) +
                500 * (j + 1) * (w.ell + 1) + 500).trans hBase_le_wd)
      rcases List.mem_append.mp ha with h1 | h2
      · -- Segment end ≤ total flat length ≤ cutOverlap * (I.n + I.m)
        have hmono : ∀ l : List (List ℕ), ∀ x ∈ (Segments.encode l).1, x ≤ (Segments.encode l).2.length := by
          intro l x hx
          have hl_eq : (Segments.encode l).2.length = (l.map List.length).sum := by
            simp [Segments.encode, List.length_flatten]
          rw [hl_eq]
          have hends : ∀ (b : ℕ) (ls : List (List ℕ)), ∀ y ∈ Segments.endsFrom b ls,
              y ≤ b + (ls.map List.length).sum := by
            intro b ls
            induction ls generalizing b with
            | nil => simp [Segments.endsFrom]
            | cons r rs ih =>
              intro y hy
              simp only [Segments.endsFrom, List.mem_cons] at hy
              simp only [List.map_cons, List.sum_cons]
              rcases hy with rfl | hy
              · omega
              · have := ih (b + r.length) y hy; omega
          have := hends 0 l x hx
          omega
        exact (hmono _ a h1).trans (hcuts_vol.2.trans htot)
      · unfold cutsW Impl.Hierarchy.DriverWords.familyWords Segments.encode at h2
        simp only [List.mem_flatten, List.mem_ofFn] at h2
        obtain ⟨_, ⟨k, rfl⟩, hy⟩ := h2
        rw [List.mem_map] at hy
        obtain ⟨u, _, rfl⟩ := hy
        exact (u.isLt.le.trans (show I.n + I.m ≤ Rpub by change _ + ci.net.m ≤ Rpub; omega)).trans
          (hR_le_B.trans (hwd_pos _ (by omega)))
    refine ⟨?_, ?_⟩
    · -- `sWords.dataNats`
      intro a ha
      change a ∈
        ([sWords.static.1.1, sWords.static.1.2.1, sWords.static.1.2.2.1, sWords.static.1.2.2.2] : List ℕ) ++
        sWords.static.2.1.flatMap (fun e => [e.1, e.2.1, e.2.2]) ++
        sWords.static.2.2.1 ++ sWords.static.2.2.2.1.1 ++ sWords.static.2.2.2.1.2 ++
        [sWords.static.2.2.2.2.1] ++
        sWords.static.2.2.2.2.2.1.flatMap (fun p => [p.1, p.2]) ++
        sWords.static.2.2.2.2.2.2.1.flatMap (fun p => [p.1, p.2]) ++
        sWords.static.2.2.2.2.2.2.2.flatMap (fun p => [p.1, p.2]) ++
        [sWords.point.1] ++ sWords.point.2.1.1 ++ sWords.point.2.1.2.1 ++ sWords.point.2.1.2.2 ++
        sWords.point.2.2.1.flatMap (fun p => [p.1, p.2]) ++
        sWords.point.2.2.2.1.flatMap (fun p => [p.1, p.2]) ++
        sWords.point.2.2.2.2.flatMap (fun p => [p.1, p.2]) ++
        [sWords.stage.1.1, sWords.stage.1.2] ++
        sWords.stage.2.flatMap (fun p => [p.1, p.2]) ++
        sWords.cuts.1 ++ sWords.cuts.2 ++ [sWords.n] at ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, sWords, mkSetupWords', Setup.Words.static, Setup.Words.point,
        Setup.Words.stage, Setup.Words.cuts, Setup.Words.n, Setup.Words.scales,
        st, Loop.sourceState, encodeBlockCursor] at ha
      have hdims := hcfg.static_dims
      have hst_n : cfg.setupStatic.1.1 = I.n := congrArg Prod.fst hdims
      have hst_m : cfg.setupStatic.1.2.1 = I.m := congrArg (fun z => z.2.1) hdims
      have hst_J : cfg.setupStatic.1.2.2.1 = I.J := congrArg (fun z => z.2.2.1) hdims
      have hst_K : cfg.setupStatic.1.2.2.2 = I.K := congrArg (fun z => z.2.2.2) hdims
      rcases ha with ((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · -- dims
        rcases h with rfl | rfl | rfl | rfl
        · rw [hst_n]; exact hdim_le _ (by omega)
        · rw [hst_m]; exact hdim_le _ (by change ci.net.m ≤ Rpub; omega)
        · rw [hst_J]; exact hdim_le _ (by change I.J ≤ Rpub; omega)
        · rw [hst_K]; exact hdim_le _ (by change ci.K ≤ Rpub; omega)
      · -- ends
        obtain ⟨e, he, hae⟩ := h
        rw [hcfg.static_ends, List.mem_ofFn] at he
        obtain ⟨idx, rfl⟩ := he
        rcases hae with rfl | rfl | rfl
        · exact hdim_le _ ((I.G.tail idx).isLt.le.trans (by omega))
        · exact hdim_le _ ((I.G.head idx).isLt.le.trans (by omega))
        · exact hdim_le _ ((I.group idx).isLt.le.trans (by change I.J ≤ Rpub; omega))
      · -- blocks
        rw [hcfg.static_blocks, List.mem_ofFn] at h
        obtain ⟨idx, rfl⟩ := h
        exact hdim_le _ ((I.block idx).isLt.le.trans (by change ci.K ≤ Rpub; omega))
      · -- inc row ends (D81d `static_inc_ends_le`)
        have h1 := hcfg.static_inc_ends_le a h
        have h2 : 2 * I.m ≤ 2 ^ (w.ell + 1) := by
          have hmR : I.m ≤ 2 ^ w.ell := (show ci.net.m ≤ Rpub by omega).trans hR_le_B
          rw [pow_succ]; omega
        exact (h1.trans h2).trans (hwd_pos _ (by omega))
      · -- inc flat entries (D81d `static_inc_flat_lt`)
        exact hdim_le _ ((hcfg.static_inc_flat_lt a h).le.trans (by change ci.net.m ≤ Rpub; omega))
      · -- static denom
        subst h; exact hcfg.static_denom_le.trans h10_wd
      · -- static coeff parts
        obtain ⟨p, hp, hap⟩ := h
        have hc := hcfg.static_coeff_le p hp
        rcases hap with rfl | rfl
        · exact hc.1.trans h10_wd
        · exact hc.2.trans h10_wd
      · -- static demand parts
        obtain ⟨p, hp, hap⟩ := h
        have hc := hcfg.static_demand_le p hp
        rcases hap with rfl | rfl
        · exact hc.1.trans h10_wd
        · exact hc.2.trans h10_wd
      · -- static cap parts
        obtain ⟨p, hp, hap⟩ := h
        have hc := hcfg.static_cap_le p hp
        rcases hap with rfl | rfl
        · exact hc.1.trans h10_wd
        · exact hc.2.trans h10_wd
      · -- point grid S
        subst h; exact hS_le.trans (hwd_pos _ (by omega))
      · -- flow numerators
        rw [List.mem_map] at h
        obtain ⟨idx, hidx, rfl⟩ := h
        rw [List.mem_range, hst_m] at hidx
        have hread : Coordinates.read (StageWords.encodePoint q).1 idx =
            q.primalNum (.inl ⟨idx, hidx⟩) := by
          have hlt : idx < I.m + (I.m + I.J) := by omega
          change (List.ofFn (primalRead q))[idx]?.getD 0 = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨idx, hlt⟩ : Fin (I.m + (I.m + I.J))) =
              Fin.castAdd (I.m + I.J) ⟨idx, hidx⟩ := Fin.ext rfl
          rw [hfin, primalRead, Fin.addCases_left]; rfl
        rw [hread]
        exact (hprimal_le _).trans (hwd_pos _ (by omega))
      · -- slack numerators
        rw [List.mem_map] at h
        obtain ⟨idx, hidx, rfl⟩ := h
        rw [List.mem_range, hst_m] at hidx
        rw [hst_m]
        have hread : Coordinates.read (StageWords.encodePoint q).1 (I.m + idx) =
            q.primalNum (.inr (.inl ⟨idx, hidx⟩)) := by
          have hlt : I.m + idx < I.m + (I.m + I.J) := by omega
          change (List.ofFn (primalRead q))[I.m + idx]?.getD 0 = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨I.m + idx, hlt⟩ : Fin (I.m + (I.m + I.J))) =
              Fin.natAdd I.m (Fin.castAdd I.J ⟨idx, hidx⟩) := Fin.ext (by simp)
          rw [hfin, primalRead, Fin.addCases_right, Fin.addCases_left]; rfl
        rw [hread]
        exact (hprimal_le _).trans (hwd_pos _ (by omega))
      · -- load numerators
        rw [List.mem_map] at h
        obtain ⟨idx, hidx, rfl⟩ := h
        rw [List.mem_range, hst_J] at hidx
        rw [hst_m]
        have hread : Coordinates.read (StageWords.encodePoint q).1 (2 * I.m + idx) =
            q.primalNum (.inr (.inr ⟨idx, hidx⟩)) := by
          have hlt : 2 * I.m + idx < I.m + (I.m + I.J) := by omega
          change (List.ofFn (primalRead q))[2 * I.m + idx]?.getD 0 = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨2 * I.m + idx, hlt⟩ : Fin (I.m + (I.m + I.J))) =
              Fin.natAdd I.m (Fin.natAdd I.m ⟨idx, hidx⟩) := Fin.ext (by simp; omega)
          rw [hfin, primalRead, Fin.addCases_right, Fin.addCases_right]; rfl
        rw [hread]
        exact (hprimal_le _).trans (hwd_pos _ (by omega))
      · -- yBal parts
        obtain ⟨p, hp, hap⟩ := h
        rw [List.mem_map] at hp
        obtain ⟨idx, hidx, rfl⟩ := hp
        rw [List.mem_range, hst_n] at hidx
        have hread : Coordinates.read (StageWords.encodePoint q).2 idx = q.yBal[idx] := by
          have hlt : idx < I.n + (I.m + I.J) := by omega
          change (List.ofFn (priceRead q))[idx]?.getD (0, 0) = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨idx, hlt⟩ : Fin (I.n + (I.m + I.J))) =
              Fin.castAdd (I.m + I.J) ⟨idx, hidx⟩ := Fin.ext rfl
          rw [hfin, priceRead, Fin.addCases_left]
        have hmag : magnitude (Coordinates.read (StageWords.encodePoint q).2 idx) ≤ 2 ^ wd := by
          rw [hread]; exact (hPbound (.inl ⟨idx, hidx⟩)).trans hPA_wd
        unfold magnitude at hmag
        rcases hap with rfl | rfl <;> omega
      · -- yCap parts
        obtain ⟨p, hp, hap⟩ := h
        rw [List.mem_map] at hp
        obtain ⟨idx, hidx, rfl⟩ := hp
        rw [List.mem_range, hst_m] at hidx
        rw [hst_n] at hap
        have hread : Coordinates.read (StageWords.encodePoint q).2 (I.n + idx) = q.yCap[idx] := by
          have hlt : I.n + idx < I.n + (I.m + I.J) := by omega
          change (List.ofFn (priceRead q))[I.n + idx]?.getD (0, 0) = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨I.n + idx, hlt⟩ : Fin (I.n + (I.m + I.J))) =
              Fin.natAdd I.n (Fin.castAdd I.J ⟨idx, hidx⟩) := Fin.ext (by simp)
          rw [hfin, priceRead, Fin.addCases_right, Fin.addCases_left]
        have hmag : magnitude (Coordinates.read (StageWords.encodePoint q).2 (I.n + idx)) ≤ 2 ^ wd := by
          rw [hread]; exact (hPbound (.inr (.inl ⟨idx, hidx⟩))).trans hPA_wd
        unfold magnitude at hmag
        rcases hap with rfl | rfl <;> omega
      · -- yLoad parts
        obtain ⟨p, hp, hap⟩ := h
        rw [List.mem_map] at hp
        obtain ⟨idx, hidx, rfl⟩ := hp
        rw [List.mem_range, hst_J] at hidx
        rw [hst_n, hst_m] at hap
        have hread : Coordinates.read (StageWords.encodePoint q).2 (I.n + I.m + idx) = q.yLoad[idx] := by
          have hlt : I.n + I.m + idx < I.n + (I.m + I.J) := by omega
          change (List.ofFn (priceRead q))[I.n + I.m + idx]?.getD (0, 0) = _
          rw [List.getElem?_ofFn, dif_pos hlt, Option.getD_some]
          have hfin : (⟨I.n + I.m + idx, hlt⟩ : Fin (I.n + (I.m + I.J))) =
              Fin.natAdd I.n (Fin.natAdd I.m ⟨idx, hidx⟩) := Fin.ext (by simp; omega)
          rw [hfin, priceRead, Fin.addCases_right, Fin.addCases_right]
        have hmag : magnitude (Coordinates.read (StageWords.encodePoint q).2 (I.n + I.m + idx)) ≤
            2 ^ wd := by
          rw [hread]; exact (hPbound (.inr (.inr ⟨idx, hidx⟩))).trans hPA_wd
        unfold magnitude at hmag
        rcases hap with rfl | rfl <;> omega
      · -- stage tau
        rcases h with rfl | rfl
        · exact hStage.1.trans h60_wd
        · exact hStage.2.1.trans h60_wd
      · -- stage linear fractions
        obtain ⟨p, hp, hap⟩ := h
        simp only [encodeBlockStage, List.mem_ofFn] at hp
        rcases hp with (⟨e, rfl⟩ | ⟨e, rfl⟩) | ⟨l, rfl⟩
        · rcases hap with rfl | rfl
          · exact (hStage.2.2.1 e).1.trans h60_wd
          · exact (hStage.2.2.1 e).2.trans h60_wd
        · rcases hap with rfl | rfl
          · exact (hStage.2.2.2.1 e).1.trans h60_wd
          · exact (hStage.2.2.2.1 e).2.trans h60_wd
        · rcases hap with rfl | rfl
          · exact (hStage.2.2.2.2 l).1.trans h60_wd
          · exact (hStage.2.2.2.2 l).2.trans h60_wd
      · -- cuts ends
        exact hcuts_entry_le a (List.mem_append_left _ h)
      · -- cuts flat
        exact hcuts_entry_le a (List.mem_append_right _ h)
      · -- response grid n
        subst h; exact hpOut_le _ (by simp)
    · -- `sWords.scaleNats`
      intro a ha
      change a ∈
        ([sWords.ctxScalars.1.1, sWords.ctxScalars.1.2.1, sWords.ctxScalars.1.2.2,
          sWords.ctxScalars.2.1.1, sWords.ctxScalars.2.1.2.1, sWords.ctxScalars.2.1.2.2,
          sWords.ctxScalars.2.2.1.1, sWords.ctxScalars.2.2.1.2,
          sWords.gridBase, sWords.muWords.1, sWords.muWords.2,
          sWords.stepWords.1.1, sWords.stepWords.1.2,
          sWords.stepWords.2.1, sWords.stepWords.2.2] : List ℕ) ++
        [sWords.ctxScalars.2.2.2.1.1.1.1, sWords.ctxScalars.2.2.2.1.1.1.2, sWords.ctxScalars.2.2.2.1.1.2] ++
        [sWords.ctxScalars.2.2.2.1.2.1.1.1, sWords.ctxScalars.2.2.2.1.2.1.1.2, sWords.ctxScalars.2.2.2.1.2.1.2] ++
        [sWords.ctxScalars.2.2.2.1.2.2.1.1, sWords.ctxScalars.2.2.2.1.2.2.1.2, sWords.ctxScalars.2.2.2.1.2.2.2] ++
        [sWords.ctxScalars.2.2.2.2.1.1.1, sWords.ctxScalars.2.2.2.2.1.1.2, sWords.ctxScalars.2.2.2.2.1.2] ++
        [sWords.ctxScalars.2.2.2.2.2.1.1.1, sWords.ctxScalars.2.2.2.2.2.1.1.2, sWords.ctxScalars.2.2.2.2.2.1.2] ++
        [sWords.ctxScalars.2.2.2.2.2.2.1.1, sWords.ctxScalars.2.2.2.2.2.2.1.2, sWords.ctxScalars.2.2.2.2.2.2.2] ++
        [sWords.head.1, sWords.head.2.1, sWords.head.2.2.1, sWords.head.2.2.2.1,
         sWords.head.2.2.2.2.1, sWords.head.2.2.2.2.2.1, sWords.head.2.2.2.2.2.2.1,
         sWords.head.2.2.2.2.2.2.2] ++
        [sWords.fine.1.1, sWords.fine.1.2.1, sWords.fine.1.2.2, sWords.fine.2.2] ++
        [sWords.fine.2.1.1.1, sWords.fine.2.1.1.2, sWords.fine.2.1.2] ++
        [sWords.res.1.1, sWords.res.1.2.1, sWords.res.1.2.2,
         sWords.res.2.1.1, sWords.res.2.1.2.1, sWords.res.2.1.2.2,
         sWords.res.2.2.1, sWords.res.2.2.2.1, sWords.res.2.2.2.2] at ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        sWords, mkSetupWords', Setup.Words.ctxScalars, Setup.Words.res, Setup.Words.gridBase,
        Setup.Words.muWords, Setup.Words.stepWords, Setup.Words.head, Setup.Words.fine,
        Setup.Words.scales, st, Loop.sourceState, encodeBlockCursor,
        hcfg.stepScales, hcfg.resScales, hcfg.fineScales,
        mkStepScales, mkResScales, mkFineScales] at ha
      have hwd_vs : 2 ^ wd ≤ 2 ^ vs := hvs_pos _ hwd_le_vs
      have hu_le : w.unit ≤ 2 ^ w.unit := Nat.lt_two_pow_self.le
      have hZ_eq : w.Z = 2 ^ w.unit := hw.Z_eq
      have hZ_pow : ∀ k, k ≤ 400 → w.Z ^ k ≤ 2 ^ vs := fun k hk => by
        rw [hZ_eq, ← pow_mul]
        exact hvs_pos _ (by
          have h1 : w.unit * k ≤ 400 * w.unit := by
            calc w.unit * k ≤ w.unit * 400 := Nat.mul_le_mul_left _ hk
              _ = 400 * w.unit := Nat.mul_comm _ _
          unfold vs vScales; omega)
      have h4u : 4 * w.unit ≤ 2 ^ vs := by
        have h1 : 4 * w.unit ≤ 4 * 2 ^ w.unit := Nat.mul_le_mul_left 4 hu_le
        have h2 : 4 * 2 ^ w.unit = 2 ^ (w.unit + 2) := by rw [pow_add]; ring
        exact (h1.trans_eq h2).trans (hvs_pos _ (by unfold vs vScales; omega))
      have hclog : Nat.clog 2 (w.unit + 1) + 6 ≤ 2 ^ vs := by
        have h1 : Nat.clog 2 (w.unit + 1) ≤ w.unit + 1 :=
          (Nat.clog_mono_right 2 Nat.lt_two_pow_self.le).trans (by rw [Nat.clog_pow _ _ (by norm_num)])
        have h3 : 4 * w.unit + 7 ≤ 2 ^ (w.unit + 4) := by
          have : 2 ^ (w.unit + 4) = 16 * 2 ^ w.unit := by rw [pow_add]; ring
          have hpos : 1 ≤ 2 ^ w.unit := Nat.one_le_two_pow
          omega
        exact (by omega : Nat.clog 2 (w.unit + 1) + 6 ≤ 4 * w.unit + 7).trans
          (h3.trans (hvs_pos _ (by unfold vs vScales; omega)))
      have hclamp : 2 ^ 52 * w.Z ^ 388 ≤ 2 ^ vs := by
        rw [hZ_eq, ← pow_mul, ← pow_add]
        exact hvs_pos _ (by unfold vs vScales; omega)
      have hgridB : 64 * w.Z ^ 2 ≤ 2 ^ vs := by
        rw [gridBase_eq_mkStep w.unit w.Z hZ_eq]
        exact hvs_pos _ (by unfold vs vScales; omega)
      have h4n : 4 * pOut.n ≤ 2 ^ vs := by
        have hn := hpOut_le pOut.n (by simp)
        calc 4 * pOut.n ≤ 4 * 2 ^ wd := Nat.mul_le_mul_left 4 hn
          _ = 2 ^ (wd + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ vs := hvs_pos _ (by unfold vs vScales; omega)
      have hnZ : pOut.n * w.Z ≤ 2 ^ vs := by
        have hn := hpOut_le pOut.n (by simp)
        rw [hZ_eq]
        calc pOut.n * 2 ^ w.unit ≤ 2 ^ wd * 2 ^ w.unit := Nat.mul_le_mul_right _ hn
          _ = 2 ^ (wd + w.unit) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ vs := hvs_pos _ (by unfold vs vScales; omega)
      have htau1 : c.stage.tau.num ≤ 2 ^ vs := (hStage.1.trans h60_wd).trans hwd_vs
      have htau2 : c.stage.tau.den ≤ 2 ^ vs := (hStage.2.1.trans h60_wd).trans hwd_vs
      -- Helper for every `Params.Output` scalar
      have hpv : ∀ x ∈ [pOut.n, pOut.head.1, pOut.head.2.1, pOut.head.2.2.1, pOut.head.2.2.2.1,
          pOut.head.2.2.2.2.1, pOut.head.2.2.2.2.2.1, pOut.head.2.2.2.2.2.2.1,
          pOut.head.2.2.2.2.2.2.2,
          pOut.h.1.1, pOut.h.2, pOut.alpha.1.1, pOut.alpha.2, pOut.radius.1.1, pOut.radius.2,
          pOut.omega.1.1, pOut.omega.2, pOut.rho.1.1, pOut.rho.2, pOut.mu.1, pOut.mu.2,
          pOut.stepH.1, pOut.stepH.2, pOut.stepAlpha.1, pOut.stepAlpha.2], x ≤ 2 ^ vs :=
        fun x hx => (hpOut_le x hx).trans hwd_vs
      rcases ha with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (by omega : w.unit ≤ 4 * w.unit).trans h4u
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact h4u
        · exact (by omega : w.unit ≤ 4 * w.unit).trans h4u
        · exact hclog
        · exact hclamp
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact hgridB
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact Nat.zero_le _
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact Nat.zero_le _
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl
        · exact htau1
        · exact Nat.zero_le _
        · exact htau2
      · rcases h with rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact Nat.zero_le _
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact Nat.zero_le _
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact Nat.zero_le _
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
        · exact hpv _ (by simp)
      · rcases h with rfl | rfl | rfl | rfl
        · exact (by omega : w.unit ≤ 4 * w.unit).trans h4u
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact h4u
        · exact hZ_pow 2 (by norm_num)
      · rcases h with rfl | rfl | rfl
        · exact Nat.one_le_two_pow
        · exact Nat.zero_le _
        · exact h4n
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpv _ (by simp)
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact hZ_pow 7 (by norm_num)
        · exact (by simpa using hZ_pow 1 (by norm_num))
        · exact hnZ
        · exact h4u
        · exact hZ_pow 4 (by norm_num)
        · exact h4u
  exact ⟨hDW, hW0_le, hBnd⟩

/-! ## 5. `Setup.Fine` and `Residual.Fine` -/

private theorem datum_bounds {a : ℝ} {w : ℕ}
    (h : ∃ q : ℚ, (q : ℝ) = a ∧ SignedRatio.Fits (encode q) w) (ha : 0 < a) :
    a ≤ 2 ^ w ∧ 1 ≤ a * 2 ^ w ∧
      ∃ q : ℚ, (q : ℝ) = a ∧ q.den ≤ 2 ^ w := by
  obtain ⟨q, hq, hf⟩ := h
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := hq ▸ ha
    exact_mod_cast this
  have hnum : q.num.natAbs ≤ 2 ^ w := by
    have := hf.num
    rwa [Engine.RationalWords.encode_magnitude] at this
  have hden : q.den ≤ 2 ^ w := hf.den
  have hn1 : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq0).ne'
  have heq : q * q.den = (q.num.natAbs : ℚ) := by
    rw [Rat.mul_den_eq_num, Nat.cast_natAbs, abs_of_pos (Rat.num_pos.mpr hq0)]
  have hd1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h1 : q ≤ 2 ^ w := by
    refine le_trans (le_mul_of_one_le_right hq0.le hd1) ?_
    rw [heq]; exact_mod_cast hnum
  have h2 : 1 ≤ q * 2 ^ w := by
    have h3 : (1 : ℚ) ≤ q * q.den := by rw [heq]; exact_mod_cast hn1
    exact h3.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hden) hq0.le)
  refine ⟨?_, ?_, q, hq, hden⟩
  · rw [← hq]; exact_mod_cast h1
  · rw [← hq]; exact_mod_cast h2

set_option maxHeartbeats 600000 in
/-- `Setup.Fine` on `mkSetupWords'` under `SeedsValid` (`cwMin ≤ C_w`) and `CfgValid`. -/
theorem setup_fine {Store : Type}
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup A_p C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (hCw : cwMin A_setup A_p ≤ C_w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {static : Exit.Static} {params : Exit.Params}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ}
    {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      (Tape.Installed.familyCuts (some f)) (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
    (xs : List ℕ) (i : ℕ)
    (hDW : BlockStep.DataWidths
      (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood)
      ci.arity
      (Setup.ascSize (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
      (Setup.ascOrder (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
      (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀))
    (hBnd : (mkSetupWords'
      (Loop.sourceState base static params w.ell (pointGrid (ci.toParsed Rpub) w)
        cfg ci.store { c with point := q } xs i)
      (Impl.Hierarchy.DriverWords.familyWords f)
      (Params.params (mkParamsInput' cfg (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left))).Bounded
      (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀)
      (vScales A_setup A_p (cutDegree a_hier) w.ell ci.W₀ w.unit)) :
    let I := ci.inst.joinWith ci.net.startFlow num
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let τ := certTau d.L ci.net.U
    let S := pointGrid (ci.toParsed Rpub) w
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price S hLive hTrim (Tape.Installed.familyCuts (some f)) hgood
    let st := Loop.sourceState base static params w.ell S cfg ci.store { c with point := q } xs i
    let cutsW := Impl.Hierarchy.DriverWords.familyWords f
    let pOut := Params.params (mkParamsInput' cfg cutsW.1.length c.left)
    let sWords := mkSetupWords' st cutsW pOut
    Setup.Fine call (ci_blockWidth ci num) ci.κ ci.W₀ A_setup (cutDegree a_hier) w.kappaBits
      (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀) sWords := by
  intro I d τ S call st cutsW pOut sWords
  set j := cutDegree a_hier
  set wd := wData A_setup A_p j w.ell ci.W₀
  set U := BlockStep.sizeUnit (Rpub : ℝ) j wd w.kappaBits
  have hU_le : 10000 * U ≤ w.unit := unit_ge_sizeUnit hw hCw
  have hU_pos : 1 ≤ U := by
    unfold U BlockStep.sizeUnit
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hell : scaleBits d.R = w.ell := hw.ell_eq.symm
  have hcutsLen : cutsW.1.length = (Tape.Installed.familyCuts (some f)).length := by
    simp [cutsW, Impl.Hierarchy.DriverWords.familyWords, Segments.encode, Tape.Installed.familyCuts]
  have hReads := params_reads_of_cfg ci hm Rpub hR2 hRdims hRcurv a_hier A_setup C_w w hw num
    hcfg hLive hTrim (Tape.Installed.familyCuts (some f)) hgood
  have hReads' : Params.Reads call ci.arity (mkParamsInput' cfg cutsW.1.length c.left) := by
    rw [hcutsLen]; exact hReads
  have hPCorr := Params.params_correct call (ci_blockWidth ci num) _ hReads'
  have hFloor_eq : (mkParamsInput' cfg cutsW.1.length c.left).floorScale = w.floorScale := by
    simp [mkParamsInput', Params.Input.floorScale, hcfg.paramsStatic]
  have hn_eq : pOut.n = 2 * max w.floorScale (CallSetup.denominator call (ci_blockWidth ci num)) := by
    rw [← hFloor_eq]; exact hPCorr.1
  have hgrid : 2 * CallSetup.denominator call (ci_blockWidth ci num) ≤ pOut.n := by
    rw [hn_eq]; exact Nat.mul_le_mul_left 2 (le_max_right _ _)
  have hgrid_fine : 2 * 2 ^ (A_setup * (j + 1) * scaleBits d.R) ≤ pOut.n := by
    rw [hn_eq, hell, ← hw.floorScale_eq]
    have h1 : w.floorScale ≤ max w.floorScale (CallSetup.denominator call (ci_blockWidth ci num)) :=
      le_max_left _ _
    omega
  have hn_pos : 0 < pOut.n := lt_of_lt_of_le (Nat.mul_pos two_pos (Nat.two_pow_pos _)) hgrid_fine
  have hZ_eq : w.Z = 2 ^ w.unit := hw.Z_eq
  have htau_dec : (decode ((c.stage.tau.num, 0), c.stage.tau.den) : ℝ) = call.s.st.tau := by
    have h1 : c.stage.tau.model = call.s.st.tau := hLive.stage.1
    rw [← h1]
    unfold Engine.RationalWords.decode Fraction.model
    rw [Rat.mkRat_eq_div]
    simp [MachineKit.Signed.domain]
  have hW0_u : ci.W₀ ≤ w.unit := by
    have h1 := hw.unit_ge
    have h2 : ci.W₀ ≤ (j + 1) * (C_w * (j + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
        w.ell + w.kappaBits + ci.W₀ + 1) := by
      have ha : ci.W₀ ≤ C_w * (j + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
          w.ell + w.kappaBits + ci.W₀ + 1 := by omega
      exact ha.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact h2.trans h1
  have hbits_cond : w.kappaBits + (166 * j + 4669) * scaleBits d.R ≤ w.unit := by
    rw [hell]
    have h1 : w.kappaBits ≤ U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
      exact (by omega : w.kappaBits ≤ wd + w.ell + w.kappaBits + 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h2 : (166 * j + 4669) * w.ell ≤ 5000 * U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
      have ha : 166 * j + 4669 ≤ 5000 * (j + 1) := by omega
      have hb : w.ell ≤ wd + w.ell + w.kappaBits + 1 := by omega
      calc (166 * j + 4669) * w.ell ≤ 5000 * (j + 1) * (wd + w.ell + w.kappaBits + 1) :=
            Nat.mul_le_mul ha hb
        _ = 5000 * ((j + 1) * (wd + w.ell + w.kappaBits + 1)) := by ring
    omega
  have hfuel : 40 * U ≤ 2 ^ (Nat.clog 2 (w.unit + 1) + 6) := by
    have hc : w.unit + 1 ≤ 2 ^ Nat.clog 2 (w.unit + 1) := Nat.le_pow_clog (by norm_num) _
    rw [pow_add, show 2 ^ 6 = 64 by norm_num]
    omega
  -- `fineCost`: `cbar := baseCost call / call.s.st.tau`
  have hfineCost : ∃ cbar : ℝ, (∀ B, I.cost B (I.loadOf call.t.X) ≤ cbar) ∧
      ci.κ * max 1 (call.s.st.tau * cbar /
          (call.params.alpha * call.params.h * decode ((1, 0), 4 * pOut.n))) ≤
        2 ^ w.unit ∧
      ∀ idx : Fin I.J, (|costGrad I.totalCost (I.loadOf call.t.X) idx| +
        cbar / call.t.X (.inr (.inr idx))) * w.Z ≤ w.Z ^ 2 := by
    have hτ0 : 0 < call.s.st.tau := call.active.ipm.1.tau_pos
    have hα0 : 0 < call.params.alpha := by
      have hL := d.curvature.1
      have hε := d.eps_pos
      have hq : (0 : ℝ) ≤ cutQuality d.R a_hier := by
        change (0 : ℝ) ≤ cutQuality (Rpub : ℝ) a_hier
        rw [← hw.quality_eq]; exact Nat.cast_nonneg _
      exact lt_of_lt_of_le (by positivity) call.valid.alpha_lo
    have hh0 : 0 < call.params.h := call.hyp.h_pos
    have hG0 : 0 ≤ baseCost call := by unfold baseCost; have := d.eps_pos; positivity
    -- Pick a canonical coordinate to extract `h`, `alpha`, `tau` from `DataWidths`
    have hm_pos : 0 < I.m := hm
    let e0 : Fin I.m := ⟨0, hm_pos⟩
    let c0 : Fin call.saddle.N := Setup.coordIx call (.inl e0)
    let blk0 : Fin call.saddle.q := call.saddle.blk c0
    let idx0 : Fin (Setup.ascSize call blk0) := Setup.ascOrder call blk0 ⟨c0, rfl⟩
    have hτ_b := datum_bounds (hDW.1 blk0 idx0 call.s.st.tau (by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hτ0
    have hh_b := datum_bounds (hDW.1 blk0 idx0 call.params.h (by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hh0
    have hα_b := datum_bounds (hDW.1 blk0 idx0 call.params.alpha (by
      simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hα0
    set Zu : ℝ := (2 : ℝ) ^ U
    have hZu1 : 1 ≤ Zu := one_le_pow₀ one_le_two
    have hZu2 : 2 ≤ Zu := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ U := pow_le_pow_right₀ one_le_two hU_pos
      simpa using this
    have hwd_U : wd ≤ U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
      exact (by omega : wd ≤ wd + w.ell + w.kappaBits + 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hwd_Zu : (2 : ℝ) ^ wd ≤ Zu := pow_le_pow_right₀ one_le_two hwd_U
    have hell_U : w.ell ≤ U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
      exact (by omega : w.ell ≤ wd + w.ell + w.kappaBits + 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hkap_U : w.kappaBits ≤ U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
      exact (by omega : w.kappaBits ≤ wd + w.ell + w.kappaBits + 1).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hB_Zu : dyadicScale d.R ≤ Zu := by
      unfold dyadicScale; rw [hell]; exact pow_le_pow_right₀ one_le_two hell_U
    have hB0 : 0 ≤ dyadicScale d.R := by unfold dyadicScale; positivity
    have hG_Zu : baseCost call ≤ Zu ^ 10 :=
      (BlockFlow.Ipm.Nonlinear.Size.baseCost_power call).trans
        (pow_le_pow_left₀ hB0 hB_Zu 10)
    have hL_Zu : d.L ≤ Zu :=
      (BlockFlow.Ipm.Nonlinear.Size.curvature_power (d := d)).trans hB_Zu
    have hκ_Zu : ci.κ ≤ Zu :=
      hw.kappa_le.trans (pow_le_pow_right₀ one_le_two hkap_U)
    have hn_wd : pOut.n ≤ 2 ^ wd := by
      have hmem : pOut.n ∈ sWords.dataNats := by
        unfold Setup.Words.dataNats
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr rfl
      exact hBnd.data pOut.n hmem
    have h4n_Zu : (4 * (pOut.n : ℝ)) ≤ Zu ^ 3 := by
      have h1 : (pOut.n : ℝ) ≤ (2 : ℝ) ^ wd := by exact_mod_cast hn_wd
      have h2 : (4 : ℝ) ≤ Zu ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ Zu ^ 2 := pow_le_pow_left₀ (by norm_num) hZu2 2
      calc (4 * (pOut.n : ℝ)) ≤ Zu ^ 2 * Zu := mul_le_mul h2 (h1.trans hwd_Zu) (by positivity) (by positivity)
        _ = Zu ^ 3 := by ring
    have hZu_pow : ∀ k, k ≤ 10000 → Zu ^ k ≤ (2 : ℝ) ^ w.unit := fun k hk => by
      change ((2 : ℝ) ^ U) ^ k ≤ (2 : ℝ) ^ w.unit
      rw [← pow_mul]
      refine pow_le_pow_right₀ one_le_two ?_
      calc U * k ≤ U * 10000 := Nat.mul_le_mul_left _ hk
        _ = 10000 * U := Nat.mul_comm _ _
        _ ≤ w.unit := hU_le
    have hdec_eq : (decode ((1, 0), 4 * pOut.n) : ℝ) = 1 / (4 * (pOut.n : ℝ)) := by
      unfold Engine.RationalWords.decode
      rw [Rat.mkRat_eq_div]
      simp [MachineKit.Signed.domain]
    refine ⟨baseCost call / call.s.st.tau, ?_, ?_, ?_⟩
    · intro B
      rw [le_div_iff₀ hτ0]
      have htot := BlockFlow.Ipm.Nonlinear.Refine.baseCost_le call
      have hle : I.cost B (I.loadOf call.t.X) ≤ I.totalCost (I.loadOf call.t.X) := by
        unfold BlockInstance.totalCost
        refine Finset.single_le_sum (fun B' _ => I.cost_nonneg B' _ (fun j' => ?_)) (Finset.mem_univ B)
        exact (call.hyp.pos (.inr (.inr j'))).le
      calc I.cost B (I.loadOf call.t.X) * call.s.st.tau
          = call.s.st.tau * I.cost B (I.loadOf call.t.X) := mul_comm _ _
        _ ≤ call.s.st.tau * I.totalCost (I.loadOf call.t.X) :=
            mul_le_mul_of_nonneg_left hle hτ0.le
        _ ≤ baseCost call := htot
    · have hterm : call.s.st.tau * (baseCost call / call.s.st.tau) /
          (call.params.alpha * call.params.h * decode ((1, 0), 4 * pOut.n)) ≤ Zu ^ 15 := by
        rw [mul_div_cancel₀ _ hτ0.ne', hdec_eq]
        have hpos4n : (0 : ℝ) < 4 * pOut.n := by positivity
        have hEq : baseCost call / (call.params.alpha * call.params.h * (1 / (4 * (pOut.n : ℝ)))) =
            baseCost call * (4 * (pOut.n : ℝ)) / (call.params.alpha * call.params.h) := by
          field_simp [hpos4n.ne', hα0.ne', hh0.ne']
        rw [hEq, div_le_iff₀ (mul_pos hα0 hh0)]
        have hαZ : 1 ≤ call.params.alpha * Zu :=
          hα_b.2.1.trans (mul_le_mul_of_nonneg_left hwd_Zu hα0.le)
        have hhZ : 1 ≤ call.params.h * Zu :=
          hh_b.2.1.trans (mul_le_mul_of_nonneg_left hwd_Zu hh0.le)
        have h13 : baseCost call * (4 * (pOut.n : ℝ)) ≤ Zu ^ 13 := by
          calc baseCost call * (4 * (pOut.n : ℝ)) ≤ Zu ^ 10 * Zu ^ 3 :=
                mul_le_mul hG_Zu h4n_Zu (by positivity) (by positivity)
            _ = Zu ^ 13 := by ring
        calc baseCost call * (4 * (pOut.n : ℝ)) ≤ Zu ^ 13 * (1 * 1) := by linarith
          _ ≤ Zu ^ 13 * ((call.params.alpha * Zu) * (call.params.h * Zu)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hαZ hhZ zero_le_one (by positivity)) (by positivity)
          _ = Zu ^ 15 * (call.params.alpha * call.params.h) := by ring
      have hmax : max 1 (call.s.st.tau * (baseCost call / call.s.st.tau) /
          (call.params.alpha * call.params.h * decode ((1, 0), 4 * pOut.n))) ≤ Zu ^ 15 :=
        max_le (one_le_pow₀ hZu1) hterm
      have hmax0 : 0 ≤ max 1 (call.s.st.tau * (baseCost call / call.s.st.tau) /
          (call.params.alpha * call.params.h * decode ((1, 0), 4 * pOut.n))) :=
        le_trans zero_le_one (le_max_left _ _)
      calc ci.κ * max 1 _ ≤ Zu * Zu ^ 15 := by
            have h1 : ci.κ * max 1 _ ≤ Zu * max 1 _ := mul_le_mul_of_nonneg_right hκ_Zu hmax0
            exact h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        _ = Zu ^ 16 := by ring
        _ ≤ 2 ^ w.unit := hZu_pow 16 (by norm_num)
    · intro idx
      have hZpos : (0 : ℝ) < w.Z := by rw [hZ_eq]; positivity
      have hZ_eq_r : (w.Z : ℝ) = (2 : ℝ) ^ w.unit := by rw [hZ_eq]; push_cast; rfl
      suffices h1 : |costGrad I.totalCost (I.loadOf call.t.X) idx| +
          (baseCost call / call.s.st.tau) / call.t.X (.inr (.inr idx)) ≤ (w.Z : ℝ) by
        calc _ ≤ (w.Z : ℝ) * w.Z := mul_le_mul_of_nonneg_right h1 hZpos.le
          _ = (w.Z : ℝ) ^ 2 := by ring
      have hx0 : 0 < call.t.X (.inr (.inr idx)) := call.hyp.pos (.inr (.inr idx))
      have hgrad : |costGrad I.totalCost (I.loadOf call.t.X) idx| ≤
          5 * d.L * (baseCost call / call.s.st.tau) / call.t.X (.inr (.inr idx)) := by
        have hl1 : ∑ j', |I.loadOf call.t.X j' * costGrad I.totalCost (I.loadOf call.t.X) j'| ≤
            5 * d.L * I.totalCost (I.loadOf call.t.X) :=
          l1_grad_bound d.curvature _ (fun j' => call.hyp.pos (.inr (.inr j')))
        have hterm := Finset.single_le_sum
          (fun j' _ => abs_nonneg (I.loadOf call.t.X j' * costGrad I.totalCost (I.loadOf call.t.X) j'))
          (Finset.mem_univ idx)
        have hmul := hterm.trans hl1
        have hload_eq : I.loadOf call.t.X idx = call.t.X (.inr (.inr idx)) := rfl
        rw [hload_eq, abs_mul, abs_of_pos hx0] at hmul
        have htot : I.totalCost (I.loadOf call.t.X) ≤ baseCost call / call.s.st.tau :=
          (le_div_iff₀ hτ0).mpr (by rw [mul_comm]; exact BlockFlow.Ipm.Nonlinear.Refine.baseCost_le call)
        have hL0 : 0 ≤ d.L := by linarith [d.curvature.1]
        rw [le_div_iff₀ hx0, mul_comm |costGrad _ _ idx|]
        exact hmul.trans (mul_le_mul_of_nonneg_left htot (mul_nonneg (by norm_num) hL0))
      -- Bound `call.t.X (.inr (.inr idx))` from below via `DataWidths`
      let ci_ix : Fin call.saddle.N := Setup.coordIx call (.inr (.inr idx))
      let bi : Fin call.saddle.q := call.saddle.blk ci_ix
      let ji : Fin (Setup.ascSize call bi) := Setup.ascOrder call bi ⟨ci_ix, rfl⟩
      have hbase_eq : (src call bi (Setup.ascOrder call bi)).base ji = call.t.X (.inr (.inr idx)) := by
        unfold src Oracle.sourceData
        dsimp only
        have hji : ((Setup.ascOrder call bi).symm ji).val = ci_ix := by
          simp only [ji, Equiv.symm_apply_apply]
        change call.t.X (Oracle.coordAt (eC := coordNum I) (eP := cutNum I call.cuts.length)
          (eB := blockNum I) call.hyp call.active.ipm.1.tau_pos.le
          ((Setup.ascOrder call bi).symm ji).val) = call.t.X (.inr (.inr idx))
        rw [hji]
        exact congrArg call.t.X (Setup.numbered_coord call call.active.ipm.1.tau_pos.le (.inr (.inr idx)))
      have hx_b := datum_bounds
        (hbase_eq ▸ hDW.1 bi ji ((src call bi (Setup.ascOrder call bi)).base ji)
          (by simp only [List.mem_cons]; exact Or.inl rfl))
        hx0
      have hxZ : 1 ≤ call.t.X (.inr (.inr idx)) * Zu :=
        hx_b.2.1.trans (mul_le_mul_of_nonneg_left hwd_Zu hx0.le)
      have hτZ : 1 ≤ call.s.st.tau * Zu :=
        hτ_b.2.1.trans (mul_le_mul_of_nonneg_left hwd_Zu hτ0.le)
      have h5L1 : 5 * d.L + 1 ≤ Zu ^ 5 := by
        have h5 : (5 : ℝ) ≤ Zu ^ 3 := by
          calc (5 : ℝ) ≤ 2 ^ 3 := by norm_num
            _ ≤ Zu ^ 3 := pow_le_pow_left₀ (by norm_num) hZu2 3
        have h5L : 5 * d.L ≤ Zu ^ 4 := by
          calc 5 * d.L ≤ Zu ^ 3 * Zu := mul_le_mul h5 hL_Zu (by linarith [d.curvature.1]) (by positivity)
            _ = Zu ^ 4 := by ring
        have h1Z : (1 : ℝ) ≤ Zu ^ 4 := one_le_pow₀ hZu1
        have h2Z : Zu ^ 4 * 2 ≤ Zu ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 (by positivity)
        linarith
      have hcomb : |costGrad I.totalCost (I.loadOf call.t.X) idx| +
          (baseCost call / call.s.st.tau) / call.t.X (.inr (.inr idx)) ≤
          (5 * d.L + 1) * baseCost call / (call.s.st.tau * call.t.X (.inr (.inr idx))) := by
        have heq : 5 * d.L * (baseCost call / call.s.st.tau) / call.t.X (.inr (.inr idx)) +
            (baseCost call / call.s.st.tau) / call.t.X (.inr (.inr idx)) =
            (5 * d.L + 1) * baseCost call / (call.s.st.tau * call.t.X (.inr (.inr idx))) := by
          field_simp [hτ0.ne', hx0.ne']
        linarith
      refine hcomb.trans ?_
      rw [hZ_eq_r, div_le_iff₀ (mul_pos hτ0 hx0)]
      have hnum : (5 * d.L + 1) * baseCost call ≤ Zu ^ 15 := by
        calc (5 * d.L + 1) * baseCost call ≤ Zu ^ 5 * Zu ^ 10 :=
              mul_le_mul h5L1 hG_Zu hG0 (by positivity)
          _ = Zu ^ 15 := by ring
      calc (5 * d.L + 1) * baseCost call ≤ Zu ^ 15 * (1 * 1) := by linarith
        _ ≤ Zu ^ 15 * ((call.s.st.tau * Zu) * (call.t.X (.inr (.inr idx)) * Zu)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hτZ hxZ zero_le_one (by positivity)) (by positivity)
        _ = Zu ^ 17 * (call.s.st.tau * call.t.X (.inr (.inr idx))) := by ring
        _ ≤ (2 : ℝ) ^ w.unit * (call.s.st.tau * call.t.X (.inr (.inr idx))) :=
            mul_le_mul_of_nonneg_right (hZu_pow 17 (by norm_num)) (by positivity)
  -- `fineWidth` load fits
  have hload_fits : ∀ idx : Fin I.J,
      SignedRatio.Fits (((sWords.point.2.1.2.2.getD idx.val 0, 0), sWords.point.1) : Ratio) (4 * w.unit) := by
    intro idx
    have hwd_4u : wd ≤ 4 * w.unit := by
      have h1 : wd ≤ U := by
        unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
        exact (by omega : wd ≤ wd + w.ell + w.kappaBits + 1).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      omega
    have hnum_le : sWords.point.2.1.2.2.getD idx.val 0 ≤ 2 ^ wd := by
      have hlen : sWords.point.2.1.2.2.length = I.J := by
        change ((List.range cfg.setupStatic.1.2.2.1).map _).length = I.J
        rw [List.length_map, List.length_range]
        exact congrArg (fun z => z.2.2.1) hcfg.static_dims
      have hmem : sWords.point.2.1.2.2.getD idx.val 0 ∈ sWords.dataNats := by
        have hm1 : sWords.point.2.1.2.2.getD idx.val 0 ∈ sWords.point.2.1.2.2 := by
          have hlt : idx.val < sWords.point.2.1.2.2.length := by rw [hlen]; exact idx.isLt
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt
        unfold Setup.Words.dataNats
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm1))))))))
      exact hBnd.data _ hmem
    have hS_wd : sWords.point.1 ≤ 2 ^ wd := by
      have hmem : sWords.point.1 ∈ sWords.dataNats := by
        unfold Setup.Words.dataNats
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial))))))))))))
      exact hBnd.data _ hmem
    refine ⟨?_, hS_wd.trans (Nat.pow_le_pow_right (by norm_num) hwd_4u)⟩
    change sWords.point.2.1.2.2.getD idx.val 0 + 0 ≤ 2 ^ (4 * w.unit)
    rw [Nat.add_zero]
    exact hnum_le.trans (Nat.pow_le_pow_right (by norm_num) hwd_4u)
  have hfineMargin : 0 < decode ((1, 0), 4 * pOut.n) ∧
      4 * (decode ((1, 0), 4 * pOut.n) : ℝ) ≤ 1 / (pOut.n : ℝ) := by
    have hdec : (decode ((1, 0), 4 * pOut.n) : ℝ) = 1 / (4 * (pOut.n : ℝ)) := by
      unfold Engine.RationalWords.decode; rw [Rat.mkRat_eq_div]; simp [MachineKit.Signed.domain]
    have hq0 : 0 < decode ((1, 0), 4 * pOut.n) := by
      have : (0 : ℝ) < (decode ((1, 0), 4 * pOut.n) : ℝ) := by rw [hdec]; positivity
      exact_mod_cast this
    refine ⟨hq0, ?_⟩
    rw [hdec]
    have hnp : (0 : ℝ) < (pOut.n : ℝ) := by exact_mod_cast hn_pos
    have heq : 4 * (1 / (4 * (pOut.n : ℝ))) = 1 / (pOut.n : ℝ) := by field_simp [hnp.ne']
    linarith
  have hctxSc : sWords.ctxScalars.1 = (w.unit, w.Z, 4 * w.unit) ∧
      sWords.ctxScalars.2.1 = (w.unit, Nat.clog 2 (w.unit + 1) + 6, 2 ^ 52 * w.Z ^ 388) ∧
      sWords.ctxScalars.2.2.1 = (w.Z, w.Z) ∧
      sWords.gridBase = 64 * w.Z ^ 2 ∧
      sWords.fine.1 = (w.unit, w.Z, 4 * w.unit) ∧
      sWords.fine.2.2 = w.Z ^ 2 := by
    have hss := hcfg.stepScales
    have hfs := hcfg.fineScales
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change cfg.stepScales.1 = _; rw [hss]; rfl
    · change cfg.stepScales.2.1 = _; rw [hss]; rfl
    · change cfg.stepScales.2.2.1 = _; rw [hss]; rfl
    · change cfg.stepScales.2.2.2 = _; rw [hss]; rfl
    · change cfg.fineScales.1 = _; rw [hfs]; rfl
    · change cfg.fineScales.2 = _; rw [hfs]; rfl
  refine
    { h := hPCorr.2.2.1.2
      alpha := hPCorr.2.2.2.1.2
      tau := htau_dec
      radius := hPCorr.2.2.2.2.1.2
      omega := hPCorr.2.2.2.2.2.1.2
      guard := hPCorr.2.2.2.2.2.2.1.2
      mu := hPCorr.2.2.2.2.2.2.2.1
      stepH := hPCorr.2.2.2.2.2.2.2.2.1
      stepAlpha := hPCorr.2.2.2.2.2.2.2.2.2
      head := hPCorr.2.1
      grid := hgrid
      grid_fine := hgrid_fine
      residualGrid := rfl
      bits_pos := by rw [hctxSc.1]; dsimp only; omega
      bits := by rw [hctxSc.1]; dsimp only; exact hbits_cond
      scale := by rw [hctxSc.1]; dsimp only; exact hZ_eq
      widthBase := by rw [hctxSc.1]; dsimp only; omega
      width := by
        rw [hctxSc.1, hctxSc.2.1]; dsimp only
        change 2 * w.unit + 120 * U ≤ 4 * w.unit; omega
      radiusBits := by
        rw [hctxSc.2.1, hell]; dsimp only
        have h1 : (166 * j + 4669) * w.ell ≤ 5000 * U := by
          unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
          have ha : 166 * j + 4669 ≤ 5000 * (j + 1) := by omega
          have hb : w.ell ≤ wd + w.ell + w.kappaBits + 1 := by omega
          calc (166 * j + 4669) * w.ell ≤ 5000 * (j + 1) * (wd + w.ell + w.kappaBits + 1) :=
                Nat.mul_le_mul ha hb
            _ = 5000 * ((j + 1) * (wd + w.ell + w.kappaBits + 1)) := by ring
        omega
      fuel := by
        rw [hctxSc.2.1]; dsimp only
        change 40 * U ≤ 2 ^ (Nat.clog 2 (w.unit + 1) + 6)
        exact hfuel
      clamp := by
        rw [hctxSc.2.1]; dsimp only
        change BlockStep.frameBound w.unit ≤ 2 ^ 52 * w.Z ^ 388
        rw [frameBound_eq_mkStep w.unit w.Z hZ_eq]
      reply := by
        rw [hctxSc.2.2.1]; dsimp only
        change 2 ^ (5000 * U) ≤ w.Z
        rw [hZ_eq]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      cap := by
        rw [hctxSc.2.2.1]; dsimp only
        change 2 ^ (5000 * U) ≤ w.Z
        rw [hZ_eq]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      gridBase := by
        rw [hctxSc.2.2.2.1, hctxSc.2.1]; dsimp only
        exact gridBase_eq_mkStep w.unit w.Z hZ_eq
      fineBits := by rw [hctxSc.2.2.2.2.1]; dsimp only; exact ⟨by omega, hZ_eq⟩
      fineWidth := by rw [hctxSc.2.2.2.2.1]; dsimp only; exact ⟨by omega, hload_fits⟩
      fineMargin := hfineMargin
      fineCost := by
        rw [hctxSc.2.2.2.2.1, hctxSc.2.2.2.2.2]; dsimp only
        have hfine21 : sWords.fine.2.1 = ((1, 0), 4 * pOut.n) := rfl
        rw [hfine21]
        simpa only [Nat.cast_pow] using hfineCost }

set_option maxHeartbeats 600000 in
/-- `Residual.Fine` on any `ResCtx Store` whose `.2` equals `sWords.res` (`mkResScales w`). -/
theorem residual_fine {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (a_hier A_setup A_p C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (hCw : cwMin A_setup A_p ≤ C_w)
    (num : ci.inst.G.Hub ≃ Fin (collapseGraph
      (ci.net.n, ci.net.m, List.ofFn fun e => ((ci.net.tail e).val, (ci.net.head e).val))).1)
    {base : IpmIn ℕ (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J 0
      (ci.inst.joinWith ci.net.startFlow num).K}
    {static : Exit.Static} {params : Exit.Params}
    {cfg : SolverCfg}
    (hcfg : CfgValid ci num hm Rpub hR2 hRdims hRcurv a_hier w base cfg)
    {C_price : ℕ}
    {c : BlockCursor (ci.inst.joinWith ci.net.startFlow num)}
    {q : PointData (ci.inst.joinWith ci.net.startFlow num).n
      (ci.inst.joinWith ci.net.startFlow num).m
      (ci.inst.joinWith ci.net.startFlow num).J}
    (hLive : BlockFlow.Word.Live (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c)
    (hTrim : BlockFlow.Word.TrimReady (joinedProblem ci num hm Rpub hR2 hRdims hRcurv)
      (certTau (joinedProblem ci num hm Rpub hR2 hRdims hRcurv).L ci.net.U)
      C_price (pointGrid (ci.toParsed Rpub) w) c q)
    (f : Impl.Sampling.Family ((ci.inst.joinWith ci.net.startFlow num).n +
      (ci.inst.joinWith ci.net.startFlow num).m))
    (hgood : CutCoords.SparseGuarantee
      (splitGraph (ci.inst.joinWith ci.net.startFlow num).G)
      (splitWeights (ci.inst.joinWith ci.net.startFlow num)
        (q.primal (pointGrid (ci.toParsed Rpub) w)))
      (Tape.Installed.familyCuts (some f)) (cutQuality (Rpub : ℝ) a_hier) (cutOverlap (Rpub : ℝ)))
    (xs : List ℕ) (i : ℕ)
    (hDW : BlockStep.DataWidths
      (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood)
      ci.arity
      (Setup.ascSize (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
      (Setup.ascOrder (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
      (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀))
    (hBnd : (mkSetupWords'
      (Loop.sourceState base static params w.ell (pointGrid (ci.toParsed Rpub) w)
        cfg ci.store { c with point := q } xs i)
      (Impl.Hierarchy.DriverWords.familyWords f)
      (Params.params (mkParamsInput' cfg (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left))).Bounded
      (wData A_setup A_p (cutDegree a_hier) w.ell ci.W₀)
      (vScales A_setup A_p (cutDegree a_hier) w.ell ci.W₀ w.unit))
    {D K : ℕ}
    (t : BlockFlow.Ipm.Nonlinear.Cap.Stored.Trial
      (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood).saddle D K)
    (htU : t.U = initialBound (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
    (htη : t.η = (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood).params.eta)
    (htLF : t.LF = callLip (liveCall (joinedProblem ci num hm Rpub hR2 hRdims hRcurv) a_hier
        (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
        C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
        (Tape.Installed.familyCuts (some f)) hgood))
    (hts : t.s = 2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1)
    (ctx : Residual.ResCtx Store)
    (hctx : ctx.2 = (mkSetupWords'
      (Loop.sourceState base static params w.ell (pointGrid (ci.toParsed Rpub) w)
        cfg ci.store { c with point := q } xs i)
      (Impl.Hierarchy.DriverWords.familyWords f)
      (Params.params (mkParamsInput' cfg (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left))).res)
    (hres : 2 ^ t.primalResidualBits ≤
      (Params.params (mkParamsInput' cfg (Impl.Hierarchy.DriverWords.familyWords f).1.length c.left)).n) :
    let d := joinedProblem ci num hm Rpub hR2 hRdims hRcurv
    let call := liveCall d a_hier (startTau_of_core ci num hm Rpub hR2 hRdims hRcurv)
      C_price (pointGrid (ci.toParsed Rpub) w) hLive hTrim
      (Tape.Installed.familyCuts (some f)) hgood
    let cutsW := Impl.Hierarchy.DriverWords.familyWords f
    let pOut := Params.params (mkParamsInput' cfg cutsW.1.length c.left)
    Residual.Fine call t ci.κ ci.W₀ (Setup.ascSize call) (Setup.ascOrder call) pOut.n ctx := by
  intro d call cutsW pOut
  set j := cutDegree a_hier
  set wd := wData A_setup A_p j w.ell ci.W₀
  set U := BlockStep.sizeUnit (Rpub : ℝ) j wd w.kappaBits
  set Zu : ℝ := (2 : ℝ) ^ U
  set x : ℝ := dyadicScale d.R
  have hU_le : 10000 * U ≤ w.unit := unit_ge_sizeUnit hw hCw
  have hU_pos : 1 ≤ U := by
    unfold U BlockStep.sizeUnit; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hell : scaleBits d.R = w.ell := hw.ell_eq.symm
  have hZ_eq : w.Z = 2 ^ w.unit := hw.Z_eq
  have hZ_r : (w.Z : ℝ) = (2 : ℝ) ^ w.unit := by rw [hZ_eq]; push_cast; rfl
  have hZu1 : 1 ≤ Zu := one_le_pow₀ one_le_two
  have hZu2 : 2 ≤ Zu := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ U := pow_le_pow_right₀ one_le_two hU_pos
    simpa using this
  have hZu_pos : 0 < Zu := by positivity
  have hx2 : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hwd_U : wd ≤ U := by
    unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
    exact (by omega : wd ≤ wd + w.ell + w.kappaBits + 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hell_U : w.ell ≤ U := by
    unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
    exact (by omega : w.ell ≤ wd + w.ell + w.kappaBits + 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hkap_U : w.kappaBits ≤ U := by
    unfold U BlockStep.sizeUnit; rw [← hw.ell_eq]
    exact (by omega : w.kappaBits ≤ wd + w.ell + w.kappaBits + 1).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hwd_Zu : (2 : ℝ) ^ wd ≤ Zu := pow_le_pow_right₀ one_le_two hwd_U
  have hxZ : ∀ m l : ℕ, m ≤ l * (j + 1) → x ^ m ≤ Zu ^ l := fun m l hml => by
    change ((2 : ℝ) ^ scaleBits d.R) ^ m ≤ ((2 : ℝ) ^ U) ^ l
    rw [← pow_mul, ← pow_mul, hell]
    refine pow_le_pow_right₀ one_le_two ?_
    have h1 : w.ell * m ≤ w.ell * (l * (j + 1)) := Nat.mul_le_mul_left _ hml
    have h2 : w.ell * (j + 1) ≤ U := by
      unfold U BlockStep.sizeUnit; rw [← hw.ell_eq, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc w.ell * m ≤ l * (w.ell * (j + 1)) := by linarith
      _ ≤ l * U := Nat.mul_le_mul_left _ h2
      _ = U * l := Nat.mul_comm _ _
  have hZu_Z : ∀ k, k ≤ 10000 → Zu ^ k ≤ (w.Z : ℝ) := fun k hk => by
    rw [hZ_r]; change ((2 : ℝ) ^ U) ^ k ≤ (2 : ℝ) ^ w.unit; rw [← pow_mul]
    refine pow_le_pow_right₀ one_le_two ?_
    calc U * k ≤ U * 10000 := Nat.mul_le_mul_left _ hk
      _ = 10000 * U := Nat.mul_comm _ _
      _ ≤ w.unit := hU_le
  have hEnv := BlockFlow.Ipm.Nonlinear.Size.hierarchy_envelope a_hier call
  have hτ0 : 0 < call.s.st.tau := call.active.ipm.1.tau_pos
  have hα0 : 0 < call.params.alpha := by
    have hL := d.curvature.1
    have hε := d.eps_pos
    have hq : (0 : ℝ) ≤ cutQuality d.R a_hier := by
      change (0 : ℝ) ≤ cutQuality (Rpub : ℝ) a_hier
      rw [← hw.quality_eq]; exact Nat.cast_nonneg _
    exact lt_of_lt_of_le (by positivity) call.valid.alpha_lo
  have hh0 : 0 < call.params.h := call.hyp.h_pos
  -- Extract bounds on `tau`, `h`, `alpha`, `base` from `DataWidths`
  let e0 : Fin (ci.inst.joinWith ci.net.startFlow num).m := ⟨0, hm⟩
  let c0 : Fin call.saddle.N := Setup.coordIx call (.inl e0)
  let blk0 : Fin call.saddle.q := call.saddle.blk c0
  let idx0 : Fin (Setup.ascSize call blk0) := Setup.ascOrder call blk0 ⟨c0, rfl⟩
  have hτ_b := datum_bounds (hDW.1 blk0 idx0 call.s.st.tau (by
    simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hτ0
  have hh_b := datum_bounds (hDW.1 blk0 idx0 call.params.h (by
    simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hh0
  have hα_b := datum_bounds (hDW.1 blk0 idx0 call.params.alpha (by
    simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hα0
  have hβ0 : ∀ bl (jj : Fin (Setup.ascSize call bl)),
      0 < (src call bl (Setup.ascOrder call bl)).base jj := fun bl jj =>
    Oracle.source_base_pos call.hyp call.active.ipm.1.tau_pos.le bl (Setup.ascOrder call bl) jj
  have hβ := fun bl jj => datum_bounds (hDW.1 bl jj
    ((src call bl (Setup.ascOrder call bl)).base jj) (by
      simp only [List.mem_cons]; exact Or.inl rfl)) (hβ0 bl jj)
  have low : ∀ {y : ℝ}, 0 < y → 1 ≤ y * (2 : ℝ) ^ wd → 1 ≤ y * Zu := fun hy h1 =>
    h1.trans (mul_le_mul_of_nonneg_left hwd_Zu hy.le)
  have hτZ : call.s.st.tau ≤ Zu := hτ_b.1.trans hwd_Zu
  have hhZ : call.params.h ≤ Zu := hh_b.1.trans hwd_Zu
  have hαh : 1 ≤ call.params.alpha * call.params.h * Zu ^ 2 := by
    have := mul_le_mul (low hα0 hα_b.2.1) (low hh0 hh_b.2.1) zero_le_one (by positivity)
    rw [one_mul] at this
    exact this.trans_eq (by ring)
  -- Polynomial bounds in `Zu` (same exponents as `Residual.exists_context`)
  have hP0 : 0 ≤ progressBound call := by
    have := initialBound_one call; unfold progressBound; positivity
  have hP : progressBound call ≤ Zu ^ 56 :=
    (BlockFlow.Ipm.Nonlinear.Size.progress_power call hEnv).trans (hxZ _ _ (by omega))
  have hP2 : progressBound call + 2 ≤ Zu ^ 57 := by
    have h1 : (2 : ℝ) ≤ Zu ^ 56 := hZu2.trans (le_self_pow₀ hZu1 (by norm_num))
    have h2 : Zu ^ 56 * 2 ≤ Zu ^ 57 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 (by positivity)
    linarith
  have hG0 : 0 ≤ baseCost call := by unfold baseCost; have := d.eps_pos; positivity
  have hG : baseCost call ≤ Zu ^ 10 :=
    (BlockFlow.Ipm.Nonlinear.Size.baseCost_power call).trans (hxZ _ _ (by omega))
  have hL1 : 1 ≤ d.L := d.curvature.1
  have hL : d.L ≤ Zu := by
    have h1 : d.L ≤ x ^ 1 := by rw [pow_one]; exact BlockFlow.Ipm.Nonlinear.Size.curvature_power (d := d)
    simpa using h1.trans (hxZ 1 1 (by omega))
  have const : ∀ (v : ℝ) (m : ℕ), v ≤ 2 ^ m → v ≤ Zu ^ m := fun v m hv =>
    const_le_pow hZu2 hv
  have h5L : 5 * d.L ≤ Zu ^ 4 := by
    calc 5 * d.L ≤ Zu ^ 3 * Zu := mul_le_mul (const 5 3 (by norm_num)) hL (by linarith) (by positivity)
      _ = Zu ^ 4 := by ring
  set gr := Local.growth d.L (progressBound call) (baseCost call)
  have hgr0 : 0 ≤ gr := by unfold gr Local.growth; positivity
  have hgrZ : gr ≤ Zu ^ 73 := by
    have h1 : (progressBound call + 2) * (5 * d.L) ≤ Zu ^ 61 := by
      calc _ ≤ Zu ^ 57 * Zu ^ 4 := mul_le_mul hP2 h5L (by positivity) (by positivity)
        _ = Zu ^ 61 := by ring
    have h2 : 1 + (progressBound call + 2) * (5 * d.L) ≤ Zu ^ 62 := by
      have h3 : (1 : ℝ) ≤ Zu ^ 61 := one_le_pow₀ hZu1
      have h4 : Zu ^ 61 * 2 ≤ Zu ^ 62 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 (by positivity)
      linarith
    have h5 : (1 + (progressBound call + 2) * (5 * d.L)) * baseCost call ≤ Zu ^ 72 := by
      calc _ ≤ Zu ^ 62 * Zu ^ 10 := mul_le_mul h2 hG hG0 (by positivity)
        _ = Zu ^ 72 := by ring
    have h6 : Zu ^ 56 ≤ Zu ^ 72 := pow_le_pow_right₀ hZu1 (by norm_num)
    have h7 : Zu ^ 72 * 2 ≤ Zu ^ 73 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 (by positivity)
    unfold gr Local.growth; linarith
  have hη1 : call.params.eta ≤ 1 := by linarith [call.valid.eta_mu, call.hyp.mu_le]
  set th := FinalCheck.toleranceHalf t
  have hth_eq : th = call.params.eta / (2 + callLip call + (2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1)) / 2 := by
    unfold th FinalCheck.toleranceHalf Cap.Stored.slack; rw [htη, htLF, hts]
  have hth0 : 0 < th := by
    rw [hth_eq]
    have hη0 := call.valid.eta_pos
    have hF0 := callLip_nonneg call
    positivity
  have hthZ : 1 ≤ th * Zu ^ 407 := by
    have hreg := (BlockFlow.Ipm.Nonlinear.Size.call_regularity call hEnv).2
    have htwo : (2 : ℝ) ≤ x ^ (9 * j + 203) :=
      hx2.trans (by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 9 * j + 203 by omega))
    have hsm := hEnv.rowMass.trans (pow_le_pow_right₀ hx1 (show j + 2 ≤ 9 * j + 203 by omega))
    have hden : 2 + callLip call + (2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1) ≤ x ^ (9 * j + 205) := by
      calc _ ≤ x ^ (9 * j + 203) * 3 := by
            change callLip call ≤ x ^ (9 * j + 203) at hreg
            change 2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1 ≤ x ^ (9 * j + 203) at hsm
            linarith only [htwo, hreg, hsm]
        _ ≤ x ^ (9 * j + 203) * x ^ 2 :=
          mul_le_mul_of_nonneg_left (const_le_pow hx2 (by norm_num)) (by positivity)
        _ = _ := by rw [← pow_add]
    have hηl : 1 ≤ call.params.eta * x ^ (5 * j + 201) :=
      (div_le_iff₀ (pow_pos hx0 _)).mp hEnv.parameters.eta_lower
    have h2 : 1 ≤ th * x ^ (14 * j + 407) := by
      set den := 2 + callLip call + (2 * ((cutOverlap (Rpub : ℝ) : ℕ) : ℝ) + 1)
      have hd0 : 0 < den := by unfold den; have := callLip_nonneg call; positivity
      have h3 : den * 2 ≤ x ^ (9 * j + 206) := by
        rw [show 9 * j + 206 = (9 * j + 205) + 1 by omega, pow_succ]
        exact mul_le_mul hden hx2 two_pos.le (by positivity)
      rw [hth_eq, div_div, div_mul_eq_mul_div, one_le_div (by positivity)]
      calc den * 2 ≤ x ^ (9 * j + 206) * 1 := by rw [mul_one]; exact h3
        _ ≤ x ^ (9 * j + 206) * (call.params.eta * x ^ (5 * j + 201)) :=
          mul_le_mul_of_nonneg_left hηl (by positivity)
        _ = call.params.eta * x ^ (14 * j + 407) := by
          rw [show 14 * j + 407 = (9 * j + 206) + (5 * j + 201) by omega, pow_add]; ring
    exact h2.trans (mul_le_mul_of_nonneg_left (hxZ _ _ (by omega)) hth0.le)
  have hthαh : 1 ≤ th * (call.params.alpha * call.params.h) * Zu ^ 409 := by
    have := mul_le_mul hthZ hαh zero_le_one (by positivity)
    rw [one_mul] at this
    exact this.trans_eq (by ring)
  have hcut : cutoff t.U ≤ Zu ^ 29 := by
    rw [htU]; unfold cutoff
    calc 260 * initialBound call ≤ Zu ^ 9 * Zu ^ 20 :=
          mul_le_mul (const 260 9 (by norm_num))
            (hEnv.U_upper.trans (hxZ _ _ (by omega))) (by linarith [initialBound_one call]) (by positivity)
      _ = Zu ^ 29 := by ring
  have hn_pos : 0 < pOut.n := lt_of_lt_of_le (Nat.two_pow_pos _) hres
  have hn_wd : pOut.n ≤ 2 ^ wd := by
    have hmem : pOut.n ∈ (mkSetupWords'
      (Loop.sourceState base static params w.ell (pointGrid (ci.toParsed Rpub) w)
        cfg ci.store { c with point := q } xs i)
      cutsW pOut).dataNats := by
      unfold Setup.Words.dataNats
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inr rfl
    exact hBnd.data pOut.n hmem
  -- Exact component equalities for `ctx.2` from `hctx` and `hcfg.resScales`
  have hctx_eq : ctx.2 =
      ((pOut.n, w.Z, w.Z), (w.Z ^ 7, w.Z, pOut.n * w.Z), (4 * w.unit, w.Z ^ 4, 4 * w.unit)) := by
    rw [hctx]
    change ((pOut.n, cfg.resScales.1.1, cfg.resScales.1.2),
      (cfg.resScales.2.1.1, cfg.resScales.2.1.2.1, pOut.n * cfg.resScales.2.1.2.2),
      cfg.resScales.2.2) = _
    rw [hcfg.resScales]
    rfl
  have hn_c : ctx.2.n = pOut.n := by rw [hctx_eq]; rfl
  have hD_c : ctx.2.D = w.Z := by rw [hctx_eq]; rfl
  have hC_c : ctx.2.Cmax = w.Z := by rw [hctx_eq]; rfl
  have hM_c : ctx.2.M = w.Z ^ 7 := by rw [hctx_eq]; rfl
  have hT_c : ctx.2.T = w.Z := by rw [hctx_eq]; rfl
  have hV_c : ctx.2.V = pOut.n * w.Z := by rw [hctx_eq]; rfl
  have hb_c : ctx.2.bits = 4 * w.unit := by rw [hctx_eq]; rfl
  have hS_c : ctx.2.scaleWord = w.Z ^ 4 := by rw [hctx_eq]; rfl
  have hW_c : ctx.2.width = 4 * w.unit := by rw [hctx_eq]; rfl
  have hW0_u : ci.W₀ ≤ w.unit := by
    have h1 := hw.unit_ge
    have h2 : ci.W₀ ≤ (j + 1) * (C_w * (j + 1) * (w.ell + w.kappaBits + ci.W₀ + 1) +
        w.ell + w.kappaBits + ci.W₀ + 1) :=
      (by omega : ci.W₀ ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact h2.trans h1
  have hZ_ge_2 : (2 : ℝ) ≤ (w.Z : ℝ) := hZu2.trans (by simpa using hZu_Z 1 (by norm_num))
  have hZ1 : (1 : ℝ) ≤ (w.Z : ℝ) := by linarith
  have hZpos : (0 : ℝ) < (w.Z : ℝ) := by linarith
  refine
    { grid := hn_c
      residual := hres
      margin := ?_
      cap := fun bl => ?_
      one_le_bits := by rw [hb_c]; omega
      scale := by
        rw [hS_c, hb_c, hZ_eq]
        change (2 ^ w.unit) ^ 4 = 2 ^ (4 * w.unit)
        rw [← pow_mul]; congr 1; ring
      widthBase := by rw [hW_c]; omega
      accuracy := ?_
      two_le_floor := by
        rw [hT_c, hZ_eq]
        exact (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      floor := fun bl jj => ?_
      valueCap := ?_
      gradCap := fun bl jj => ?_
      sentinel := ?_
      fits := ?_ }
  · -- margin: `2 * (progressBound call + 2) ≤ w.Z`
    rw [hD_c]
    calc 2 * (progressBound call + 2) ≤ Zu ^ 1 * Zu ^ 57 :=
          mul_le_mul (const 2 1 (by norm_num)) hP2 (by linarith) (by positivity)
      _ = Zu ^ 58 := by ring
      _ ≤ (w.Z : ℝ) := hZu_Z 58 (by norm_num)
  · -- cap: `4 * gr ≤ w.Z * τ`
    rw [hC_c]
    have h1 : 4 * gr ≤ Zu ^ 75 := by
      calc 4 * gr ≤ Zu ^ 2 * Zu ^ 73 := mul_le_mul (const 4 2 (by norm_num)) hgrZ hgr0 (by positivity)
        _ = Zu ^ 75 := by ring
    calc 4 * gr ≤ Zu ^ 75 * 1 := by linarith
      _ ≤ Zu ^ 75 * (call.s.st.tau * Zu) :=
          mul_le_mul_of_nonneg_left (low hτ0 hτ_b.2.1) (by positivity)
      _ = Zu ^ 76 * call.s.st.tau := by ring
      _ ≤ (w.Z : ℝ) * call.s.st.tau :=
          mul_le_mul_of_nonneg_right (hZu_Z 76 (by norm_num)) hτ0.le
  · -- accuracy: take `ε := ((w.Z : ℝ) ^ 3)⁻¹`
    rw [hb_c, hC_c, hD_c]
    have hZ3pos : (0 : ℝ) < (w.Z : ℝ) ^ 3 := pow_pos hZpos 3
    have hZ2pos : (0 : ℝ) < (w.Z : ℝ) ^ 2 := pow_pos hZpos 2
    have hZu6 : (0 : ℝ) ≤ Zu ^ 6 := (pow_pos hZu_pos 6).le
    have hZu5 : (0 : ℝ) ≤ Zu ^ 5 := (pow_pos hZu_pos 5).le
    have hthαh0 : (0 : ℝ) ≤ th * (call.params.alpha * call.params.h) :=
      (mul_pos hth0 (mul_pos hα0 hh0)).le
    refine ⟨((w.Z : ℝ) ^ 3)⁻¹, inv_pos.mpr hZ3pos, ?_, ?_, fun bl => ?_⟩
    · rw [one_div]
      exact inv_anti₀ two_pos (hZ_ge_2.trans (le_self_pow₀ hZ1 (by norm_num)))
    · have hpow4 : (2 : ℝ) ^ (4 * w.unit) = (w.Z : ℝ) ^ 3 * (w.Z : ℝ) := by
        rw [hZ_r, ← pow_mul, ← pow_add]; congr 1; ring
      rw [hpow4, inv_mul_cancel_left₀ hZ3pos.ne']
      exact hw.kappa_le.trans ((pow_le_pow_right₀ one_le_two hkap_U).trans
        (by simpa using hZu_Z 1 (by norm_num)))
    · change call.s.st.tau * ((w.Z : ℝ) ^ 3)⁻¹ * (2 * ((w.Z : ℝ) + 1)) * (w.Z : ℝ) /
          (call.params.alpha * call.params.h) ≤ th / 8
      rw [div_le_iff₀ (mul_pos hα0 hh0)]
      have hZ1_le : (w.Z : ℝ) + 1 ≤ 2 * (w.Z : ℝ) := by linarith
      have hnum : 16 * call.s.st.tau * ((w.Z : ℝ) + 1) ≤ Zu ^ 6 * (w.Z : ℝ) := by
        have h32 : 32 * call.s.st.tau ≤ Zu ^ 6 := by
          calc 32 * call.s.st.tau ≤ Zu ^ 5 * Zu :=
                mul_le_mul (const 32 5 (by norm_num)) hτZ hτ0.le hZu5
            _ = Zu ^ 6 := by ring
        calc 16 * call.s.st.tau * ((w.Z : ℝ) + 1) ≤ 16 * call.s.st.tau * (2 * (w.Z : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ1_le (mul_nonneg (by norm_num) hτ0.le)
          _ = (32 * call.s.st.tau) * (w.Z : ℝ) := by ring
          _ ≤ Zu ^ 6 * (w.Z : ℝ) := mul_le_mul_of_nonneg_right h32 hZpos.le
      have hden : Zu ^ 6 * (w.Z : ℝ) ≤ th * (call.params.alpha * call.params.h) * (w.Z : ℝ) ^ 2 := by
        calc Zu ^ 6 * (w.Z : ℝ) = Zu ^ 6 * 1 * (w.Z : ℝ) := by ring
          _ ≤ Zu ^ 6 * (th * (call.params.alpha * call.params.h) * Zu ^ 409) * (w.Z : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hthαh hZu6) hZpos.le
          _ = th * (call.params.alpha * call.params.h) * (Zu ^ 415 * (w.Z : ℝ)) := by ring
          _ ≤ th * (call.params.alpha * call.params.h) * ((w.Z : ℝ) * (w.Z : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hZu_Z 415 (by norm_num)) hZpos.le) hthαh0
          _ = th * (call.params.alpha * call.params.h) * (w.Z : ℝ) ^ 2 := by ring
      have h3 := hnum.trans hden
      rw [show call.s.st.tau * ((w.Z : ℝ) ^ 3)⁻¹ * (2 * ((w.Z : ℝ) + 1)) * (w.Z : ℝ) =
        (2 * call.s.st.tau * ((w.Z : ℝ) + 1)) / (w.Z : ℝ) ^ 2 by field_simp [hZpos.ne'],
        div_le_iff₀ hZ2pos]
      linear_combination (1 / 8 : ℝ) * h3
  · -- floor: `τ * β * (2 / w.Z) / (α * h) ≤ th / 8`
    rw [hT_c]
    set β := (src call bl (Setup.ascOrder call bl)).base jj
    have hβZ : β ≤ Zu := (hβ bl jj).1.trans hwd_Zu
    have hZu4 : (0 : ℝ) ≤ Zu ^ 4 := (pow_pos hZu_pos 4).le
    have hZu5 : (0 : ℝ) ≤ Zu ^ 5 := (pow_pos hZu_pos 5).le
    have hZu6 : (0 : ℝ) ≤ Zu ^ 6 := (pow_pos hZu_pos 6).le
    have hthαh0 : (0 : ℝ) ≤ th * (call.params.alpha * call.params.h) :=
      (mul_pos hth0 (mul_pos hα0 hh0)).le
    change call.s.st.tau * β * (2 / (w.Z : ℝ)) / (call.params.alpha * call.params.h) ≤ th / 8
    rw [div_le_iff₀ (mul_pos hα0 hh0)]
    have h16 : 16 * call.s.st.tau * β ≤ Zu ^ 6 := by
      calc 16 * call.s.st.tau * β ≤ (Zu ^ 4 * Zu) * Zu :=
            mul_le_mul (mul_le_mul (const 16 4 (by norm_num)) hτZ hτ0.le hZu4)
              hβZ (hβ0 bl jj).le (mul_nonneg hZu4 hZu_pos.le)
        _ = Zu ^ 6 := by ring
    have h2 : Zu ^ 6 ≤ th * (call.params.alpha * call.params.h) * (w.Z : ℝ) := by
      calc Zu ^ 6 = Zu ^ 6 * 1 := (mul_one _).symm
        _ ≤ Zu ^ 6 * (th * (call.params.alpha * call.params.h) * Zu ^ 409) :=
            mul_le_mul_of_nonneg_left hthαh hZu6
        _ = th * (call.params.alpha * call.params.h) * Zu ^ 415 := by ring
        _ ≤ th * (call.params.alpha * call.params.h) * (w.Z : ℝ) :=
            mul_le_mul_of_nonneg_left (hZu_Z 415 (by norm_num)) hthαh0
    have h3 := h16.trans h2
    rw [show call.s.st.tau * β * (2 / (w.Z : ℝ)) = (2 * call.s.st.tau * β) / (w.Z : ℝ) by ring,
      div_le_iff₀ hZpos]
    linear_combination (1 / 8 : ℝ) * h3
  · -- valueCap: `w.Z ^ 4 * w.Z ≤ w.Z ^ 7`
    rw [hS_c, hC_c, hM_c]
    push_cast
    calc (w.Z : ℝ) ^ 4 * (w.Z : ℝ) = (w.Z : ℝ) ^ 5 := by ring
      _ ≤ (w.Z : ℝ) ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
  · -- gradCap: `w.Z ^ 4 * (5 * d.L + 1) * w.Z * w.Z ≤ w.Z ^ 7 * β`
    rw [hS_c, hC_c, hD_c, hM_c]
    set β := (src call bl (Setup.ascOrder call bl)).base jj
    have hZ6 : (0 : ℝ) ≤ (w.Z : ℝ) ^ 6 := (pow_pos hZpos 6).le
    have hZu4 : (0 : ℝ) ≤ Zu ^ 4 := (pow_pos hZu_pos 4).le
    have hZu5 : (0 : ℝ) ≤ Zu ^ 5 := (pow_pos hZu_pos 5).le
    push_cast
    have h5L1 : 5 * d.L + 1 ≤ Zu ^ 5 := by
      have h1 : (1 : ℝ) ≤ Zu ^ 4 := one_le_pow₀ hZu1
      have h2 : Zu ^ 4 * 2 ≤ Zu ^ 5 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 hZu4
      linarith
    calc (w.Z : ℝ) ^ 4 * (5 * d.L + 1) * (w.Z : ℝ) * (w.Z : ℝ)
        = (w.Z : ℝ) ^ 6 * ((5 * d.L + 1) * 1) := by ring
      _ ≤ (w.Z : ℝ) ^ 6 * (Zu ^ 5 * (β * Zu)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h5L1 (low (hβ0 bl jj) (hβ bl jj).2.1) zero_le_one hZu5) hZ6
      _ = (w.Z : ℝ) ^ 6 * Zu ^ 6 * β := by ring
      _ ≤ (w.Z : ℝ) ^ 6 * (w.Z : ℝ) * β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hZu_Z 6 (by norm_num)) hZ6) (hβ0 bl jj).le
      _ = (w.Z : ℝ) ^ 7 * β := by ring
  · -- sentinel: `t.η + 6 * cutoff t.U + 1 ≤ (pOut.n * w.Z) / pOut.n`
    rw [hV_c, htη]
    have hnr : (0 : ℝ) < pOut.n := by exact_mod_cast hn_pos
    have hVn : ((pOut.n * w.Z : ℕ) : ℝ) / pOut.n = (w.Z : ℝ) := by
      push_cast; field_simp [hnr.ne']
    rw [hVn]
    have h8 : (8 : ℝ) * Zu ^ 29 ≤ (w.Z : ℝ) := by
      calc (8 : ℝ) * Zu ^ 29 ≤ Zu ^ 3 * Zu ^ 29 :=
            mul_le_mul_of_nonneg_right (const 8 3 (by norm_num)) (pow_pos hZu_pos 29).le
        _ = Zu ^ 32 := by ring
        _ ≤ (w.Z : ℝ) := hZu_Z 32 (by norm_num)
    have h1 : (1 : ℝ) ≤ Zu ^ 29 := one_le_pow₀ hZu1
    linarith
  · -- fits: every guarded query point fits width `4 * w.unit`
    intro bl jj z hz y hy hy0
    rw [hW_c]
    set β := (src call bl (Setup.ascOrder call bl)).base jj
    have hy' : (y : ℝ) = β * (1 + call.params.h * ((z : ℝ) / pOut.n)) := hy
    obtain ⟨qb, hqb, hdb⟩ := (hβ bl jj).2.2
    obtain ⟨qh, hqh, hdh⟩ := hh_b.2.2
    have hyq : y = qb * (1 + qh * ((z : ℚ) / pOut.n)) := by
      have : (y : ℝ) = ((qb * (1 + qh * ((z : ℚ) / pOut.n)) : ℚ) : ℝ) := by
        have hqb' : (qb : ℝ) = β := hqb
        rw [hy', ← hqb', ← hqh]; push_cast; ring
      exact_mod_cast this
    let D : ℕ := qb.den * qh.den * pOut.n
    let N : ℤ := qb.num * (qh.den * pOut.n + qh.num * z)
    have hD0 : 0 < D := Nat.mul_pos (Nat.mul_pos qb.den_pos qh.den_pos) hn_pos
    have hy_div : y = (N : ℚ) / D := by
      have h1 : (qb.den : ℚ) ≠ 0 := by exact_mod_cast qb.den_pos.ne'
      have h2 : (qh.den : ℚ) ≠ 0 := by exact_mod_cast qh.den_pos.ne'
      have h3 : (pOut.n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have e1 : qb = (qb.num : ℚ) / qb.den := (Rat.num_div_den qb).symm
      have e2 : qh = (qh.num : ℚ) / qh.den := (Rat.num_div_den qh).symm
      rw [hyq]
      conv_lhs => rw [e1, e2]
      simp only [N, D]; push_cast; field_simp
    have hD_le : D ≤ 2 ^ (3 * U) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul hdb hdh) hn_wd
      rw [← pow_add, ← pow_add] at h1
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy_abs : (y : ℝ) ≤ Zu ^ 32 := by
      rw [hy']
      have h1 : call.params.h * ((z : ℝ) / pOut.n) ≤ Zu ^ 30 := by
        refine (mul_le_mul_of_nonneg_left (le_abs_self _) hh0.le).trans ?_
        calc call.params.h * |(z : ℝ) / pOut.n| ≤ Zu * Zu ^ 29 :=
              mul_le_mul hhZ (hz.le.trans hcut) (abs_nonneg _) hZu_pos.le
          _ = Zu ^ 30 := by ring
      have h2 : 1 + call.params.h * ((z : ℝ) / pOut.n) ≤ Zu ^ 31 := by
        have h3 : (1 : ℝ) ≤ Zu ^ 30 := one_le_pow₀ hZu1
        have h4 : Zu ^ 30 * 2 ≤ Zu ^ 31 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left hZu2 (pow_pos hZu_pos 30).le
        linarith
      have h5 : 0 ≤ 1 + call.params.h * ((z : ℝ) / pOut.n) := by
        have h6 : (0 : ℝ) < y := by exact_mod_cast hy0
        rw [hy'] at h6
        exact (pos_of_mul_pos_right h6 (hβ0 bl jj).le).le
      calc β * (1 + call.params.h * ((z : ℝ) / pOut.n)) ≤ Zu * Zu ^ 31 :=
            mul_le_mul ((hβ bl jj).1.trans hwd_Zu) h2 h5 hZu_pos.le
        _ = Zu ^ 32 := by ring
    have hN_le : N.natAbs ≤ 2 ^ (4 * w.unit) := by
      have hNr : ((N.natAbs : ℕ) : ℝ) = (y : ℝ) * (D : ℝ) := by
        have h1 : (y : ℝ) * (D : ℝ) = (N : ℝ) := by
          have hq1 : y * (D : ℚ) = (N : ℚ) := by
            rw [hy_div]; exact div_mul_cancel₀ _ (by exact_mod_cast hD0.ne')
          exact_mod_cast hq1
        have hNpos : (0 : ℝ) ≤ (N : ℝ) := by
          rw [← h1]
          exact mul_nonneg (by exact_mod_cast hy0.le) (Nat.cast_nonneg _)
        rw [h1]
        have hN0 : (0 : ℤ) ≤ N := by exact_mod_cast hNpos
        have hEq : (N.natAbs : ℤ) = N := Int.natAbs_of_nonneg hN0
        have hEqR : ((N.natAbs : ℤ) : ℝ) = (N : ℝ) := by exact_mod_cast hEq
        simpa using hEqR
      have hDr : (D : ℝ) ≤ Zu ^ 3 := by
        have h1 : (D : ℝ) ≤ ((2 ^ (3 * U) : ℕ) : ℝ) := by exact_mod_cast hD_le
        have h2 : ((2 ^ (3 * U) : ℕ) : ℝ) = Zu ^ 3 := by
          push_cast; change (2 : ℝ) ^ (3 * U) = ((2 : ℝ) ^ U) ^ 3; rw [← pow_mul, mul_comm]
        exact h2 ▸ h1
      have hNr_le : ((N.natAbs : ℕ) : ℝ) ≤ ((2 ^ (4 * w.unit) : ℕ) : ℝ) := by
        rw [hNr]
        calc (y : ℝ) * (D : ℝ) ≤ Zu ^ 32 * Zu ^ 3 :=
              mul_le_mul hy_abs hDr (Nat.cast_nonneg _) (pow_pos hZu_pos 32).le
          _ = Zu ^ 35 := by ring
          _ ≤ (w.Z : ℝ) := hZu_Z 35 (by norm_num)
          _ = (2 : ℝ) ^ w.unit := hZ_r
          _ ≤ (2 : ℝ) ^ (4 * w.unit) := pow_le_pow_right₀ one_le_two (by omega)
          _ = ((2 ^ (4 * w.unit) : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hNr_le
    rw [hy_div]
    exact signedRatio_fits_of_int_frac hD0 hN_le
      (hD_le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end BlockFlow.Word.Program.RefineRegion.FineValid
