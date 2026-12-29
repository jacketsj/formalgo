import BlockFlow.Word.Applications.High.Schedule

/-!
# WP7b: Validity and asymptotic bounds for `highScheduleFn`

For any valid `x : HighInput` with `1 ≤ x.1.m` and compile-time constants `P : ScheduleParams`:
1. `highSchedule_valid` proves all 16 `SeedsValid` obligations, `W_ext`/`b_eval`/`W_eval`
   accuracy & overflow bounds, `T_q1`/`T_q2`/`T_eval` query-work bounds, `tapeSlice` bounds,
   the non-circular `metricCap` bound, and VM width/clock bounds `(L1, T1, L2, T2, capOut)`.
2. `highSchedule_asymp` proves `L1 ≤ L2 = O(logScale^d)`, `totalTape = O(size * logScale^d)`,
   `T1, T2 = O((size + xsLen) * logScale^d)`, and `highScheduleRegion.plan.cost = O(logScale^d)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Elementary `clog`, `log2`, `subR`, and `hierWidthP` inequalities -/

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

theorem log2_le_clog (n : ℕ) : n.log2 ≤ Nat.clog 2 n := by
  by_cases h0 : n = 0
  · simp [h0]
  · have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le h0
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans (Nat.le_pow_clog (by decide) n))

theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)

theorem clog_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) k

theorem clog_add_le (a b : ℕ) : Nat.clog 2 (a + b) ≤ Nat.clog 2 a + Nat.clog 2 b + 1 := by
  apply Nat.clog_le_of_le_pow
  have ha : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by decide) a
  have hb : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by decide) b
  have h1 : 2 ^ Nat.clog 2 a ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have h2 : 2 ^ Nat.clog 2 b ≤ 2 ^ (Nat.clog 2 a + Nat.clog 2 b) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  rw [pow_succ, mul_two]
  omega

theorem clog_le_of_poly {N M k : ℕ} (hM : 1 ≤ M) (h : N ≤ M ^ k) :
    Nat.clog 2 N ≤ k * Nat.clog 2 M :=
  (Nat.clog_mono_right 2 h).trans (clog_pow_le M k)

theorem highData_K_pos (x : HighInput) (hm : 1 ≤ x.1.m) : 1 ≤ x.1.K := by
  have h0 : Fin x.1.m := ⟨0, hm⟩
  exact Nat.pos_of_ne_zero fun hK => by
    have hlt := (x.1.block (x.1.group h0)).isLt
    omega

theorem highData_U_pos (x : HighInput) : 1 ≤ x.1.U :=
  le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le

theorem highData_J_le_m (x : HighInput) : x.1.J ≤ x.1.m :=
  (highData_R_bounds x).2.2.2.2.2

theorem highData_arity_le (x : HighInput) : blockArity x.1.block ≤ max 1 x.1.J := by
  unfold blockArity
  refine max_le (le_max_left 1 _) ?_
  refine (Finset.sup_le fun B _ => ?_).trans (le_max_right 1 _)
  have h1 : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
  simpa using h1

theorem highData_subR_ge_R (x : HighInput) : x.1.R ≤ (ParsedHigh.ofHighData x.1).subR := by
  set h := ParsedHigh.ofHighData x.1
  have hsubR_eq : h.subR = 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size := by
    change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU + 2 * x.1.p * x.1.degree +
      2 * x.1.size = _
    rw [ParsedHigh.subU_ofHighData]
  have hU_le : x.1.U ≤ highSubU x.1 := by
    unfold highSubU
    have := highScaleMult_pos x.1
    nlinarith
  have hR : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
  have hpd : 2 * (x.1.p * x.1.degree) = 2 * x.1.p * x.1.degree := by ring
  rw [hR, hsubR_eq]
  rcases le_total (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) with hle | hle
  · rw [max_eq_right hle]; omega
  · rw [max_eq_left hle]; omega

theorem highData_subR_ge_four (x : HighInput) : 4 ≤ (ParsedHigh.ofHighData x.1).subR := by
  have h1 := highData_subR_ge_R x
  have hR : 4 ≤ x.1.R := by
    have : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
    omega
  omega

theorem highData_clog_subR_le (x : HighInput) :
    Nat.clog 2 (ParsedHigh.ofHighData x.1).subR ≤ 24 * logScale x := by
  have h1 := highSubR_le x
  have h2 : Nat.clog 2 (ParsedHigh.ofHighData x.1).subR ≤ 12 * Nat.clog 2 (x.1.R + 2) :=
    clog_le_of_poly (by omega) h1
  have hR2 : 2 ≤ x.1.R := (highData_R_bounds x).1
  have h3 : Nat.clog 2 (x.1.R + 2) ≤ logScale x := by
    change Nat.clog 2 (x.1.R + 2) ≤ Nat.clog 2 x.1.R + 1
    have h4 : x.1.R + 2 ≤ 2 * x.1.R := by omega
    have h5 : 2 * x.1.R ≤ 2 ^ (Nat.clog 2 x.1.R + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) x.1.R)
    exact Nat.clog_le_of_le_pow (h4.trans h5)
  omega

private theorem hierWidthP_ge_bf_core (ell L r cAux : ℕ) :
    20 * ((60 * ell + 1) + 10000000 * (roundBoundP L r + depthBoundP L r + levelCountP L + 13) +
      (6 + 3 * (roundBoundP L r + 1) + (r + 5) * L)) ≤ hierWidthP ell L r cAux := by
  unfold hierWidthP
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 4000000))
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left 20
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact Nat.le_add_right _ _

theorem hierWidthP_ge_terms (ell r cAux : ℕ) :
    r ≤ hierWidthP ell (35 * ell + 2) r cAux ∧
    256 * ell + 512 < hierWidthP ell (35 * ell + 2) r cAux := by
  have hcore := hierWidthP_ge_bf_core ell (35 * ell + 2) r cAux
  have h1 : r ≤ (r + 5) * (35 * ell + 2) :=
    (by omega : r ≤ r + 5).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h2 : 10000000 ≤ 10000000 * (roundBoundP (35 * ell + 2) r +
      depthBoundP (35 * ell + 2) r + levelCountP (35 * ell + 2) + 13) :=
    Nat.le_mul_of_pos_right 10000000 (by omega)
  omega

theorem schedDerived_ofHighData (x : HighInput) (baseLen xsLen : ℕ) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    schedDerived (schedInOf h bs baseLen xsLen) =
      (highScaleMult x.1, highSubU x.1, highSubEps x.1, h.subR, interiorDenom x.1) := by
  intro h bs
  have hsm : (schedDerived (schedInOf h bs baseLen xsLen)).1 = highScaleMult x.1 := by
    unfold schedDerived schedInOf highScaleMult
    simp only [h, ParsedHigh.ofHighData, ParsedHigh.n, ParsedHigh.m, ParsedHigh.K, ParsedHigh.U,
      ParsedHigh.eps, ParsedHigh.p, ParsedHigh.deg, ParsedHigh.sMax]
    ring
  have hsU : (schedDerived (schedInOf h bs baseLen xsLen)).2.1 = highSubU x.1 := by
    change 64 * (schedDerived (schedInOf h bs baseLen xsLen)).1 * x.1.U = highSubU x.1
    rw [hsm]; rfl
  have hsE : (schedDerived (schedInOf h bs baseLen xsLen)).2.2.1 = highSubEps x.1 := by
    change 32 * (schedDerived (schedInOf h bs baseLen xsLen)).1 * x.1.eps = highSubEps x.1
    rw [hsm]; rfl
  have hsR : (schedDerived (schedInOf h bs baseLen xsLen)).2.2.2.1 = h.subR := by
    change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K +
      2 * (schedDerived (schedInOf h bs baseLen xsLen)).2.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size =
      4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU + 2 * x.1.p * x.1.degree + 2 * x.1.size
    rw [hsU, ParsedHigh.subU_ofHighData]
  have hiD : (schedDerived (schedInOf h bs baseLen xsLen)).2.2.2.2 = interiorDenom x.1 := by
    change 64 * (schedDerived (schedInOf h bs baseLen xsLen)).2.1 * x.1.U = interiorDenom x.1
    rw [hsU]; rfl
  exact Prod.ext hsm (Prod.ext hsU (Prod.ext hsE (Prod.ext hsR hiD)))

/-! ## 2. Main schedule validity package `HighSchedValid` -/

/-- Exact validity obligations guaranteed by `highScheduleFn P` on any valid `HighInput` (`m ≥ 1`). -/
structure HighSchedValid (P : ScheduleParams) (x : HighInput) (xsLen : ℕ) : Prop where
  seeds_valid :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    SeedsValid P.a_hier P.A_setup P.C_w h.subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      w.widthBase w
  steps_eq :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.1.2.2.2.1 = highBisectSteps x.1
  tps_eq :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.1.2.2.2.2.1 = 2 ^ highBisectSteps x.1
  W_ext_exists :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    ∃ W_ext : ℕ,
      w.widthBase = max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ∧
      x.1.p ≤ 2 ^ W_ext ∧
      x.1.p * x.1.p + 2 ≤ 2 ^ W_ext ∧
      max (8 * x.1.hi) (2 * x.1.U) * 2 ^ highBisectSteps x.1 ≤ 2 ^ W_ext
  b_eval_pos :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    1 ≤ out.1.2.2.1.2.2.1
  W_eval_ge :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    (schedWideSeeds out).widthBase ≤ out.1.2.2.1.2.2.2
  W_eval_load :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤
      2 ^ out.1.2.2.1.2.2.2
  b_eval_κ :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale out.1.2.2.1.2.2.1 : ℝ)
  b_eval_K :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    64 * x.1.K ≤ Precision.scale out.1.2.2.1.2.2.1
  totalTape_eq :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.2.2.2.2.2 = (highBisectSteps x.1 + 2) * out.1.2.2.2.2.2.1
  capAB_eq :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.1.2.2.2.2.2.2 = 8 * x.1.hi * 2 ^ highBisectSteps x.1
  capOut_eq :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.2.2.2.2.1 = powNatSq256 (h.subR + 2)
  L1_le_L2 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.2.2.1.1 ≤ out.2.2.2.1.1
  exps_lt_L1 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let ex := out.2.1
    let L1 := out.2.2.1.1
    ex.1 < L1 ∧ ex.2.1 < L1 ∧ ex.2.2.1 < L1 ∧ ex.2.2.2.1 < L1 ∧
      ex.2.2.2.2.1 < L1 ∧ ex.2.2.2.2.2.1 < L1 ∧ ex.2.2.2.2.2.2 < L1
  capOut_lt_L2 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    out.2.2.2.2.1 < 2 ^ out.2.2.2.1.1
  base_words_lt_L1 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    ∀ v ∈ Code.encode (Value := ℕ) (h, bs), v < 2 ^ out.2.2.1.1
  seed1_words_lt_L1 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    ∀ v ∈ schedSeedWords1 out, v < 2 ^ out.2.2.1.1
  seed2_words_lt_L2 :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    ∀ a_num b_num, a_num ≤ out.1.2.2.2.2.2.2 → b_num ≤ out.1.2.2.2.2.2.2 →
      ∀ v ∈ schedSeedWords2 out a_num b_num, v < 2 ^ out.2.2.2.1.1
  metricCap_ge :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    let tapeSlice := out.1.2.2.2.2.2.1
    ∀ r_num r_den : ℕ,
      r_num ≤ 8 * x.1.hi * 2 ^ highBisectSteps x.1 →
      r_den ≤ 2 * x.1.U * 2 ^ highBisectSteps x.1 →
      ∀ xs_slice : List ℕ, xs_slice.length ≤ tapeSlice → (∀ v ∈ xs_slice, v ≤ 1) →
        P.C1 * (inputMetric (h.toSubCore, (bs, (x.1.p, r_num, r_den)), xs_slice) + w.baseScale) ^ P.e1 ≤
          w.metricCap
  L1_metric :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    let ep := (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2)
    let seeds1 : HighStage1Seeds := (w, ep, (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1))
    ∀ xs : List ℕ, xs.length ≤ max xsLen out.2.2.2.2.2 → (∀ v ∈ xs, v ≤ 1) →
      P.C1_ex * (inputMetric (h, bs, seeds1, xs) + 2) ^ P.d1_ex ≤ 2 ^ out.2.2.1.1
  L2_metric :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    let ep := (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2)
    let L1 := out.2.2.1.1
    ∀ a_num b_num, a_num ≤ out.1.2.2.2.2.2.2 → b_num ≤ out.1.2.2.2.2.2.2 →
      ∀ candA candB : List FixedGrid.Parts × List FixedGrid.Parts,
        candA.1.length ≤ x.1.m → candA.2.length ≤ x.1.n →
        candB.1.length ≤ x.1.m → candB.2.length ≤ x.1.n →
        (∀ q ∈ candA.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
        (∀ q ∈ candA.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
        (∀ q ∈ candB.1, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
        (∀ q ∈ candB.2, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
        P.C2_ex * (inputMetric ((h, bs, (w, ep, out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In) + 2) ^ P.d2_ex ≤
          2 ^ out.2.2.2.1.1

private theorem code_encode_length_parts_list (ps : List FixedGrid.Parts) :
    (Code.encode (Value := ℕ) ps).length = 1 + 2 * ps.length := by
  change (ps.length :: ps.flatMap (Code.encode (Value := ℕ))).length = 1 + 2 * ps.length
  rw [List.length_cons]
  have hfm : (ps.flatMap (Code.encode (Value := ℕ))).length = 2 * ps.length := by
    induction ps with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨a, b⟩
      change ([a, b] ++ tl.flatMap (Code.encode (Value := ℕ))).length = 2 * (tl.length + 1)
      rw [List.length_append, ih]; simp; omega
  omega

private theorem code_encode_length_nat_list (xs : List ℕ) :
    (Code.encode (Value := ℕ) xs).length = 1 + xs.length := by
  change (xs.length :: xs.flatMap (fun v : ℕ => [v])).length = 1 + xs.length
  simp [Nat.add_comm]

private theorem code_encode_length_subCore_le_base (x : HighInput) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    (Code.encode (Value := ℕ) h.toSubCore).length ≤
      (Code.encode (Value := ℕ) (h, bs)).length := by
  intro h bs
  have hbl := baseCodeLen_eq (h, bs)
  have hsc : (Code.encode (Value := ℕ) h.toSubCore).length =
      15 + 10 * h.edges.length + 2 * h.demands.length + h.blocks.length := by
    have hcode : Code.encode (Value := ℕ) h.toSubCore =
        [h.n, h.m, h.J, h.K, h.subU, h.subEps, h.subDelta, h.subLnum, 1, h.subR, h.arity,
         h.baseWork] ++
        (h.toSubCore.edges.length :: h.toSubCore.edges.flatMap (Code.encode (Value := ℕ))) ++
        (h.toSubCore.demands.length :: h.toSubCore.demands.flatMap (Code.encode (Value := ℕ))) ++
        (h.toSubCore.blocks.length :: h.toSubCore.blocks) := by
      change (([h.n] ++ ([h.m] ++ ([h.J] ++ [h.K]))) ++ ([h.subU] ++ ([h.subEps] ++ [h.subDelta])) ++
        (([h.subLnum] ++ [1]) ++ ([h.subR] ++ ([h.arity] ++ [h.baseWork])))) ++
          ((h.toSubCore.edges.length :: h.toSubCore.edges.flatMap (Code.encode (Value := ℕ))) ++
           ((h.toSubCore.demands.length :: h.toSubCore.demands.flatMap (Code.encode (Value := ℕ))) ++
            (h.toSubCore.blocks.length :: h.toSubCore.blocks.flatMap (fun v : ℕ => [v])))) = _
      have hbl_id : h.toSubCore.blocks.flatMap (fun v : ℕ => [v]) = h.toSubCore.blocks := by simp
      rw [hbl_id]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hcode]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have he_len : h.toSubCore.edges.length = h.edges.length := by
      simp [ParsedHigh.toSubCore, ParsedCore.edges]
    have hd_len : h.toSubCore.demands.length = h.demands.length := by
      simp [ParsedHigh.toSubCore, ParsedCore.demands]
    have hb_len : h.toSubCore.blocks.length = h.blocks.length := rfl
    have he_fm : (h.toSubCore.edges.flatMap (Code.encode (Value := ℕ))).length =
        10 * h.toSubCore.edges.length := by
      induction h.toSubCore.edges with
      | nil => rfl
      | cons e tl ih =>
        rcases e with ⟨⟨a, b⟩, ⟨⟨l1, l2⟩, ⟨u1, u2⟩, ⟨s1, s2⟩⟩, ⟨g, c⟩⟩
        change ([a, b, l1, l2, u1, u2, s1, s2, g, c] ++
          tl.flatMap (Code.encode (Value := ℕ))).length = 10 * (tl.length + 1)
        rw [List.length_append, ih]; simp; omega
    have hd_fm : (h.toSubCore.demands.flatMap (Code.encode (Value := ℕ))).length =
        2 * h.toSubCore.demands.length := by
      induction h.toSubCore.demands with
      | nil => rfl
      | cons p tl ih =>
        rcases p with ⟨a, b⟩
        change ([a, b] ++ tl.flatMap (Code.encode (Value := ℕ))).length = 2 * (tl.length + 1)
        rw [List.length_append, ih]; simp; omega
    rw [he_fm, hd_fm, he_len, hd_len, hb_len]
    omega
  rw [hsc, ← hbl]
  unfold baseCodeLen
  dsimp only [ParsedHigh.edges, ParsedHigh.demands, ParsedHigh.blocks]
  omega

private theorem code_encode_length_clipStore_le_base (x : HighInput) (r_num r_den : ℕ) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    (Code.encode (Value := ℕ) ((bs, (x.1.p, r_num, r_den)) : ClipStore)).length ≤
      (Code.encode (Value := ℕ) (h, bs)).length + 3 := by
  intro h bs
  change (Code.encode (Value := ℕ) bs ++ [x.1.p, r_num, r_den]).length ≤
    (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs).length + 3
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem pow2_mul_add_le {a b : ℕ} (ha : a ≤ 2 ^ b) : a ≤ 2 ^ b := ha

private theorem add7_reassoc (a b c d e f g h i j k : ℕ) :
    a + b + c + d + e + f + g + h + i + j + k + 2 =
      a + b + c + d + f + g + (e + h + i + j + k + 2) := by omega

private theorem add7_le_seven {a b c d e f g M : ℕ}
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M)
    (he : e ≤ M) (hf : f ≤ M) (hg : g ≤ M) :
    a + b + c + d + e + f + g ≤ 7 * M := by omega

private theorem seven_mul_pow2_le (k : ℕ) : 7 * 2 ^ k ≤ 2 ^ (k + 4) := by
  rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left (2 ^ k) (by decide : 7 ≤ 2 ^ 4)

private theorem sum13_le {s : ℕ} (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ)
    (hs : s = a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + 1000) :
    a1 ≤ s ∧ a2 ≤ s ∧ a3 ≤ s ∧ a4 ≤ s ∧ a5 ≤ s ∧ a6 ≤ s ∧ a7 ≤ s ∧ a8 ≤ s ∧
    a9 + a10 + 1000 ≤ s ∧ a11 ≤ s ∧ a12 ≤ s ∧ a1 + a2 + 100 ≤ s := by
  subst hs
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem sum13_ext (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x1 x2 x3 : ℕ) :
    a1 + x1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + x2 + x3 + a11 + a12 + 1000 =
      (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + 1000) + x1 + x2 + x3 := by
  omega

private theorem add_mul_le_succ_mul (a b c d : ℕ) (h : b ≤ d) :
    a + b * c ≤ (c + 1) * (a + d) := by
  nlinarith only [h]

private theorem le_of_sum6 (a1 a2 a3 a4 a5 a6 : ℕ) :
    let E := a1 + a2 + a3 + a4 + a5 + a6
    a1 ≤ E ∧ a2 ≤ E ∧ a3 ≤ E ∧ a4 ≤ E ∧ a5 ≤ E ∧ a6 ≤ E := by
  intro E; dsimp only [E]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem lt_of_le_sum8 {a1 a2 a3 a4 a5 a6 a7 a8 L : ℕ}
    (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + 4 * a8 + 60 ≤ L) :
    a1 < L ∧ a2 < L ∧ a3 < L ∧ a4 < L ∧ a5 < L ∧ a6 < L ∧ a7 < L ∧ a8 < L ∧
    2 * a8 < L ∧ a2 + 2 * a8 + 10 < L := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

private theorem le_of_sum8_pred (a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    let M := a1 + a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + 12
    a1 ≤ M - 1 ∧ a2 ≤ M - 1 ∧ a3 ≤ M - 1 ∧ a4 ≤ M - 1 ∧ a5 ≤ M - 1 ∧ a6 ≤ M - 1 ∧
    a7 ≤ M - 1 ∧ a8 ≤ M - 1 ∧ 2 * a8 ≤ M - 1 ∧ a2 + 2 * a8 + 10 ≤ M - 1 ∧
    a8 + 1 ≤ M - 1 ∧ M - 1 + 1 = M := by
  intro M; dsimp only [M]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem le_of_sum9_pred (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    let M := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + 2 * a8 + 12
    a0 ≤ M - 1 ∧ a1 ≤ M - 1 ∧ a2 ≤ M - 1 ∧ a3 ≤ M - 1 ∧ a4 ≤ M - 1 ∧ a5 ≤ M - 1 ∧
    a6 ≤ M - 1 ∧ a7 ≤ M - 1 ∧ a8 ≤ M - 1 ∧ 2 * a8 ≤ M - 1 ∧ a2 + 2 * a8 + 10 ≤ M - 1 ∧
    a8 + 3 ≤ M - 1 ∧ M - 1 + 1 = M := by
  intro M; dsimp only [M]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

private theorem sum_add_le_of_le2 {a b c d e : ℕ} (h1 : a ≤ c) (h2 : b ≤ d)
    (h3 : c + d = e) : a + b ≤ e := by omega

private theorem le_of_sum6_E (a1 a2 a3 a4 a5 c : ℕ) :
    let E := a1 + a2 + a3 + a4 + a5 + 2 * c + 5
    2 * c + 2 ≤ E - 1 ∧ a1 + a2 + a3 + a4 + a5 + c + 4 ≤ E - 1 ∧ E - 1 + 1 = E := by
  intro E; dsimp only [E]; exact ⟨by omega, by omega, by omega⟩

private theorem le_of_sum6_eM (a1 a2 a3 a4 a5 b c : ℕ) :
    a1 + a2 + a3 + a4 + a5 + 2 * c + 5 ≤ a1 + a2 + a3 + a4 + a5 + b + 4 * c + 40 := by
  omega

private theorem le_two_mul_of_le {a b : ℕ} (h : a ≤ b) : 2 * a + 12 ≤ 4 * b + 40 := by omega

private theorem mem_list22 {α : Type} {P : α → Prop} {x : α}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : α}
    (h : x ∈ [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22])
    (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7)
    (h8 : P a8) (h9 : P a9) (h10 : P a10) (h11 : P a11) (h12 : P a12) (h13 : P a13) (h14 : P a14)
    (h15 : P a15) (h16 : P a16) (h17 : P a17) (h18 : P a18) (h19 : P a19) (h20 : P a20)
    (h21 : P a21) (h22 : P a22) : P x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem le_sum6_12 (a1 a2 a3 a4 a5 a6 : ℕ) :
    a1 + a2 ≤ a1 + a2 + a3 + a4 + a5 + a6 := by omega

private theorem le_mul_add_tail (k m b c d : ℕ) :
    b + c + d + 1 ≤ (k + 1) * (m + b + c + d + 1) := by
  have h1 : b + c + d + 1 ≤ m + b + c + d + 1 := by omega
  exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

private theorem smallSum_le_pow {ell unit kappaBits W_0 E : ℕ}
    (hell : 1 ≤ ell) (hu : ell + kappaBits + W_0 + 1 ≤ unit) (hE : ell + unit ≤ E) :
    ell + unit + kappaBits + W_0 + 1 ≤ 2 ^ E := by
  have h1 : ell + unit + kappaBits + W_0 + 1 ≤ 2 * unit := by omega
  have h2 : 2 * unit ≤ 2 ^ (unit + 1) := by
    rw [Nat.pow_succ]; have := Nat.lt_two_pow_self (n := unit); omega
  have h3 : unit + 1 ≤ E := by omega
  exact h1.trans (h2.trans (Nat.pow_le_pow_right (by decide) h3))

private theorem baseScale_le_pow4 (w : WideSeeds) {E : ℕ}
    (hss : w.smallSum ≤ 2 ^ E) (hB : w.B ≤ 2 ^ E) (hZ : w.Z ≤ 2 ^ E)
    (hK : w.kappaPow ≤ 2 ^ E) (hfl : w.floorScale ≤ 2 ^ E)
    (hhw : w.hierWidthPow ≤ 2 ^ E) (hhg : w.hierGameExp ≤ 2 ^ E)
    (hrest : w.hierBudget + w.quality + w.overlap + w.fuel + w.reps + 2 ≤ 2 ^ E) :
    w.baseScale ≤ 2 ^ (E + 4) := by
  unfold WideSeeds.baseScale
  have h1 : w.smallSum + w.B + w.Z + w.kappaPow + w.floorScale + w.hierBudget + w.hierWidthPow +
      w.hierGameExp + w.quality + w.overlap + w.fuel + w.reps + 2 ≤ 8 * 2 ^ E := by omega
  have h2 : 8 * 2 ^ E ≤ 2 ^ (E + 4) := by
    rw [Nat.pow_add]
    have h16 : 2 ^ 4 = 16 := by decide
    omega
  exact h1.trans h2

private theorem schedWideSeeds_fields (o : SchedOut) :
    (schedWideSeeds o).ell = o.1.1.1 ∧
    (schedWideSeeds o).unit = o.1.1.2.1 ∧
    (schedWideSeeds o).kappaBits = o.1.1.2.2.1 ∧
    (schedWideSeeds o).widthBase = o.1.1.2.2.2 ∧
    (schedWideSeeds o).B = 2 ^ o.2.1.1 ∧
    (schedWideSeeds o).Z = 2 ^ o.2.1.2.1 ∧
    (schedWideSeeds o).kappaPow = 2 ^ o.2.1.2.2.1 ∧
    (schedWideSeeds o).reps = o.1.2.1.1 ∧
    (schedWideSeeds o).fuel = o.1.2.1.2.1 ∧
    (schedWideSeeds o).metricCap = 2 ^ o.2.1.2.2.2.1 ∧
    (schedWideSeeds o).hierBudget = o.1.2.1.2.2.1 ∧
    (schedWideSeeds o).hierWidthPow = 2 ^ o.2.1.2.2.2.2.1 ∧
    (schedWideSeeds o).hierGameExp = o.1.2.1.2.2.2 ∧
    (schedWideSeeds o).floorScale = 2 ^ o.2.1.2.2.2.2.2.1 ∧
    (schedWideSeeds o).quality = o.1.2.2.1.1 ∧
    (schedWideSeeds o).overlap = o.1.2.2.1.2.1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
-- Combines 16 `SeedsValid` obligations plus non-circular `metricCap` and `L1/L2` fit bounds.
theorem highSchedule_valid (P : ScheduleParams) (x : HighInput) (hm : 1 ≤ x.1.m) (xsLen : ℕ) :
    HighSchedValid P x xsLen := by
  set h := ParsedHigh.ofHighData x.1
  set bs := highCircuitStore x.1.toCircData
  set baseLen := (Code.encode (Value := ℕ) (h, bs)).length
  set inp := schedInOf h bs baseLen xsLen
  set out := highScheduleFn P inp
  set w := schedWideSeeds out
  have hdrv : schedDerived inp =
      (highScaleMult x.1, highSubU x.1, highSubEps x.1, h.subR, interiorDenom x.1) :=
    schedDerived_ofHighData x baseLen xsLen
  have hU1 : 1 ≤ x.1.U := highData_U_pos x
  have hK1 : 1 ≤ x.1.K := highData_K_pos x hm
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hd1 : 1 ≤ x.1.degree := le_max_left 1 _
  have hR4 : 4 ≤ h.subR := highData_subR_ge_four x
  have hQ_eq : bs.1 = (highCircuitBlocks x.1.toCircData x.2.shape).Q := rfl
  have hQ1 : 1 ≤ bs.1 := le_max_left 1 _
  -- Expose key scalars of `highScheduleFn P inp`
  set ell := Nat.clog 2 h.subR
  set steps := Nat.clog 2 (32 * x.1.hi * x.1.p + 1) + 1
  set tps := min (128 * x.1.hi * x.1.p + 4) (2 ^ steps)
  have hsteps_eq : steps = highBisectSteps x.1 := rfl
  have htps_eq : tps = 2 ^ highBisectSteps x.1 := by
    dsimp only [tps, steps]
    exact min_eq_right (highBisectPow_le x.1)
  have hB_eq : min (2 * h.subR) (2 ^ ell) = 2 ^ ell :=
    min_eq_right (two_pow_clog_le_two_mul h.subR (by omega))
  set B35 := powNatSq35 (min (2 * h.subR) (2 ^ ell))
  have hB35_eq : B35 = 2 ^ (35 * ell) := by
    dsimp only [B35]
    rw [powNatSq35_eq, hB_eq, ← pow_mul, mul_comm]
  set cQ := Nat.clog 2 (bs.1 + 1)
  set cP := Nat.clog 2 (x.1.p + 1)
  set cU := Nat.clog 2 (x.1.U + 1)
  set cK := Nat.clog 2 (64 * x.1.K + 1)
  set cM := Nat.clog 2 (x.1.m + 1)
  set cInt := Nat.clog 2 (interiorDenom x.1 + 1)
  set cSubU := Nat.clog 2 (highSubU x.1 + 1)
  set W_ext := Nat.clog 2 ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
    x.1.p * x.1.p + 2) + 1
  set W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
  set kappaBits := 16 + 5 * cQ + 2 * cP
  set b_eval := if kappaBits + 6 ≤ cK + 1 then cK + 1 else kappaBits + 6
  set wLoad := 120 * ell + 1 + cM + 4 * cU + cInt + cSubU + 4
  set W_eval := if W_0 ≤ wLoad then wLoad else W_0
  set r_g := gameExponent (P.a_hier + 1)
  set d_cut := cutDegree P.a_hier
  set cAux := Nat.clog 2 (auxIterRatioP B35 (35 * ell + 2) r_g)
  set hierBudget := hierBudgetP (35 * ell + 2) (P.a_hier + 1)
  set hierWidth := hierWidthP ell (35 * ell + 2) r_g cAux
  set quality := qualityP (35 * ell + 2) r_g
  set overlap := levelCountP (35 * ell + 2)
  set unit := (d_cut + 1) *
    (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  set reps := P.a_hier * ell + 15 * ell + 2
  set fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  set eFl := P.A_setup * (d_cut + 1) * ell
  set smallSum := ell + unit + kappaBits + W_0 + 1
  set ratioEps := 2 * x.1.U / x.1.eps + 1
  set cEps := Nat.clog 2 ratioEps
  set sqrtS := min (4 * ratioEps + 2) (2 ^ ((cEps + 1) / 2))
  set tapeSlice := P.C1 * (reps + 1) * (x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) *
    (x.1.p * x.1.degree) * (sqrtS + 1) * smallSum ^ P.e1 + 1
  set totalTape := (steps + 2) * tapeSlice
  set big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + h.subR + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000
  set cBig1 := Nat.clog 2 big1
  set eM := (P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig1 + 40) + 10
  set big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + h.subR + bs.1 + x.1.m + x.1.n + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000
  set cBig2 := Nat.clog 2 big2
  set L1 := (P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig2 + 40) + 20
  set L2_raw := (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits +
    hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20
  set L2 := if L1 ≤ L2_raw then L2_raw else L1
  -- Show field equalities for `out` and `w`
  have hout_sm1 : out.1.1 = (ell, unit, kappaBits, W_0) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_sm2 : out.1.2.1 = (reps, fuel, hierBudget, r_g) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]
  have hout_sm3 : out.1.2.2.1 = (quality, overlap, b_eval, W_eval) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_sm4 : out.1.2.2.2 = (steps, tps, tapeSlice, 8 * x.1.hi * tps) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_ex : out.2.1 = (ell, unit, kappaBits, eM, hierWidth, eFl, b_eval) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_L1 : out.2.2.1.1 = L1 := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_L2 : out.2.2.2.1.1 = L2 := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_capOut : out.2.2.2.2.1 = powNatSq256 (h.subR + 2) := by
    dsimp only [out, highScheduleFn]; rw [hdrv]
  have hout_totTape : out.2.2.2.2.2 = totalTape := by
    dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  -- Abstract `out` to an opaque free variable so neither elaborator nor kernel ever unfolds `highScheduleFn` under `2 ^ ·`
  suffices hmain : ∀ (o : SchedOut),
      o = highScheduleFn P inp →
      o.1.1 = (ell, unit, kappaBits, W_0) →
      o.1.2.1 = (reps, fuel, hierBudget, r_g) →
      o.1.2.2.1 = (quality, overlap, b_eval, W_eval) →
      o.1.2.2.2 = (steps, tps, tapeSlice, 8 * x.1.hi * tps) →
      o.2.1 = (ell, unit, kappaBits, eM, hierWidth, eFl, b_eval) →
      o.2.2.1.1 = L1 →
      o.2.2.2.1.1 = L2 →
      o.2.2.2.2.1 = powNatSq256 (h.subR + 2) →
      o.2.2.2.2.2 = totalTape →
      HighSchedValid P x xsLen from
    hmain out rfl hout_sm1 hout_sm2 hout_sm3 hout_sm4 hout_ex hout_L1 hout_L2 hout_capOut hout_totTape
  clear hout_sm1 hout_sm2 hout_sm3 hout_sm4 hout_ex hout_L1 hout_L2 hout_capOut hout_totTape w out
  intro out hout_eq hout_sm1 hout_sm2 hout_sm3 hout_sm4 hout_ex hout_L1 hout_L2 hout_capOut hout_totTape
  set w := schedWideSeeds out
  -- Project all 16 fields of `w := schedWideSeeds out` via `schedWideSeeds_fields out` (zero `whnf` on `out`)
  obtain ⟨hf_e, hf_u, hf_k, hf_wb, hf_B, hf_Z, hf_K, hf_r, hf_f, hf_mc, hf_hb, hf_hw, hf_hg,
      hf_fl, hf_q, hf_o⟩ := schedWideSeeds_fields out
  have hwe : w.ell = ell := by rw [show w = schedWideSeeds out from rfl, hf_e, hout_sm1]
  have hwu : w.unit = unit := by rw [show w = schedWideSeeds out from rfl, hf_u, hout_sm1]
  have hwk : w.kappaBits = kappaBits := by rw [show w = schedWideSeeds out from rfl, hf_k, hout_sm1]
  have hww : w.widthBase = W_0 := by rw [show w = schedWideSeeds out from rfl, hf_wb, hout_sm1]
  have hwB : w.B = 2 ^ ell := by rw [show w = schedWideSeeds out from rfl, hf_B, hout_ex]
  have hwZ : w.Z = 2 ^ unit := by rw [show w = schedWideSeeds out from rfl, hf_Z, hout_ex]
  have hwK : w.kappaPow = 2 ^ kappaBits := by rw [show w = schedWideSeeds out from rfl, hf_K, hout_ex]
  have hwr : w.reps = reps := by rw [show w = schedWideSeeds out from rfl, hf_r, hout_sm2]
  have hwf : w.fuel = fuel := by rw [show w = schedWideSeeds out from rfl, hf_f, hout_sm2]
  have hwmc : w.metricCap = 2 ^ eM := by rw [show w = schedWideSeeds out from rfl, hf_mc, hout_ex]
  have hwhb : w.hierBudget = hierBudget := by rw [show w = schedWideSeeds out from rfl, hf_hb, hout_sm2]
  have hwhw : w.hierWidthPow = 2 ^ hierWidth := by rw [show w = schedWideSeeds out from rfl, hf_hw, hout_ex]
  have hwhg : w.hierGameExp = r_g := by rw [show w = schedWideSeeds out from rfl, hf_hg, hout_sm2]
  have hwfl : w.floorScale = 2 ^ eFl := by rw [show w = schedWideSeeds out from rfl, hf_fl, hout_ex]
  have hwq : w.quality = quality := by rw [show w = schedWideSeeds out from rfl, hf_q, hout_sm3]
  have hwo : w.overlap = overlap := by rw [show w = schedWideSeeds out from rfl, hf_o, hout_sm3]
  -- Key inequalities for `SeedsValid`, `W_ext`, `b_eval`, `W_eval`
  have hW0_eq : W_0 = max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext := by
    dsimp only [W_0, cU]; rw [Nat.max_def]
  have hWext_max : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) =
      max (8 * x.1.hi) (2 * x.1.U) := by
    rw [Nat.max_def]
  have hWext_bound : max (8 * x.1.hi) (2 * x.1.U) * tps + x.1.p * x.1.p + 2 ≤ 2 ^ W_ext := by
    dsimp only [W_ext]; rw [hWext_max]
    exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hWext_pp : x.1.p * x.1.p + 2 ≤ 2 ^ W_ext := by omega
  have hWext_p : x.1.p ≤ 2 ^ W_ext := by
    have : x.1.p ≤ x.1.p * x.1.p := Nat.le_mul_self _
    omega
  have hWext_r : max (8 * x.1.hi) (2 * x.1.U) * 2 ^ highBisectSteps x.1 ≤ 2 ^ W_ext := by
    rw [← htps_eq]; omega
  have hκ_nat : 65536 * bs.1 ^ 5 * x.1.p ^ 2 ≤ 2 ^ kappaBits := by
    dsimp only [kappaBits, cQ, cP]
    have h65 : (65536 : ℕ) = 2 ^ 16 := by decide
    have hq5 : bs.1 ^ 5 ≤ 2 ^ (5 * Nat.clog 2 (bs.1 + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)) 5
    have hp2 : x.1.p ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (x.1.p + 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)) 2
    calc 65536 * bs.1 ^ 5 * x.1.p ^ 2
        ≤ 2 ^ 16 * 2 ^ (5 * Nat.clog 2 (bs.1 + 1)) * 2 ^ (2 * Nat.clog 2 (x.1.p + 1)) := by
          rw [h65]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hq5) hp2
      _ = 2 ^ (16 + 5 * Nat.clog 2 (bs.1 + 1) + 2 * Nat.clog 2 (x.1.p + 1)) := by
          rw [pow_add, pow_add]
  have hκ_real :
      65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2 ≤
        (2 : ℝ) ^ kappaBits := by
    rw [← hQ_eq]; exact_mod_cast hκ_nat
  have hcutSize : BlockFlow.Ipm.Driver.cutSize (h.subR : ℝ) = 2 ^ (35 * ell) := by
    unfold BlockFlow.Ipm.Driver.cutSize; rw [scaleBits_natCast]
  have hlogCut : logCount (2 ^ (35 * ell)) = 35 * ell + 2 := logCount_two_pow (35 * ell)
  have hSeeds : SeedsValid P.a_hier P.A_setup P.C_w h.subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      w.widthBase w := by
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwe, scaleBits_natCast]
    · rw [hwB, hwe]
    · rw [hwk]; exact hκ_real
    · rw [hwK, hwk]
    · rw [hwe, hwk, hww, hwu]
    · rw [hwZ, hwu]
    · rw [hwhb, hcutSize]
      change hierBudgetP (35 * ell + 2) (P.a_hier + 1) = _
      rw [← hlogCut, hierBudgetP_eq]
    · rw [hwhw, hwe]
      change 2 ^ hierWidthP ell (35 * ell + 2) r_g (Nat.clog 2 (auxIterRatioP B35 (35 * ell + 2) r_g)) = _
      rw [hB35_eq, hierWidthP_eq]
    · rw [hwhg]
    · rw [hwfl, hwe]
    · rw [hwq]; unfold BlockFlow.Ipm.Driver.cutQuality; rw [hcutSize]
      have : quality = qualityBound (2 ^ (35 * ell)) r_g := by
        dsimp only [quality]; rw [← hlogCut, qualityP_eq]
      rw [this]
    · rw [hwo]; unfold BlockFlow.Ipm.Driver.cutOverlap; rw [hcutSize]
      dsimp only [overlap]; rw [← hlogCut, levelCountP_eq]
    · rw [hwr, hwe]
    · rw [hwf, hwe]
  have hhw_ge := hierWidthP_ge_terms ell r_g cAux
  change r_g ≤ hierWidth ∧ 256 * ell + 512 < hierWidth at hhw_ge
  clear_value hierWidth hierBudget quality overlap
  have hb_ge1 : kappaBits + 6 ≤ b_eval := by dsimp only [b_eval]; split_ifs <;> omega
  have hb_ge2 : cK + 1 ≤ b_eval := by dsimp only [b_eval]; split_ifs <;> omega
  have hbe_pos : 1 ≤ b_eval := by omega
  have hWe_ge_W0 : W_0 ≤ W_eval := by dsimp only [W_eval]; split_ifs <;> omega
  have hWe_ge_wl : wLoad ≤ W_eval := by dsimp only [W_eval]; split_ifs <;> omega
  have hWe_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval := by
    rw [hwB]
    have hm_le : x.1.m + 1 ≤ 2 ^ cM := Nat.le_pow_clog (by decide) _
    have hU_le : x.1.U ≤ 2 ^ cU := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    have hU4 : x.1.U ^ 4 ≤ 2 ^ (4 * cU) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hU_le 4
    have hiD_le : interiorDenom x.1 ≤ 2 ^ cInt := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    have hsU_le : highSubU x.1 ≤ 2 ^ cSubU := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    have hB120 : (2 ^ ell) ^ 120 = 2 ^ (120 * ell) := by rw [← pow_mul, mul_comm]
    calc 2 * (x.1.m + 1) * x.1.U ^ 2 * (interiorDenom x.1 * (highSubU x.1 * (2 ^ ell) ^ 120) * x.1.U ^ 2)
        = (2 ^ ell) ^ 120 * 2 * (x.1.m + 1) * x.1.U ^ 4 * interiorDenom x.1 * highSubU x.1 := by ring
      _ ≤ 2 ^ (120 * ell) * 2 ^ 1 * 2 ^ cM * 2 ^ (4 * cU) * 2 ^ cInt * 2 ^ cSubU := by
          rw [hB120, pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ hm_le) hU4) hiD_le) hsU_le
      _ = 2 ^ (120 * ell + 1 + cM + 4 * cU + cInt + cSubU) := by
          simp only [pow_add]
      _ ≤ 2 ^ W_eval := Nat.pow_le_pow_right (by decide) (by dsimp only [wLoad] at hWe_ge_wl; omega)
  have hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ) := by
    have hsc : Precision.scale b_eval = 2 ^ b_eval := rfl
    rw [hsc, Nat.cast_pow, Nat.cast_ofNat]
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    calc 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (5 : ℕ) * (2 : ℝ) ^ kappaBits := by
          rw [← h32]; exact mul_le_mul_of_nonneg_left hκ_real (by norm_num)
      _ = (2 : ℝ) ^ (kappaBits + 5) := by rw [← pow_add, Nat.add_comm]
      _ ≤ (2 : ℝ) ^ b_eval := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hb_K : 64 * x.1.K ≤ Precision.scale b_eval := by
    change 64 * x.1.K ≤ 2 ^ b_eval
    calc 64 * x.1.K ≤ 64 * x.1.K + 1 := Nat.le_succ _
      _ ≤ 2 ^ cK := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ b_eval := Nat.pow_le_pow_right (by decide) (by omega)
  -- `big1 ≤ big2`
  have hbig2_eq_b1 : big2 = big1 + xsLen + x.1.m + x.1.n :=
    sum13_ext baseLen totalTape hierBudget quality overlap fuel reps tps h.subR bs.1
      (8 * x.1.hi * tps) (2 * x.1.U * tps) xsLen x.1.m x.1.n
  have hbig1_le_big2 : big1 ≤ big2 := by rw [hbig2_eq_b1]; omega
  obtain ⟨hbaseLen_b1, htotTape_b1, hhierB_b1, hqual_b1, hov_b1, hfuel_b1, hreps_b1, htps_b1,
      hsubR_Q_1000_b1, h8hi_b1, h2U_b1, hbase_tot_b1⟩ :=
    sum13_le (s := big1) baseLen totalTape hierBudget quality overlap fuel reps tps h.subR bs.1
      (8 * x.1.hi * tps) (2 * x.1.U * tps) rfl
  have hbase_xs_b2 : baseLen + xsLen + 100 ≤ big2 := by
    rw [hbig2_eq_b1]
    have h1 : baseLen + 100 ≤ big1 := by omega
    omega
  have hbase_mn_b2 : baseLen + x.1.m + x.1.n + 100 ≤ big2 := by
    rw [hbig2_eq_b1]
    have h1 : baseLen + 100 ≤ big1 := by omega
    omega
  have hxs_b2 : xsLen ≤ big2 := by rw [hbig2_eq_b1]; omega
  have hm_b2 : x.1.m ≤ big2 := by rw [hbig2_eq_b1]; omega
  have hn_b2 : x.1.n ≤ big2 := by rw [hbig2_eq_b1]; omega
  have hcBig1_le : cBig1 ≤ cBig2 := Nat.clog_mono_right 2 hbig1_le_big2
  have hL1_le_L2 : L1 ≤ L2 := by
    dsimp only [L2]; split_ifs with h
    · exact h
    · exact le_rfl
  have heM_ge : ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 50 ≤ eM := by
    dsimp only [eM]
    have h1 := Nat.le_mul_of_pos_left
      (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40)
      (Nat.succ_pos P.e1)
    have h0 : ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 50 ≤
        (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40) + 10 := by
      have : ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40 ≤
          Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40 := by
        have h : ∀ a b : ℕ, b ≤ a + b := fun a b => Nat.le_add_left b a
        simpa only [Nat.add_assoc] using h (Nat.clog 2 (P.C1 + 1))
          (ell + (unit + (kappaBits + (hierWidth + (eFl + (b_eval + (4 * cBig1 + 40)))))))
      exact Nat.add_le_add_right this 10
    exact h0.trans (Nat.add_le_add_right h1 10)
  have hL1_ge : eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 60 ≤ L1 := by
    dsimp only [L1]
    have h1 := Nat.le_mul_of_pos_left
      (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40)
      (Nat.succ_pos P.d1_ex)
    have h0 : eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 60 ≤
        (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20 := by
      have : eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40 ≤
          Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40 := by
        have h : ∀ a b : ℕ, b ≤ a + b := fun a b => Nat.le_add_left b a
        simpa only [Nat.add_assoc] using h (Nat.clog 2 (P.C1_ex + 1))
          (eM + (ell + (unit + (kappaBits + (hierWidth + (eFl + (b_eval + (4 * cBig2 + 40))))))))
      exact Nat.add_le_add_right this 20
    exact h0.trans (Nat.add_le_add_right h1 20)
  have hL2_ge : L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 60 ≤ L2 := by
    have hraw : L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 60 ≤ L2_raw := by
      dsimp only [L2_raw]
      have h1 := Nat.le_mul_of_pos_left
        (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40)
        (Nat.succ_pos P.d2_ex)
      have h0 : L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 60 ≤
          (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20 := by
        have : L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40 ≤
            Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40 := by
          have h : ∀ a b : ℕ, b ≤ a + b := fun a b => Nat.le_add_left b a
          simpa only [Nat.add_assoc] using h (Nat.clog 2 (P.C2_ex + 1))
            (L1 + (eM + (ell + (unit + (kappaBits + (hierWidth + (eFl + (b_eval + (4 * cBig2 + 40)))))))))
        exact Nat.add_le_add_right this 20
      exact h0.trans (Nat.add_le_add_right h1 20)
    have hle : L2_raw ≤ L2 := by
      dsimp only [L2]; split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge h
    exact hraw.trans hle
  -- Power bounds for `baseScale`, `W_eval`, `capOut`, `big1`, `big2`
  have hbig1_le_pow : big1 ≤ 2 ^ cBig1 := Nat.le_pow_clog (by decide) big1
  have hbig2_le_pow : big2 ≤ 2 ^ cBig2 := Nat.le_pow_clog (by decide) big2
  have hbaseScale_le : w.baseScale ≤ 2 ^ (ell + unit + kappaBits + hierWidth + eFl + cBig1 + 4) := by
    set E := ell + unit + kappaBits + hierWidth + eFl + cBig1
    obtain ⟨hE1, hE2, hE3, hE4, hE5, hE6⟩ := le_of_sum6 ell unit kappaBits hierWidth eFl cBig1
    have hpow : ∀ k ≤ E, 2 ^ k ≤ 2 ^ E := fun k hk => Nat.pow_le_pow_right (by decide) hk
    have hwB' : w.B ≤ 2 ^ E := by rw [hwB]; exact hpow ell hE1
    have hwZ' : w.Z ≤ 2 ^ E := by rw [hwZ]; exact hpow unit hE2
    have hwK' : w.kappaPow ≤ 2 ^ E := by rw [hwK]; exact hpow kappaBits hE3
    have hwfl' : w.floorScale ≤ 2 ^ E := by rw [hwfl]; exact hpow eFl hE5
    have hwhw' : w.hierWidthPow ≤ 2 ^ E := by rw [hwhw]; exact hpow hierWidth hE4
    have hwhg' : w.hierGameExp ≤ 2 ^ E := by
      rw [hwhg]; exact (hhw_ge.1.trans (Nat.le_of_lt Nat.lt_two_pow_self)).trans (hpow hierWidth hE4)
    have hrest : w.hierBudget + w.quality + w.overlap + w.fuel + w.reps + 2 ≤ 2 ^ E := by
      have h1 : w.hierBudget + w.quality + w.overlap + w.fuel + w.reps + 2 ≤ big1 := by
        rw [hwhb, hwq, hwo, hwf, hwr]
        have hbig1_eq : big1 = (hierBudget + quality + overlap + fuel + reps + 2) +
            (baseLen + totalTape + tps + h.subR + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 998) := by
          dsimp only [big1]; ring
        rw [hbig1_eq]; exact Nat.le_add_right _ _
      exact (h1.trans hbig1_le_pow).trans (hpow cBig1 hE6)
    have hwss' : w.smallSum ≤ 2 ^ E := by
      unfold WideSeeds.smallSum
      rw [hwe, hwu, hwk, hww]
      have hu_ge : ell + kappaBits + W_0 + 1 ≤ unit :=
        le_mul_add_tail d_cut (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1)) ell kappaBits W_0
      have hell1 : 1 ≤ ell :=
        le_trans (by decide : 1 ≤ Nat.clog 2 2)
          (Nat.clog_mono_right 2 (le_trans (by decide : 2 ≤ 4) hR4))
      have hE12 : ell + unit ≤ E := le_sum6_12 ell unit kappaBits hierWidth eFl cBig1
      exact smallSum_le_pow hell1 hu_ge hE12
    exact baseScale_le_pow4 w hwss' hwB' hwZ' hwK' hwfl' hwhw' hwhg' hrest
  have htotTape_def : totalTape = (steps + 2) * tapeSlice := rfl
  have htape_le_tot : tapeSlice ≤ totalTape := Nat.le_mul_of_pos_left tapeSlice (Nat.succ_pos _)
  have hsubR_b2 : h.subR ≤ big2 := (by omega : h.subR ≤ h.subR + bs.1 + 1000).trans (hsubR_Q_1000_b1.trans hbig1_le_big2)
  have h1000_b2 : 1000 ≤ big2 := (by omega : 1000 ≤ h.subR + bs.1 + 1000).trans (hsubR_Q_1000_b1.trans hbig1_le_big2)
  have h8hi_b2 : 8 * x.1.hi * tps ≤ big2 := h8hi_b1.trans hbig1_le_big2
  have h2U_b2 : 2 * x.1.U * tps ≤ big2 := h2U_b1.trans hbig1_le_big2
  clear_value big1 big2 unit reps fuel tapeSlice totalTape
  have hWeval_le_pow : W_eval ≤ 2 ^ (ell + 2 * cBig2 + 10) := by
    have hU_le : x.1.U ≤ h.subR := by
      have : x.1.U ≤ highSubU x.1 := by
        unfold highSubU
        have hpos := highScaleMult_pos x.1
        exact Nat.le_mul_of_pos_left x.1.U (by omega)
      have : 2 * highSubU x.1 ≤ h.subR := by
        change 2 * highSubU x.1 ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
          2 * x.1.p * x.1.degree + 2 * x.1.size
        rw [ParsedHigh.subU_ofHighData]; omega
      omega
    have hcU_le : cU ≤ cBig2 := Nat.clog_mono_right 2 (by omega)
    have hcM_le : cM ≤ cBig2 := Nat.clog_mono_right 2 (by omega)
    have hcSubU_le : cSubU ≤ cBig2 := by
      have : highSubU x.1 ≤ h.subR := by
        change highSubU x.1 ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
          2 * x.1.p * x.1.degree + 2 * x.1.size
        rw [ParsedHigh.subU_ofHighData]; omega
      exact Nat.clog_mono_right 2 (by omega)
    have hcInt_le : cInt ≤ 2 * cBig2 + 7 := by
      have hsU : highSubU x.1 ≤ big2 := by
        have : highSubU x.1 ≤ h.subR := by
          change highSubU x.1 ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
            2 * x.1.p * x.1.degree + 2 * x.1.size
          rw [ParsedHigh.subU_ofHighData]; omega
        omega
      have hU2 : x.1.U ≤ big2 := by omega
      have hprod : interiorDenom x.1 + 1 ≤ 65 * big2 * big2 := by
        unfold interiorDenom
        have hb1 : 1 ≤ big2 := by omega
        have h1 : 64 * highSubU x.1 * x.1.U ≤ 64 * big2 * big2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 64 hsU) hU2
        have h2 : 1 ≤ big2 * big2 := Nat.mul_pos hb1 hb1
        have h3 : 65 * big2 * big2 = 64 * big2 * big2 + big2 * big2 := by ring
        omega
      have h65 : 65 * big2 * big2 ≤ 2 ^ (2 * cBig2 + 7) := by
        have h1 : big2 * big2 ≤ 2 ^ (2 * cBig2) := by
          rw [two_mul, pow_add]; exact Nat.mul_le_mul hbig2_le_pow hbig2_le_pow
        rw [pow_add, mul_assoc]
        calc 65 * (big2 * big2) ≤ 2 ^ 7 * 2 ^ (2 * cBig2) :=
              Nat.mul_le_mul (by decide) h1
          _ = 2 ^ (2 * cBig2) * 2 ^ 7 := Nat.mul_comm _ _
      exact Nat.clog_le_of_le_pow (hprod.trans h65)
    have hWext_le : W_ext ≤ 2 * cBig2 + 4 := by
      have hp_le : x.1.p ≤ h.subR := by
        have hpd : x.1.p ≤ 2 * x.1.p * x.1.degree := by
          calc x.1.p ≤ 2 * x.1.p := by omega
            _ ≤ 2 * x.1.p * x.1.degree := Nat.le_mul_of_pos_right _ hd1
        change x.1.p ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
          2 * x.1.p * x.1.degree + 2 * x.1.size
        omega
      have harg : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
          x.1.p * x.1.p + 2 ≤ 2 * big2 * big2 := by
        have h1 : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps ≤ big2 := by
          split_ifs <;> omega
        have h2 : x.1.p * x.1.p ≤ big2 * big2 := Nat.mul_le_mul (by omega) (by omega)
        have hb1 : 2 ≤ big2 := by omega
        have hbb : big2 + 2 ≤ big2 * big2 := by
          have h2b : 2 * big2 ≤ big2 * big2 := Nat.mul_le_mul_right big2 hb1
          calc big2 + 2 ≤ big2 + big2 := Nat.add_le_add_left hb1 big2
            _ = 2 * big2 := (two_mul big2).symm
            _ ≤ big2 * big2 := h2b
        have h2bb : 2 * big2 * big2 = big2 * big2 + big2 * big2 := by ring
        rw [h2bb]
        have hre : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps + x.1.p * x.1.p + 2 =
            ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps + 2) + x.1.p * x.1.p := by
          omega
        rw [hre]
        exact Nat.add_le_add ((Nat.add_le_add_right h1 2).trans hbb) h2
      have h2b : 2 * big2 * big2 ≤ 2 ^ (2 * cBig2 + 1) := by
        have h1 : big2 * big2 ≤ 2 ^ cBig2 * 2 ^ cBig2 := Nat.mul_le_mul hbig2_le_pow hbig2_le_pow
        have h2 : 2 ^ cBig2 * 2 ^ cBig2 = 2 ^ (2 * cBig2) := by rw [← pow_add, two_mul]
        calc 2 * big2 * big2 = (big2 * big2) * 2 := by ring
          _ ≤ 2 ^ (2 * cBig2) * 2 := Nat.mul_le_mul_right 2 (h2 ▸ h1)
          _ = 2 ^ (2 * cBig2 + 1) := (pow_succ 2 (2 * cBig2)).symm
      have hcl : Nat.clog 2 _ ≤ 2 * cBig2 + 1 := Nat.clog_le_of_le_pow (harg.trans h2b)
      dsimp only [W_ext]; omega
    have hW_eval_lin : W_eval ≤ 120 * ell + 8 * cBig2 + 16 := by
      dsimp only [W_eval, W_0, wLoad]; split_ifs <;> omega
    have hell_pow : 120 * ell ≤ 2 ^ (ell + 7) := by
      have : ell ≤ 2 ^ ell := Nat.le_of_lt Nat.lt_two_pow_self
      rw [pow_add]; calc 120 * ell ≤ 128 * 2 ^ ell := by omega
        _ = 2 ^ ell * 2 ^ 7 := by ring
    have hc_pow : 8 * cBig2 + 16 ≤ 2 ^ (2 * cBig2 + 5) := by
      have : 2 * cBig2 + 1 ≤ 2 ^ (2 * cBig2 + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      rw [show 2 * cBig2 + 5 = (2 * cBig2 + 1) + 4 by omega, pow_add]
      have : 16 * (2 * cBig2 + 1) ≤ 2 ^ (2 * cBig2 + 1) * 16 := by omega
      have h16 : (16 : ℕ) = 2 ^ 4 := by decide
      rw [← h16]; omega
    have h1 : 2 ^ (ell + 7) ≤ 2 ^ (ell + 2 * cBig2 + 9) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (2 * cBig2 + 5) ≤ 2 ^ (ell + 2 * cBig2 + 9) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show ell + 2 * cBig2 + 10 = (ell + 2 * cBig2 + 9) + 1 by omega, pow_succ, mul_two]
    omega
  -- Pre-extract opaque component `< L1` / `< L2` bounds so later proofs never call `omega` on `L1`/`L2`
  obtain ⟨heM_lt_L1, hell_lt_L1, hunit_lt_L1, hkap_lt_L1, hhw_lt_L1, heFl_lt_L1, hbe_lt_L1,
      hcB2_lt_L1, h2cB2_lt_L1, hWe_lt_L1⟩ := lt_of_le_sum8 hL1_ge
  have hL2_cap : 256 * ell + 256 < L2 :=
    lt_trans (Nat.lt_trans (by omega) hhw_ge.2) (lt_of_lt_of_le hhw_lt_L1 hL1_le_L2)
  have hsubRQ_b2 : h.subR + bs.1 + 2 ≤ big2 := (Nat.le_trans (by omega) hsubR_Q_1000_b1).trans hbig1_le_big2
  have hreps_b2 : reps ≤ big2 := hreps_b1.trans hbig1_le_big2
  have hfuel_b2 : fuel ≤ big2 := hfuel_b1.trans hbig1_le_big2
  have hhierB_b2 : hierBudget ≤ big2 := hhierB_b1.trans hbig1_le_big2
  have hqual_b2 : quality ≤ big2 := hqual_b1.trans hbig1_le_big2
  have hov_b2 : overlap ≤ big2 := hov_b1.trans hbig1_le_big2
  have htps_b2 : tps ≤ big2 := htps_b1.trans hbig1_le_big2
  have h8hi_b2' : 8 * x.1.hi * tps ≤ big2 := h8hi_b2
  have htotTape_b2 : totalTape ≤ big2 := htotTape_b1.trans hbig1_le_big2
  have hrg_lt_L1 : r_g < L1 := lt_of_le_of_lt hhw_ge.1 hhw_lt_L1
  -- Assemble all 21 fields of `HighSchedValid`
  have hinp_eq : highScheduleFn P (schedInOf h bs baseLen xsLen) = out := hout_eq.symm
  refine ⟨?_, ?_, ?_, ⟨W_ext, ?_, hWext_p, hWext_pp, hWext_r⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hinp_eq]; exact hSeeds
  · dsimp only; rw [hinp_eq]; rw [hout_sm4]; exact hsteps_eq
  · dsimp only; rw [hinp_eq]; rw [hout_sm4]; exact htps_eq
  · rw [hinp_eq]; rw [show (schedWideSeeds out).widthBase = out.1.1.2.2.2 from hf_wb, hout_sm1]; exact hW0_eq
  · dsimp only; rw [hinp_eq]; rw [hout_sm3]; exact hbe_pos
  · dsimp only; rw [hinp_eq]; rw [show (schedWideSeeds out).widthBase = out.1.1.2.2.2 from hf_wb, hout_sm1, hout_sm3]; exact hWe_ge_W0
  · dsimp only; rw [hinp_eq]; rw [hout_sm3]; exact hWe_load
  · dsimp only; rw [hinp_eq]; rw [hout_sm3]; exact hb_κ
  · dsimp only; rw [hinp_eq]; rw [hout_sm3]; exact hb_K
  · dsimp only; rw [hinp_eq]
    rw [hout_totTape, htotTape_def, hout_sm4]; exact congrArg (fun z => (z + 2) * tapeSlice) hsteps_eq
  · dsimp only; rw [hinp_eq]; rw [hout_sm4, htps_eq]
  · dsimp only; rw [hinp_eq]; exact hout_capOut
  · dsimp only; rw [hinp_eq]; rw [hout_L1, hout_L2]; exact hL1_le_L2
  · dsimp only; rw [hinp_eq]
    rw [hout_ex, hout_L1]
    exact ⟨hell_lt_L1, hunit_lt_L1, hkap_lt_L1, heM_lt_L1, hhw_lt_L1, heFl_lt_L1, hbe_lt_L1⟩
  · dsimp only; rw [hinp_eq]
    rw [hout_capOut, hout_L2, powNatSq256_eq]
    have hR2 : h.subR + 2 ≤ 2 ^ (ell + 1) := by
      have h1 : h.subR ≤ 2 ^ ell := Nat.le_pow_clog (by decide) h.subR
      have h2 : 2 ≤ 2 ^ ell := by
        have : 1 ≤ ell := by
          have h1 : Nat.clog 2 2 ≤ Nat.clog 2 h.subR := Nat.clog_mono_right 2 (by omega)
          have h2 : Nat.clog 2 2 = 1 := by decide
          omega
        exact (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) this)
      rw [pow_succ, mul_two]; omega
    calc (h.subR + 2) ^ 256 ≤ (2 ^ (ell + 1)) ^ 256 := Nat.pow_le_pow_left hR2 256
      _ = 2 ^ (256 * ell + 256) := by rw [← pow_mul]; ring_nf
      _ < 2 ^ L2 := Nat.pow_lt_pow_right (by decide) hL2_cap
  · dsimp only; rw [hinp_eq]
    intro v hv
    rw [hout_L1]
    have hbw := basePair_words_le x v hv
    have h1 : (h.subR + bs.1 + 2) ^ 2 ≤ big2 ^ 2 := Nat.pow_le_pow_left hsubRQ_b2 2
    have h2 : big2 ^ 2 ≤ 2 ^ (2 * cBig2) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hbig2_le_pow 2
    exact (hbw.trans (h1.trans h2)).trans_lt (Nat.pow_lt_pow_right (by decide) h2cB2_lt_L1)
  · dsimp only; rw [hinp_eq]
    intro v hv
    rw [hout_L1]
    have hlist : schedSeedWords1 out =
        [ell, unit, kappaBits, W_0, 0, 0, 0, reps, fuel, 0,
         hierBudget, 0, r_g, 0, quality, overlap, b_eval, 0, W_eval,
         steps, tps, tapeSlice] := by
      unfold schedSeedWords1; dsimp only; rw [hout_sm1, hout_sm2, hout_sm3, hout_sm4]
    rw [hlist] at hv
    have hlt_of_big2 : ∀ z : ℕ, z ≤ big2 → z < 2 ^ L1 := fun z hz =>
      (hz.trans hbig2_le_pow).trans_lt (Nat.pow_lt_pow_right (by decide) hcB2_lt_L1)
    have hlt_of_L1 : ∀ z : ℕ, z < L1 → z < 2 ^ L1 := fun z hz =>
      lt_trans hz Nat.lt_two_pow_self
    have hsteps_le : steps ≤ big2 := by
      have : steps ≤ 2 ^ steps := Nat.le_of_lt Nat.lt_two_pow_self
      rw [hsteps_eq, ← htps_eq] at this
      exact this.trans htps_b2
    have htape_le : tapeSlice ≤ big2 := htape_le_tot.trans htotTape_b2
    exact mem_list22 (P := fun z => z < 2 ^ L1) hv
      (hlt_of_L1 _ hell_lt_L1)
      (hlt_of_L1 _ hunit_lt_L1)
      (hlt_of_L1 _ hkap_lt_L1)
      ((hWe_ge_W0.trans hWeval_le_pow).trans_lt (Nat.pow_lt_pow_right (by decide) hWe_lt_L1))
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hreps_b2) (hlt_of_big2 _ hfuel_b2) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hhierB_b2) (Nat.pow_pos (by decide))
      (hlt_of_L1 _ hrg_lt_L1) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hqual_b2) (hlt_of_big2 _ hov_b2)
      (hlt_of_L1 _ hbe_lt_L1) (Nat.pow_pos (by decide))
      (hWeval_le_pow.trans_lt (Nat.pow_lt_pow_right (by decide) hWe_lt_L1))
      (hlt_of_big2 _ hsteps_le) (hlt_of_big2 _ htps_b2) (hlt_of_big2 _ htape_le)
  · dsimp only; rw [hinp_eq]
    intro a_num b_num ha hb v hv
    rw [hout_L2]
    have hlist : schedSeedWords2 out a_num b_num =
        [ell, unit, kappaBits, W_0, 0, 0, 0, reps, fuel, 0,
         hierBudget, 0, r_g, 0, quality, overlap, b_eval, 0, W_eval,
         tps, a_num, b_num] := by
      unfold schedSeedWords2; dsimp only; rw [hout_sm1, hout_sm2, hout_sm3, hout_sm4]
    rw [hlist] at hv
    have ha' : a_num ≤ big2 := by
      have : out.1.2.2.2.2.2.2 = 8 * x.1.hi * tps := by rw [hout_sm4]
      rw [this] at ha; exact ha.trans h8hi_b2
    have hb' : b_num ≤ big2 := by
      have : out.1.2.2.2.2.2.2 = 8 * x.1.hi * tps := by rw [hout_sm4]
      rw [this] at hb; exact hb.trans h8hi_b2
    have hlt_of_big2 : ∀ z : ℕ, z ≤ big2 → z < 2 ^ L2 := fun z hz =>
      (hz.trans hbig2_le_pow).trans_lt
        (Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le hcB2_lt_L1 hL1_le_L2))
    have hlt_of_L1' : ∀ z : ℕ, z < L1 → z < 2 ^ L2 := fun z hz =>
      lt_trans (lt_of_lt_of_le hz hL1_le_L2) Nat.lt_two_pow_self
    exact mem_list22 (P := fun z => z < 2 ^ L2) hv
      (hlt_of_L1' _ hell_lt_L1) (hlt_of_L1' _ hunit_lt_L1) (hlt_of_L1' _ hkap_lt_L1)
      ((hWe_ge_W0.trans hWeval_le_pow).trans_lt
        (Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le hWe_lt_L1 hL1_le_L2)))
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hreps_b2) (hlt_of_big2 _ hfuel_b2) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hhierB_b2) (Nat.pow_pos (by decide))
      (hlt_of_L1' _ hrg_lt_L1) (Nat.pow_pos (by decide))
      (hlt_of_big2 _ hqual_b2) (hlt_of_big2 _ hov_b2)
      (hlt_of_L1' _ hbe_lt_L1) (Nat.pow_pos (by decide))
      (hWeval_le_pow.trans_lt
        (Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le hWe_lt_L1 hL1_le_L2)))
      (hlt_of_big2 _ htps_b2) (hlt_of_big2 _ ha') (hlt_of_big2 _ hb')
  · -- `metricCap_ge`
    dsimp only; rw [hinp_eq]
    intro r_num r_den hrn hrd xs_slice hxsl hxsb
    have hts : out.1.2.2.2.2.2.1 = tapeSlice := by rw [hout_sm4]
    rw [hts] at hxsl
    rw [hwmc]
    have hrn' : r_num ≤ big1 := by rw [← htps_eq] at hrn; exact hrn.trans h8hi_b1
    have hrd' : r_den ≤ big1 := by rw [← htps_eq] at hrd; exact hrd.trans h2U_b1
    have hsubRQ_b1 : h.subR + bs.1 + 2 ≤ big1 := (by omega : h.subR + bs.1 + 2 ≤ h.subR + bs.1 + 1000).trans hsubR_Q_1000_b1
    have htape_b1 : tapeSlice ≤ big1 := htape_le_tot.trans htotTape_b1
    have hone_b1 : 1 ≤ big1 := (by decide : 1 ≤ 1000).trans ((Nat.le_add_left 1000 _).trans hsubR_Q_1000_b1)
    have hwords : ∀ v ∈ Code.encode (Value := ℕ) (h.toSubCore, ((bs, (x.1.p, r_num, r_den)) : ClipStore), xs_slice),
        v ≤ big1 ^ 2 := by
      intro v hv
      change v ∈ Code.encode (Value := ℕ) h.toSubCore ++
        ((Code.encode (Value := ℕ) bs ++ [x.1.p, r_num, r_den]) ++
          (xs_slice.length :: xs_slice.flatMap (fun u : ℕ => [u]))) at hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.flatMap_singleton'] at hv
      have hsq : big1 ≤ big1 ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
      rcases hv with hv1 | (hv2 | hv3) | (rfl | hv4)
      · exact (subCore_words_le x v hv1).trans (Nat.pow_le_pow_left hsubRQ_b1 2)
      · have hv_pair : v ∈ Code.encode (Value := ℕ) (h, bs) := by
          change v ∈ Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs
          exact List.mem_append_right _ hv2
        exact (basePair_words_le x v hv_pair).trans (Nat.pow_le_pow_left hsubRQ_b1 2)
      · rcases hv3 with rfl | rfl | rfl
        · have hp_le : x.1.p ≤ h.subR := by
            have hpd : x.1.p ≤ 2 * x.1.p * x.1.degree :=
              (by omega : x.1.p ≤ 2 * x.1.p).trans (Nat.le_mul_of_pos_right _ hd1)
            change x.1.p ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
              2 * x.1.p * x.1.degree + 2 * x.1.size
            omega
          exact (hp_le.trans ((by omega : h.subR ≤ h.subR + bs.1 + 2).trans hsubRQ_b1)).trans hsq
        · exact hrn'.trans hsq
        · exact hrd'.trans hsq
      · exact (hxsl.trans htape_b1).trans hsq
      · exact ((hxsb v hv4).trans hone_b1).trans hsq
    have hlen : (Code.encode (Value := ℕ) (h.toSubCore, ((bs, (x.1.p, r_num, r_den)) : ClipStore), xs_slice)).length ≤
        3 * big1 := by
      have hlen_split : (Code.encode (Value := ℕ) (h.toSubCore, ((bs, (x.1.p, r_num, r_den)) : ClipStore), xs_slice)).length =
          (Code.encode (Value := ℕ) h.toSubCore).length +
          ((Code.encode (Value := ℕ) ((bs, (x.1.p, r_num, r_den)) : ClipStore)).length +
            (Code.encode (Value := ℕ) xs_slice).length) := by
        change (Code.encode (Value := ℕ) h.toSubCore ++
          (Code.encode (Value := ℕ) ((bs, (x.1.p, r_num, r_den)) : ClipStore) ++
            Code.encode (Value := ℕ) xs_slice)).length = _
        simp only [List.length_append]
      rw [hlen_split]
      have h1 : (Code.encode (Value := ℕ) h.toSubCore).length ≤ baseLen :=
        code_encode_length_subCore_le_base x
      have h2 : (Code.encode (Value := ℕ) ((bs, (x.1.p, r_num, r_den)) : ClipStore)).length ≤ baseLen + 3 :=
        code_encode_length_clipStore_le_base x r_num r_den
      have h3 := code_encode_length_nat_list xs_slice
      have hxs_b1 : xs_slice.length + 1 ≤ big1 := by
        have : xs_slice.length + 1 ≤ tapeSlice + 1 := Nat.add_le_add_right hxsl 1
        have h100 : totalTape + 1 ≤ big1 := (by omega : totalTape + 1 ≤ baseLen + totalTape + 100).trans hbase_tot_b1
        have htp : tapeSlice ≤ totalTape := htape_le_tot
        omega
      have hbl_b1 : baseLen + 3 ≤ big1 := (by omega : baseLen + 3 ≤ baseLen + totalTape + 100).trans hbase_tot_b1
      have hsum3 : (Code.encode (Value := ℕ) h.toSubCore).length +
          ((Code.encode (Value := ℕ) ((bs, (x.1.p, r_num, r_den)) : ClipStore)).length +
            (Code.encode (Value := ℕ) xs_slice).length) ≤ baseLen + (baseLen + 3) + (xs_slice.length + 1) := by
        omega
      have hbl1 : baseLen ≤ big1 := hbaseLen_b1
      have htot3 : baseLen + (baseLen + 3) + (xs_slice.length + 1) ≤ 3 * big1 := by
        have : 3 * big1 = big1 + big1 + big1 := by ring
        rw [this]; exact Nat.add_le_add (Nat.add_le_add hbl1 hbl_b1) hxs_b1
      exact hsum3.trans htot3
    have hmet : inputMetric (h.toSubCore, ((bs, (x.1.p, r_num, r_den)) : ClipStore), xs_slice) ≤
        2 ^ (2 * cBig1 + 2) := by
      have h1 := inputMetric_le_of_bound _ hwords
      have h2 : 3 * big1 + big1 ^ 2 ≤ 4 * big1 ^ 2 := by
        have hsq : big1 ≤ big1 ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
        have : 3 * big1 ≤ 3 * big1 ^ 2 := Nat.mul_le_mul_left 3 hsq
        have : 4 * big1 ^ 2 = 3 * big1 ^ 2 + big1 ^ 2 := by ring
        rw [this]; exact Nat.add_le_add_right ‹3 * big1 ≤ 3 * big1 ^ 2› _
      have h3 : 4 * big1 ^ 2 ≤ 2 ^ (2 * cBig1 + 2) := by
        have hb2 : big1 ^ 2 ≤ 2 ^ (2 * cBig1) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hbig1_le_pow 2
        rw [pow_add]; calc 4 * big1 ^ 2 ≤ 4 * 2 ^ (2 * cBig1) := Nat.mul_le_mul_left 4 hb2
          _ = 2 ^ (2 * cBig1) * 2 ^ 2 := Nat.mul_comm _ _
      exact (h1.trans (Nat.add_le_add_right hlen _)).trans (h2.trans h3)
    set E := ell + unit + kappaBits + hierWidth + eFl + 2 * cBig1 + 5
    obtain ⟨hE_c1, hE_bs, hE_pred⟩ := le_of_sum6_E ell unit kappaBits hierWidth eFl cBig1
    have hsum : inputMetric (h.toSubCore, ((bs, (x.1.p, r_num, r_den)) : ClipStore), xs_slice) +
        w.baseScale ≤ 2 ^ E := by
      have h1 : 2 ^ (2 * cBig1 + 2) ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) hE_c1
      have h2 : 2 ^ (ell + unit + kappaBits + hierWidth + eFl + cBig1 + 4) ≤ 2 ^ (E - 1) :=
        Nat.pow_le_pow_right (by decide) hE_bs
      have h3 : 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ E := by
        rw [← two_mul, ← pow_succ', hE_pred]
      exact sum_add_le_of_le2 (hmet.trans h1) (hbaseScale_le.trans h2) h3
    have hC1 : P.C1 ≤ 2 ^ Nat.clog 2 (P.C1 + 1) :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    calc P.C1 * (inputMetric _ + w.baseScale) ^ P.e1
        ≤ 2 ^ Nat.clog 2 (P.C1 + 1) * (2 ^ E) ^ P.e1 :=
          Nat.mul_le_mul hC1 (Nat.pow_le_pow_left hsum P.e1)
      _ = 2 ^ (Nat.clog 2 (P.C1 + 1) + E * P.e1) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ eM := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp only [eM, E]
          have hle := add_mul_le_succ_mul (Nat.clog 2 (P.C1 + 1))
            (ell + unit + kappaBits + hierWidth + eFl + 2 * cBig1 + 5) P.e1
            (ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40)
            (le_of_sum6_eM ell unit kappaBits hierWidth eFl b_eval cBig1)
          have hassoc : Nat.clog 2 (P.C1 + 1) + (ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40) =
              Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig1 + 40 := by
            simp only [Nat.add_assoc]
          rw [hassoc] at hle
          exact hle.trans (Nat.le_add_right _ 10)
  · -- `L1_metric`
    dsimp only; rw [hinp_eq]
    intro xs hxsl hxsb
    rw [hout_L1]
    set M := eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 2 * cBig2 + 12
    obtain ⟨hM_eM, hM_ell, hM_unit, hM_kap, hM_hw, hM_eFl, hM_be, hM_cB2, hM_2cB2, hM_We,
        hM_cB2p1, hM_pred⟩ :=
      le_of_sum8_pred eM ell unit kappaBits hierWidth eFl b_eval cBig2
    have hwords : ∀ v ∈ Code.encode (Value := ℕ)
        (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
          (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs),
        v ≤ 2 ^ (M - 1) := by
      intro v hv
      have henc : Code.encode (Value := ℕ)
          (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
            (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs) =
          Code.encode (Value := ℕ) (h, bs) ++
          [w.ell, w.unit, w.kappaBits, w.widthBase, w.B, w.Z, w.kappaPow, w.reps, w.fuel,
           w.metricCap, w.hierBudget, w.hierWidthPow, w.hierGameExp, w.floorScale, w.quality,
           w.overlap, b_eval, Precision.scale b_eval, W_eval, steps, tps, tapeSlice] ++
          (xs.length :: xs) := by
        rw [hout_sm3, hout_sm4]
        change (Code.encode (Value := ℕ) h ++
          (Code.encode (Value := ℕ) bs ++
            (((([w.ell] ++ ([w.unit] ++ ([w.kappaBits] ++ [w.widthBase]))) ++
               (([w.B] ++ ([w.Z] ++ [w.kappaPow])) ++
                (([w.reps] ++ ([w.fuel] ++ [w.metricCap])) ++
                 (([w.hierBudget] ++ ([w.hierWidthPow] ++ [w.hierGameExp])) ++
                  ([w.floorScale] ++ ([w.quality] ++ [w.overlap])))))) ++
              (([b_eval] ++ ([Precision.scale b_eval] ++ [W_eval])) ++
               ([steps] ++ ([tps] ++ [tapeSlice])))) ++
             (xs.length :: xs.flatMap (fun u : ℕ => [u]))))) = _
        change _ = (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs) ++ _ ++ _
        simp only [List.flatMap_singleton', List.append_assoc, List.cons_append, List.nil_append]
      rw [henc] at hv
      have hpow : ∀ k ≤ M - 1, 2 ^ k ≤ 2 ^ (M - 1) := fun k hk => Nat.pow_le_pow_right (by decide) hk
      have hle_b2 : ∀ z ≤ big2, z ≤ 2 ^ (M - 1) := fun z hz =>
        (hz.trans hbig2_le_pow).trans (hpow cBig2 hM_cB2)
      rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · have h1 := basePair_words_le x v hv1
          have h2 : (h.subR + bs.1 + 2) ^ 2 ≤ big2 ^ 2 := Nat.pow_le_pow_left hsubRQ_b2 2
          have h3 : big2 ^ 2 ≤ 2 ^ (2 * cBig2) := by
            rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hbig2_le_pow 2
          exact (h1.trans (h2.trans h3)).trans (hpow (2 * cBig2) hM_2cB2)
        · exact mem_list22 (P := fun z => z ≤ 2 ^ (M - 1)) hv2
            (hwe.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow ell hM_ell)))
            (hwu.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow unit hM_unit)))
            (hwk.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow kappaBits hM_kap)))
            ((hww.le.trans hWe_ge_W0).trans (hWeval_le_pow.trans (hpow (ell + 2 * cBig2 + 10) hM_We)))
            (hwB.le.trans (hpow ell hM_ell))
            (hwZ.le.trans (hpow unit hM_unit))
            (hwK.le.trans (hpow kappaBits hM_kap))
            (hle_b2 _ (hwr.le.trans hreps_b2))
            (hle_b2 _ (hwf.le.trans hfuel_b2))
            (hwmc.le.trans (hpow eM hM_eM))
            (hle_b2 _ (hwhb.le.trans hhierB_b2))
            (hwhw.le.trans (hpow hierWidth hM_hw))
            ((hwhg.le.trans hhw_ge.1).trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow hierWidth hM_hw)))
            (hwfl.le.trans (hpow eFl hM_eFl))
            (hle_b2 _ (hwq.le.trans hqual_b2))
            (hle_b2 _ (hwo.le.trans hov_b2))
            ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow b_eval hM_be))
            (hpow b_eval hM_be)
            (hWeval_le_pow.trans (hpow (ell + 2 * cBig2 + 10) hM_We))
            (hle_b2 _ (by
              have : steps ≤ 2 ^ steps := Nat.le_of_lt Nat.lt_two_pow_self
              rw [hsteps_eq, ← htps_eq] at this; exact this.trans htps_b2))
            (hle_b2 _ htps_b2)
            (hle_b2 _ (htape_le_tot.trans htotTape_b2))
      · rcases List.mem_cons.mp hv3 with rfl | hv3'
        · exact hle_b2 _ (hxsl.trans (max_le hxs_b2 (by rw [hout_totTape]; exact htotTape_b2)))
        · exact hle_b2 _ ((hxsb v hv3').trans (Nat.le_trans (by decide : 1 ≤ 1000)
            ((Nat.le_add_left 1000 _).trans (hsubR_Q_1000_b1.trans hbig1_le_big2))))
    have hlen : (Code.encode (Value := ℕ)
        (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
          (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs)).length ≤ big2 := by
      have henc : (Code.encode (Value := ℕ)
          (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
            (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs)).length =
          baseLen + 23 + xs.length := by
        have hlen_c : (Code.encode (Value := ℕ)
            (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
              (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs)).length =
            (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
            (22 + (Code.encode (Value := ℕ) xs).length)) := by
          rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
          simp only [Code.encode, List.length_append, List.length_cons, List.length_nil]
        rw [hlen_c, code_encode_length_nat_list]
        change (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
          (22 + (1 + xs.length))) = (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs).length +
          23 + xs.length
        rw [List.length_append]; omega
      rw [henc]
      rw [hout_totTape] at hxsl
      rcases le_total xsLen totalTape with hxt | htx
      · rw [max_eq_right hxt] at hxsl
        exact ((by omega : baseLen + 23 + xs.length ≤ baseLen + totalTape + 100).trans hbase_tot_b1).trans hbig1_le_big2
      · rw [max_eq_left htx] at hxsl
        exact (by omega : baseLen + 23 + xs.length ≤ baseLen + xsLen + 100).trans hbase_xs_b2
    set inp1 := (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
        (out.1.2.2.2.1, out.1.2.2.2.2.1, out.1.2.2.2.2.2.1)), xs)
    have hmet : inputMetric inp1 + 2 ≤ 2 ^ M := by
      have h1 := inputMetric_le_of_bound inp1 hwords
      have h2 : big2 + 2 ≤ 2 ^ (M - 1) := by
        have h2b : 2 ≤ 2 ^ cBig2 :=
          (by decide : 2 ≤ 1000).trans
            (((Nat.le_add_left 1000 _).trans (hsubR_Q_1000_b1.trans hbig1_le_big2)).trans hbig2_le_pow)
        have : big2 + 2 ≤ 2 ^ (cBig2 + 1) := by
          rw [pow_succ, mul_two]; exact Nat.add_le_add hbig2_le_pow h2b
        exact this.trans (Nat.pow_le_pow_right (by decide) hM_cB2p1)
      have h3 : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
        rw [← two_mul, ← pow_succ', hM_pred]
      have hlen2 : (Code.encode (Value := ℕ) inp1).length + 2 ≤ 2 ^ (M - 1) :=
        (Nat.add_le_add_right hlen 2).trans h2
      have hgoal : inputMetric inp1 + 2 ≤ (Code.encode (Value := ℕ) inp1).length + 2 + 2 ^ (M - 1) := by
        have := h1; omega
      exact hgoal.trans (sum_add_le_of_le2 hlen2 le_rfl h3.symm)
    have hC1 : P.C1_ex ≤ 2 ^ Nat.clog 2 (P.C1_ex + 1) :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    calc P.C1_ex * (inputMetric _ + 2) ^ P.d1_ex
        ≤ 2 ^ Nat.clog 2 (P.C1_ex + 1) * (2 ^ M) ^ P.d1_ex :=
          Nat.mul_le_mul hC1 (Nat.pow_le_pow_left hmet P.d1_ex)
      _ = 2 ^ (Nat.clog 2 (P.C1_ex + 1) + M * P.d1_ex) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ L1 := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp only [L1, M]
          have hle := add_mul_le_succ_mul (Nat.clog 2 (P.C1_ex + 1))
            (eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 2 * cBig2 + 12) P.d1_ex
            (eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40)
            (by rw [Nat.add_assoc _ (2 * cBig2) 12, Nat.add_assoc _ (4 * cBig2) 40]
                exact Nat.add_le_add_left (le_two_mul_of_le le_rfl) _)
          have hassoc : Nat.clog 2 (P.C1_ex + 1) +
              (eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40) =
              Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth + eFl +
                b_eval + 4 * cBig2 + 40 := by simp only [Nat.add_assoc]
          rw [hassoc] at hle
          exact hle.trans (Nat.le_add_right _ 20)
  · -- `L2_metric`
    dsimp only; rw [hinp_eq]
    intro a_num b_num ha hb candA candB hA1 hA2 hB1 hB2 hAw1 hAw2 hBw1 hBw2
    rw [hout_L2]
    have hL1eq : out.2.2.1.1 = L1 := hout_L1
    rw [hL1eq] at hAw1 hAw2 hBw1 hBw2
    set M := L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 2 * cBig2 + 12
    obtain ⟨hM_L1, hM_eM, hM_ell, hM_unit, hM_kap, hM_hw, hM_eFl, hM_be, hM_cB2, hM_2cB2, hM_We,
        hM_cB2p3, hM_pred⟩ :=
      le_of_sum9_pred L1 eM ell unit kappaBits hierWidth eFl b_eval cBig2
    have hwords : ∀ v ∈ Code.encode (Value := ℕ)
        ((h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
          out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In),
        v ≤ 2 ^ (M - 1) := by
      intro v hv
      have henc : Code.encode (Value := ℕ)
          ((h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
            out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In) =
          Code.encode (Value := ℕ) (h, bs) ++
          [w.ell, w.unit, w.kappaBits, w.widthBase, w.B, w.Z, w.kappaPow, w.reps, w.fuel,
           w.metricCap, w.hierBudget, w.hierWidthPow, w.hierGameExp, w.floorScale, w.quality,
           w.overlap, b_eval, Precision.scale b_eval, W_eval, tps, a_num, b_num] ++
          (Code.encode (Value := ℕ) candA.1 ++ Code.encode (Value := ℕ) candA.2 ++
           Code.encode (Value := ℕ) candB.1 ++ Code.encode (Value := ℕ) candB.2) := by
        rw [hout_sm3, hout_sm4]
        change (Code.encode (Value := ℕ) h ++
          (Code.encode (Value := ℕ) bs ++
            (((([w.ell] ++ ([w.unit] ++ ([w.kappaBits] ++ [w.widthBase]))) ++
               (([w.B] ++ ([w.Z] ++ [w.kappaPow])) ++
                (([w.reps] ++ ([w.fuel] ++ [w.metricCap])) ++
                 (([w.hierBudget] ++ ([w.hierWidthPow] ++ [w.hierGameExp])) ++
                  ([w.floorScale] ++ ([w.quality] ++ [w.overlap])))))) ++
              (([b_eval] ++ ([Precision.scale b_eval] ++ [W_eval])) ++ [tps])) ++
             (([a_num] ++ [b_num]) ++
              ((Code.encode (Value := ℕ) candA.1 ++ Code.encode (Value := ℕ) candA.2) ++
               (Code.encode (Value := ℕ) candB.1 ++ Code.encode (Value := ℕ) candB.2)))))) = _
        change _ = (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs) ++ _ ++ _
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [henc] at hv
      have hpow : ∀ k ≤ M - 1, 2 ^ k ≤ 2 ^ (M - 1) := fun k hk => Nat.pow_le_pow_right (by decide) hk
      have hle_b2 : ∀ z ≤ big2, z ≤ 2 ^ (M - 1) := fun z hz =>
        (hz.trans hbig2_le_pow).trans (hpow cBig2 hM_cB2)
      have ha' : a_num ≤ big2 := by
        have : out.1.2.2.2.2.2.2 = 8 * x.1.hi * tps := by rw [hout_sm4]
        rw [this] at ha; exact ha.trans h8hi_b2
      have hb' : b_num ≤ big2 := by
        have : out.1.2.2.2.2.2.2 = 8 * x.1.hi * tps := by rw [hout_sm4]
        rw [this] at hb; exact hb.trans h8hi_b2
      have hparts_le : ∀ (ps : List FixedGrid.Parts), ps.length ≤ big2 →
          (∀ q ∈ ps, q.1 < 2 ^ L1 ∧ q.2 < 2 ^ L1) →
          ∀ u ∈ Code.encode (Value := ℕ) ps, u ≤ 2 ^ (M - 1) := by
        intro ps hlen_ps hw_ps u hu
        change u ∈ ps.length :: ps.flatMap (Code.encode (Value := ℕ)) at hu
        simp only [List.mem_cons, List.mem_flatMap] at hu
        rcases hu with rfl | ⟨q, hq, huq⟩
        · exact hle_b2 _ hlen_ps
        · rcases q with ⟨q1, q2⟩
          change u ∈ [q1, q2] at huq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at huq
          have hqL := hw_ps (q1, q2) hq
          rcases huq with rfl | rfl
          · exact hqL.1.le.trans (hpow L1 hM_L1)
          · exact hqL.2.le.trans (hpow L1 hM_L1)
      rcases List.mem_append.mp hv with hv12 | hcs
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · have h1 := basePair_words_le x v hv1
          have h2 : (h.subR + bs.1 + 2) ^ 2 ≤ big2 ^ 2 := Nat.pow_le_pow_left hsubRQ_b2 2
          have h3 : big2 ^ 2 ≤ 2 ^ (2 * cBig2) := by
            rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hbig2_le_pow 2
          exact (h1.trans (h2.trans h3)).trans (hpow (2 * cBig2) hM_2cB2)
        · exact mem_list22 (P := fun z => z ≤ 2 ^ (M - 1)) hv2
            (hwe.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow ell hM_ell)))
            (hwu.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow unit hM_unit)))
            (hwk.le.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow kappaBits hM_kap)))
            ((hww.le.trans hWe_ge_W0).trans (hWeval_le_pow.trans (hpow (ell + 2 * cBig2 + 10) hM_We)))
            (hwB.le.trans (hpow ell hM_ell))
            (hwZ.le.trans (hpow unit hM_unit))
            (hwK.le.trans (hpow kappaBits hM_kap))
            (hle_b2 _ (hwr.le.trans hreps_b2))
            (hle_b2 _ (hwf.le.trans hfuel_b2))
            (hwmc.le.trans (hpow eM hM_eM))
            (hle_b2 _ (hwhb.le.trans hhierB_b2))
            (hwhw.le.trans (hpow hierWidth hM_hw))
            ((hwhg.le.trans hhw_ge.1).trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow hierWidth hM_hw)))
            (hwfl.le.trans (hpow eFl hM_eFl))
            (hle_b2 _ (hwq.le.trans hqual_b2))
            (hle_b2 _ (hwo.le.trans hov_b2))
            ((Nat.le_of_lt Nat.lt_two_pow_self).trans (hpow b_eval hM_be))
            (hpow b_eval hM_be)
            (hWeval_le_pow.trans (hpow (ell + 2 * cBig2 + 10) hM_We))
            (hle_b2 _ htps_b2)
            (hle_b2 _ ha')
            (hle_b2 _ hb')
      · simp only [List.mem_append] at hcs
        rcases hcs with ((hc1 | hc2) | hc3) | hc4
        · exact hparts_le candA.1 (hA1.trans hm_b2) hAw1 v hc1
        · exact hparts_le candA.2 (hA2.trans hn_b2) hAw2 v hc2
        · exact hparts_le candB.1 (hB1.trans hm_b2) hBw1 v hc3
        · exact hparts_le candB.2 (hB2.trans hn_b2) hBw2 v hc4
    have hlen : (Code.encode (Value := ℕ)
        ((h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
          out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In)).length ≤ 5 * big2 := by
      have henc : (Code.encode (Value := ℕ)
          ((h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
            out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In)).length =
          baseLen + 26 + 2 * (candA.1.length + candA.2.length + candB.1.length + candB.2.length) := by
        have hlen_c : (Code.encode (Value := ℕ)
            ((h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
              out.1.2.2.2.2.1), (a_num, b_num), candA, candB) : HighStage2In)).length =
            (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
            (20 + (2 + ((Code.encode (Value := ℕ) candA.1).length + (Code.encode (Value := ℕ) candA.2).length +
              ((Code.encode (Value := ℕ) candB.1).length + (Code.encode (Value := ℕ) candB.2).length))))) := by
          rcases w with ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩⟩
          simp only [Code.encode, List.length_append, List.length_cons, List.length_nil]
        rw [hlen_c, code_encode_length_parts_list, code_encode_length_parts_list,
          code_encode_length_parts_list, code_encode_length_parts_list]
        change (Code.encode (Value := ℕ) h).length + ((Code.encode (Value := ℕ) bs).length +
          (20 + (2 + ((1 + 2 * candA.1.length) + (1 + 2 * candA.2.length) +
            ((1 + 2 * candB.1.length) + (1 + 2 * candB.2.length)))))) =
          (Code.encode (Value := ℕ) h ++ Code.encode (Value := ℕ) bs).length + 26 +
            2 * (candA.1.length + candA.2.length + candB.1.length + candB.2.length)
        rw [List.length_append]; omega
      rw [henc]
      have h1 : baseLen + 26 ≤ big2 := (show baseLen + 26 ≤ baseLen + xsLen + 100 by omega).trans hbase_xs_b2
      have h2 : candA.1.length + candA.2.length + candB.1.length + candB.2.length ≤ 2 * (x.1.m + x.1.n) := by omega
      have h3 : 2 * (x.1.m + x.1.n) ≤ 2 * big2 := by
        have : x.1.m + x.1.n ≤ big2 := (show x.1.m + x.1.n ≤ baseLen + x.1.m + x.1.n + 100 by omega).trans hbase_mn_b2
        omega
      omega
    set inp2 : HighStage2In :=
      (h, bs, (w, (out.1.2.2.1.2.2.1, Precision.scale out.1.2.2.1.2.2.1, out.1.2.2.1.2.2.2),
        out.1.2.2.2.2.1), (a_num, b_num), candA, candB)
    have hmet : inputMetric inp2 + 2 ≤ 2 ^ M := by
      have h1 := inputMetric_le_of_bound inp2 hwords
      have h2 : 5 * big2 + 2 ≤ 2 ^ (M - 1) := by
        have h2b : 2 ≤ 2 ^ cBig2 :=
          (by decide : 2 ≤ 1000).trans
            (((Nat.le_add_left 1000 _).trans (hsubR_Q_1000_b1.trans hbig1_le_big2)).trans hbig2_le_pow)
        have : 5 * big2 + 2 ≤ 2 ^ (cBig2 + 3) := by
          rw [pow_add]
          have h8 : 2 ^ 3 = 8 := by decide
          rw [h8]
          have h5 : 5 * big2 ≤ 5 * 2 ^ cBig2 := Nat.mul_le_mul_left 5 hbig2_le_pow
          omega
        exact this.trans (Nat.pow_le_pow_right (by decide) hM_cB2p3)
      have h3 : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
        rw [← two_mul, ← pow_succ', hM_pred]
      have hlen2 : (Code.encode (Value := ℕ) inp2).length + 2 ≤ 2 ^ (M - 1) :=
        (Nat.add_le_add_right hlen 2).trans h2
      have hgoal : inputMetric inp2 + 2 ≤ (Code.encode (Value := ℕ) inp2).length + 2 + 2 ^ (M - 1) := by
        have := h1; omega
      exact hgoal.trans (sum_add_le_of_le2 hlen2 le_rfl h3.symm)
    have hC2 : P.C2_ex ≤ 2 ^ Nat.clog 2 (P.C2_ex + 1) :=
      (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    calc P.C2_ex * (inputMetric _ + 2) ^ P.d2_ex
        ≤ 2 ^ Nat.clog 2 (P.C2_ex + 1) * (2 ^ M) ^ P.d2_ex :=
          Nat.mul_le_mul hC2 (Nat.pow_le_pow_left hmet P.d2_ex)
      _ = 2 ^ (Nat.clog 2 (P.C2_ex + 1) + M * P.d2_ex) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ L2 := by
          apply Nat.pow_le_pow_right (by decide)
          have hraw : Nat.clog 2 (P.C2_ex + 1) + M * P.d2_ex ≤ L2_raw := by
            dsimp only [L2_raw, M]
            have hle := add_mul_le_succ_mul (Nat.clog 2 (P.C2_ex + 1))
              (L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 2 * cBig2 + 12) P.d2_ex
              (L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40)
              (by rw [Nat.add_assoc _ (2 * cBig2) 12, Nat.add_assoc _ (4 * cBig2) 40]
                  exact Nat.add_le_add_left (le_two_mul_of_le le_rfl) _)
            have hassoc : Nat.clog 2 (P.C2_ex + 1) +
                (L1 + eM + ell + unit + kappaBits + hierWidth + eFl + b_eval + 4 * cBig2 + 40) =
                Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits + hierWidth + eFl +
                  b_eval + 4 * cBig2 + 40 := by simp only [Nat.add_assoc]
            rw [hassoc] at hle
            exact hle.trans (Nat.le_add_right _ 20)
          have hle : L2_raw ≤ L2 := by
            dsimp only [L2]; split_ifs with h
            · exact le_rfl
            · exact le_of_not_ge h
          exact hraw.trans hle

/-! ## 3. Clock (`T1`, `T2`), query-work, and tape-slice domination -/

theorem highSchedule_query_tape_clocks (P : ScheduleParams)
    (C1_raw C2_raw K1_raw K2_raw : ℕ)
    (hAclip : 1 ≤ P.A_clip)
    (hC1_ge : max 100 (8 * C1_raw) ≤ P.C1)
    (hC2_ge : max 200 (4 * C2_raw) ≤ P.C2)
    (hK1_ge : max 10 (2 * K1_raw) ≤ P.K1)
    (hK2_ge : max 10 (2 * K2_raw) ≤ P.K2)
    (he2_ge : 1 ≤ P.e2)
    (x : HighInput) (hm : 1 ≤ x.1.m) (xsLen : ℕ) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
    let out := highScheduleFn P (schedInOf h bs baseLen xsLen)
    let w := schedWideSeeds out
    let b_eval := out.1.2.2.1.2.2.1
    let W_eval := out.1.2.2.1.2.2.2
    let steps := highBisectSteps x.1
    let tapeSlice := out.1.2.2.2.2.2.1
    let T1 := out.2.2.1.2
    let T2 := out.2.2.2.1.2
    let tBase := x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1
    let T_q1 := P.A_clip * tBase * (2 * P.C1 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)
    let T_q2 := P.A_clip * tBase * (2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1)
    let T_eval := P.A_clip * tBase * (b_eval + W_eval + Nat.clog 2 (bs.1 + 1) + 1)
    let csOps := (P.C_sc + P.C_sm) * (bs.2.1.length + bs.2.2.length + 1)
    let k := blockArity x.1.block
    let B_R1 :=
      C1_raw * (w.reps + 1) *
        (csOps + (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T_q1) + x.1.K * (1 + T_q1) + 1) *
          (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) + 1) *
        w.smallSum ^ P.e1 +
      C1_raw * w.fuel * (tapeSlice + 1)
    let B_R2 :=
      C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
        w.smallSum ^ P.e2
    -- 1. Query work bounds
    (∀ W b, W ≤ C1_raw * w.smallSum → b ≤ C1_raw * w.smallSum →
      clipWork P.A_clip x.1.size k bs.1 x.1.p W b ≤ T_q1) ∧
    (∀ W b, W ≤ C2_raw * w.smallSum → b ≤ C2_raw * w.smallSum →
      clipWork P.A_clip x.1.size k bs.1 x.1.p W b ≤ T_q2) ∧
    (clipWork P.A_clip x.1.size k bs.1 x.1.p W_eval b_eval ≤ T_eval) ∧
    -- 2. Tape slice domination for any collapsed `I.n ≤ x.1.n`
    (∀ n_col ≤ x.1.n,
      C1_raw * (w.reps + 1) * (n_col + x.1.m * k + x.1.K + 1) *
        (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) *
        w.smallSum ^ P.e1 ≤ tapeSlice) ∧
    -- 3. Stage 1 clock dominates `K1_raw * (cost1_actual + 1)` and input tape room
    (K1_raw *
      ((steps + 2) * (B_R1 + B_R2 + 2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
        5 * tapeSlice + 25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 400) +
       20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 + 1) ≤ T1 ∧
     3 + 3 * (baseLen + 23 + xsLen) ≤ T1) ∧
    -- 4. Stage 2 clock dominates `K2_raw * (cost2_actual + 1)` and input tape room
    (K2_raw *
      (2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
        x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 +
       2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
       40 * x.1.m + 20 * x.1.n + 70 * x.1.J +
       2 * x.1.K * (T_eval + 10 * b_eval + 70) + 2 * (x.1.p + 1).log2 + 500 + 1) ≤ T2 ∧
     3 + 3 * (baseLen + 26 + 4 * x.1.m + 4 * x.1.n) ≤ T2) := by
  intro h bs baseLen out w b_eval W_eval steps tapeSlice T1 T2 tBase T_q1 T_q2 T_eval csOps k
    B_R1 B_R2
  have hdrv := schedDerived_ofHighData x baseLen xsLen
  have hU1 : 1 ≤ x.1.U := highData_U_pos x
  have hK1 : 1 ≤ x.1.K := highData_K_pos x hm
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hJm : x.1.J ≤ x.1.m := highData_J_le_m x
  have hsm_pos : 0 < highScaleMult x.1 := highScaleMult_pos x.1
  -- Exact ratio simplification: `highSubU / highSubEps = 2 * U / eps`
  have hdiv_eq : highSubU x.1 / highSubEps x.1 = 2 * x.1.U / x.1.eps := by
    unfold highSubU highSubEps
    rw [show 64 * highScaleMult x.1 * x.1.U = (32 * highScaleMult x.1) * (2 * x.1.U) by ring,
      show 32 * highScaleMult x.1 * x.1.eps = (32 * highScaleMult x.1) * x.1.eps by ring]
    exact Nat.mul_div_mul_left (2 * x.1.U) x.1.eps (by omega)
  set ratioEps := 2 * x.1.U / x.1.eps + 1
  set sqrtS := min (4 * ratioEps + 2) (2 ^ ((Nat.clog 2 ratioEps + 1) / 2))
  have hsqrt_le : Nat.sqrt (highSubU x.1 / highSubEps x.1) ≤ sqrtS := by
    rw [hdiv_eq]
    have hmin : sqrtS = 2 ^ ((Nat.clog 2 ratioEps + 1) / 2) :=
      min_eq_right (two_pow_half_clog_le ratioEps (Nat.le_add_left 1 _))
    rw [hmin]
    exact (Nat.sqrt_le_sqrt (Nat.le_succ _)).trans (sqrt_le_two_pow_half_clog ratioEps)
  have hclog_Q : Nat.clog 2 bs.1 ≤ Nat.clog 2 (bs.1 + 1) := Nat.clog_mono_right 2 (Nat.le_succ _)
  have hlog2_p : (x.1.p + 1).log2 ≤ Nat.clog 2 (x.1.p + 1) := log2_le_clog _
  -- Expose `w.smallSum`, `tapeSlice`, `T1`, `T2`
  have hw_ss : w.smallSum =
      out.1.1.1 + out.1.1.2.1 + out.1.1.2.2.1 + out.1.1.2.2.2 + 1 := rfl
  have hell_ge1 : 1 ≤ Nat.clog 2 h.subR := by
    have h4 : 4 ≤ h.subR := highData_subR_ge_four x
    have h1 : Nat.clog 2 2 ≤ Nat.clog 2 h.subR := Nat.clog_mono_right 2 (by omega)
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hw_fuel : 169 ≤ w.fuel := by
    change 169 ≤ out.1.2.1.2.1
    dsimp only [out, highScheduleFn]; rw [hdrv]; dsimp only
    have h1 : 169 ≤ 169 * Nat.clog 2 h.subR := Nat.le_mul_of_pos_right 169 hell_ge1
    change 169 ≤ _ + 169 * Nat.clog 2 h.subR + 1
    omega
  have hw_ss1 : 1 ≤ w.smallSum := by unfold WideSeeds.smallSum; omega
  have hsp2 : 1 ≤ w.smallSum ^ P.e2 := Nat.one_le_pow _ _ hw_ss1
  have hTeval_ge : Nat.clog 2 (x.1.p + 1) + 1 ≤ T_eval := by
    dsimp only [T_eval, tBase]
    have h1 : Nat.clog 2 (x.1.p + 1) + 1 ≤ tBase := by dsimp only [tBase]; omega
    have h2 : 1 ≤ b_eval + W_eval + Nat.clog 2 (bs.1 + 1) + 1 := by omega
    calc Nat.clog 2 (x.1.p + 1) + 1 ≤ 1 * tBase * 1 := by omega
      _ ≤ P.A_clip * tBase * (b_eval + W_eval + Nat.clog 2 (bs.1 + 1) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hAclip) h2
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro W b hW hb
    unfold clipWork
    have h2 : b + W + Nat.clog 2 bs.1 + 1 ≤ 2 * P.C1 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1 := by
      have : C1_raw ≤ P.C1 := by omega
      have hW' : W ≤ P.C1 * w.smallSum := hW.trans (Nat.mul_le_mul_right _ this)
      have hb' : b ≤ P.C1 * w.smallSum := hb.trans (Nat.mul_le_mul_right _ this)
      rw [mul_assoc, two_mul]; omega
    exact Nat.mul_le_mul_left _ h2
  · intro W b hW hb
    unfold clipWork
    have h2 : b + W + Nat.clog 2 bs.1 + 1 ≤ 2 * P.C2 * w.smallSum + Nat.clog 2 (bs.1 + 1) + 1 := by
      have : C2_raw ≤ P.C2 := by omega
      have hW' : W ≤ P.C2 * w.smallSum := hW.trans (Nat.mul_le_mul_right _ this)
      have hb' : b ≤ P.C2 * w.smallSum := hb.trans (Nat.mul_le_mul_right _ this)
      rw [mul_assoc, two_mul]; omega
    exact Nat.mul_le_mul_left _ h2
  · unfold clipWork
    exact Nat.mul_le_mul_left _ (by omega)
  · intro n_col hn_col
    have htape_eq : tapeSlice =
        P.C1 * (w.reps + 1) * (x.1.n + x.1.m * k + x.1.K + 1) *
          (x.1.p * x.1.degree) * (sqrtS + 1) * w.smallSum ^ P.e1 + 1 := by
      dsimp only [tapeSlice, out, w, schedWideSeeds, highScheduleFn]; rw [hdrv]; rfl
    rw [htape_eq]
    have h2C : 2 * C1_raw ≤ P.C1 := by omega
    calc C1_raw * (w.reps + 1) * (n_col + x.1.m * k + x.1.K + 1) *
            (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) *
            w.smallSum ^ P.e1
        = (2 * C1_raw) * (w.reps + 1) * (n_col + x.1.m * k + x.1.K + 1) *
            (x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) *
            w.smallSum ^ P.e1 := by ring
      _ ≤ P.C1 * (w.reps + 1) * (x.1.n + x.1.m * k + x.1.K + 1) *
            (x.1.p * x.1.degree) * (sqrtS + 1) * w.smallSum ^ P.e1 := by
          refine Nat.mul_le_mul_right _ ?_
          refine Nat.mul_le_mul ?_ (Nat.add_le_add_right hsqrt_le 1)
          refine Nat.mul_le_mul_right _ ?_
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2C) (by omega)
      _ ≤ _ := Nat.le_succ _
  · -- `T1` dominates `K1_raw * (cost1_actual + 1)`
    set B_R1_s :=
      P.C1 * (w.reps + 1) *
        (csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
          (x.1.p * x.1.degree) * (sqrtS + 1) + 1) * w.smallSum ^ P.e1 +
      P.C1 * w.fuel * (tapeSlice + 1) + 1
    set B_R2_s :=
      P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
        w.smallSum ^ P.e2 + 1
    set cost1_s :=
      (steps + 2) * (B_R1_s + B_R2_s + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
        2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 600) +
      6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200
    have hT1_eq : T1 = P.K1 * (cost1_s + baseLen + 23 + xsLen + 20) + 50 := by
      dsimp only [T1, cost1_s, B_R1_s, B_R2_s, csOps, T_q1, T_q2, T_eval, tBase,
        tapeSlice, b_eval, W_eval, steps, sqrtS, ratioEps, w, schedWideSeeds, out, highScheduleFn]
      rw [hdrv]; rfl
    have hBR1_le : B_R1 + 5 * tapeSlice ≤ B_R1_s := by
      have hk2 : k ^ 2 = k * k := pow_two k
      have hterm1 : C1_raw * (w.reps + 1) *
          (csOps + (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T_q1) + x.1.K * (1 + T_q1) + 1) *
            (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) + 1) *
          w.smallSum ^ P.e1 ≤
          P.C1 * (w.reps + 1) *
            (csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
              (x.1.p * x.1.degree) * (sqrtS + 1) + 1) * w.smallSum ^ P.e1 := by
        have h2C : 2 * C1_raw ≤ P.C1 := by omega
        have hinner : csOps + (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T_q1) + x.1.K * (1 + T_q1) + 1) *
            (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) + 1 ≤
            2 * (csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
              (x.1.p * x.1.degree) * (sqrtS + 1) + 1) := by
          rw [hk2]
          set A := x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1
          have hsq : A * (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) ≤
              2 * (A * (x.1.p * x.1.degree) * (sqrtS + 1)) := by
            rw [show A * (2 * x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1) =
              2 * (A * (x.1.p * x.1.degree) * (Nat.sqrt (highSubU x.1 / highSubEps x.1) + 1)) by ring]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsqrt_le 1))
          omega
        calc C1_raw * (w.reps + 1) * _ * w.smallSum ^ P.e1
            ≤ C1_raw * (w.reps + 1) * (2 * _) * w.smallSum ^ P.e1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hinner)
          _ = (2 * C1_raw) * (w.reps + 1) * _ * w.smallSum ^ P.e1 := by ring
          _ ≤ P.C1 * (w.reps + 1) * _ * w.smallSum ^ P.e1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2C))
      have hterm2 : C1_raw * w.fuel * (tapeSlice + 1) + 5 * tapeSlice ≤
          P.C1 * w.fuel * (tapeSlice + 1) := by
        have h1 : (C1_raw + 1) * w.fuel * (tapeSlice + 1) ≤ P.C1 * w.fuel * (tapeSlice + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have h5 : 5 * tapeSlice ≤ w.fuel * (tapeSlice + 1) :=
          Nat.mul_le_mul (by omega) (Nat.le_succ _)
        have hdist : (C1_raw + 1) * w.fuel * (tapeSlice + 1) =
            C1_raw * w.fuel * (tapeSlice + 1) + w.fuel * (tapeSlice + 1) := by ring
        omega
      dsimp only [B_R1, B_R1_s]; omega
    have hBR2_le : B_R2 + 35 * x.1.J + 20 * x.1.m + 20 * x.1.n ≤ B_R2_s := by
      have h1 : (C2_raw + 100) * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
          w.smallSum ^ P.e2 ≤ B_R2_s := by
        dsimp only [B_R2_s]
        have : C2_raw + 100 ≤ P.C2 := by omega
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)).trans (Nat.le_succ _)
      have h2 : 35 * x.1.J + 20 * x.1.m + 20 * x.1.n ≤
          100 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
            w.smallSum ^ P.e2 := by
        have : 35 * x.1.J + 20 * x.1.m + 20 * x.1.n ≤
            100 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ hsp2)
      have hdist : (C2_raw + 100) * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
          w.smallSum ^ P.e2 =
          B_R2 + 100 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
            w.smallSum ^ P.e2 := by dsimp only [B_R2]; ring
      omega
    have hcost1_le :
        (steps + 2) * (B_R1 + B_R2 + 2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
          5 * tapeSlice + 25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
          x.1.K * (T_eval + 10 * b_eval + 70) + 400) +
        20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 + 1 ≤
        2 * cost1_s := by
      have hinner :
          B_R1 + B_R2 + 2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
            5 * tapeSlice + 25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 400 ≤
          B_R1_s + B_R2_s + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
            2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 600 := by
        have hassoc : 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) =
            6 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) := by ring
        omega
      have hmul := Nat.mul_le_mul_left (steps + 2) hinner
      have htail : 20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 + 1 ≤
          cost1_s := by
        have hstep2 : 2 ≤ steps + 2 := by omega
        have hKTev : 2 * (x.1.p + 1).log2 ≤ 2 * (x.1.K * (T_eval + 10 * b_eval + 70)) := by
          have h1 : (x.1.p + 1).log2 ≤ T_eval + 10 * b_eval + 70 := by omega
          exact Nat.mul_le_mul_left 2 (h1.trans (Nat.le_mul_of_pos_left _ hK1))
        have hinner_ge : 20 * x.1.n + 35 * x.1.m + 25 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 600 ≤
            B_R1_s + B_R2_s + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
            2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 600 := by omega
        have h2in := Nat.mul_le_mul hstep2 hinner_ge
        dsimp only [cost1_s]; omega
      dsimp only [cost1_s] at htail ⊢; omega
    rw [hT1_eq]
    calc K1_raw * _ ≤ K1_raw * (2 * cost1_s) := Nat.mul_le_mul_left _ hcost1_le
      _ = (2 * K1_raw) * cost1_s := by ring
      _ ≤ P.K1 * (cost1_s + baseLen + 23 + xsLen + 20) + 50 := by
          have : 2 * K1_raw ≤ P.K1 := by omega
          exact (Nat.mul_le_mul this (by omega)).trans (Nat.le_add_right _ 50)
  · -- `3 + 3 * (baseLen + 23 + xsLen) ≤ T1`
    have hT1_ge : P.K1 * (baseLen + 23 + xsLen + 20) + 50 ≤ T1 := by
      dsimp only [T1, out, highScheduleFn]; rw [hdrv]; dsimp only
      refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 50
      change baseLen + 23 + xsLen + 20 ≤ _ + baseLen + 23 + xsLen + 20
      omega
    have hK1_3 : 3 ≤ P.K1 := by omega
    have h1 : 3 * (baseLen + 23 + xsLen + 20) ≤ P.K1 * (baseLen + 23 + xsLen + 20) :=
      Nat.mul_le_mul_right _ hK1_3
    omega
  · -- `T2` dominates `K2_raw * (cost2_actual + 1)`
    set cost2_s :=
      2 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
        w.smallSum ^ P.e2 +
      2 * (10 * x.1.m + 22 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 120) +
      2 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
      6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200
    have hT2_eq : T2 = P.K2 * (cost2_s + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 := by
      dsimp only [T2, cost2_s, T_q2, T_eval, tBase, b_eval, W_eval, w, schedWideSeeds,
        out, highScheduleFn]
      rw [hdrv]; rfl
    have hcost2_le :
        2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
          x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 +
        2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
        40 * x.1.m + 20 * x.1.n + 70 * x.1.J +
        2 * x.1.K * (T_eval + 10 * b_eval + 70) + 2 * (x.1.p + 1).log2 + 500 + 1 ≤
        2 * cost2_s := by
      have hterm1 :
          2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
            x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 +
          40 * x.1.m + 20 * x.1.n + 70 * x.1.J + 501 ≤
          4 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
            w.smallSum ^ P.e2 + 400 := by
        set S2 := x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1
        have hS2_ge : x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
            x.1.m + x.1.n + x.1.m + x.1.n + 1 ≤ 2 * S2 := by dsimp only [S2]; omega
        have h1 : 2 * C2_raw * (2 * S2) * w.smallSum ^ P.e2 = (4 * C2_raw) * S2 * w.smallSum ^ P.e2 := by
          ring
        have h4 : 2 * C2_raw * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) +
            x.1.m + x.1.n + x.1.m + x.1.n + 1) * w.smallSum ^ P.e2 ≤
            (4 * C2_raw) * S2 * w.smallSum ^ P.e2 := by
          rw [← h1]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS2_ge)
        have h200 : 40 * x.1.m + 20 * x.1.n + 70 * x.1.J + 101 ≤ 200 * S2 * w.smallSum ^ P.e2 := by
          have : 40 * x.1.m + 20 * x.1.n + 70 * x.1.J + 101 ≤ 200 * S2 := by dsimp only [S2]; omega
          exact this.trans (Nat.le_mul_of_pos_right _ hsp2)
        have h3 : 4 * C2_raw + 200 ≤ 4 * P.C2 := by omega
        have h5 : (4 * C2_raw + 200) * S2 * w.smallSum ^ P.e2 ≤ 4 * P.C2 * S2 * w.smallSum ^ P.e2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        have hdist : (4 * C2_raw + 200) * S2 * w.smallSum ^ P.e2 =
            4 * C2_raw * S2 * w.smallSum ^ P.e2 + 200 * S2 * w.smallSum ^ P.e2 := by ring
        omega
      have hKTev : 2 * (x.1.p + 1).log2 ≤ 2 * (x.1.K * (T_eval + 10 * b_eval + 70)) := by
        have h1 : (x.1.p + 1).log2 ≤ T_eval + 10 * b_eval + 70 := by omega
        exact Nat.mul_le_mul_left 2 (h1.trans (Nat.le_mul_of_pos_left _ hK1))
      have hdist_c2 : 2 * cost2_s =
          4 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
            w.smallSum ^ P.e2 +
          40 * x.1.m + 88 * x.1.J + 4 * (x.1.K * (T_eval + 10 * b_eval + 70)) + 480 +
          4 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) +
          12 * x.1.n + 12 * x.1.m + 12 * x.1.J + 12 * x.1.K + 12 + 400 := by
        dsimp only [cost2_s]; ring
      have ha2 : 2 * x.1.K * (T_eval + 10 * b_eval + 70) =
          2 * (x.1.K * (T_eval + 10 * b_eval + 70)) := by ring
      rw [hdist_c2, ha2]; omega
    rw [hT2_eq]
    calc K2_raw * _ ≤ K2_raw * (2 * cost2_s) := Nat.mul_le_mul_left _ hcost2_le
      _ = (2 * K2_raw) * cost2_s := by ring
      _ ≤ P.K2 * (cost2_s + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 := by
          have : 2 * K2_raw ≤ P.K2 := by omega
          exact (Nat.mul_le_mul this (by omega)).trans (Nat.le_add_right _ 50)
  · -- `3 + 3 * (baseLen + 26 + 4 * m + 4 * n) ≤ T2`
    have hT2_ge : P.K2 * (baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 ≤ T2 := by
      dsimp only [T2, out, highScheduleFn]; rw [hdrv]; dsimp only
      refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 50
      change baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20 ≤
        _ + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20
      omega
    have hK2_3 : 3 ≤ P.K2 := by omega
    have h1 : 3 * (baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) ≤
        P.K2 * (baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) := Nat.mul_le_mul_right _ hK2_3
    omega

/-! ## 4. Asymptotic polylog / near-linear bounds `highSchedule_asymp` -/

theorem highData_size_bounds (x : HighInput) :
    let d := x.1
    let k := blockArity d.block
    let sz := PublicInput.size x
    1 ≤ sz ∧
    d.n ≤ sz ∧ d.m ≤ sz ∧ d.J ≤ sz ∧ d.K ≤ sz ∧
    d.K * d.size ≤ sz ∧
    d.m * k ^ 2 * (k ^ 2 + d.size + k + Nat.clog 2 d.p + 1) * d.powerDegree * (Nat.sqrt (d.U / d.eps) + 1) ≤ sz ∧
    (d.n + d.m * k + d.K + 1) * d.powerDegree * (Nat.sqrt (d.U / d.eps) + 1) ≤ sz := by
  intro d k sz
  have hJm : d.J ≤ d.m := highData_J_le_m x
  have hp1 : 1 ≤ d.p := x.2.exponent
  have hd1 : 1 ≤ d.degree := le_max_left 1 _
  have hpd1 : 1 ≤ d.powerDegree := Nat.mul_pos hp1 hd1
  have hsq1 : 1 ≤ Nat.sqrt (d.U / d.eps) + 1 := by omega
  have hk1 : 1 ≤ k := le_max_left 1 _
  set T := d.size + k + Nat.clog 2 d.p + 1
  have hsz_eq : sz = (d.n + d.m * k ^ 2 * (k ^ 2 + T) + d.K * (1 + T) + 1) * d.powerDegree *
      (Nat.sqrt (d.U / d.eps) + 1) := rfl
  have hfac1 : 0 < d.powerDegree * (Nat.sqrt (d.U / d.eps) + 1) := Nat.mul_pos hpd1 hsq1
  have hbase : d.n + d.m * k ^ 2 * (k ^ 2 + T) + d.K * (1 + T) + 1 ≤ sz := by
    rw [hsz_eq, mul_assoc _ d.powerDegree]; exact Nat.le_mul_of_pos_right _ hfac1
  have hm_le_mk : d.m ≤ d.m * k := Nat.le_mul_of_pos_right _ hk1
  have hmk_le : d.m * k ≤ d.m * k ^ 2 * (k ^ 2 + T) := by
    have h1 : k ≤ k ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hk1
    have h2 : 1 ≤ k ^ 2 + T := by omega
    calc d.m * k ≤ d.m * k ^ 2 := Nat.mul_le_mul_left _ h1
      _ ≤ d.m * k ^ 2 * (k ^ 2 + T) := Nat.le_mul_of_pos_right _ h2
  have hKT : d.K * d.size ≤ d.K * (1 + T) := Nat.mul_le_mul_left _ (by dsimp only [T]; omega)
  have hK1 : d.K ≤ d.K * (1 + T) := Nat.le_mul_of_pos_right _ (by dsimp only [T]; omega)
  refine ⟨highInput_size_pos x, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hsz_eq]
    have hT_eq : k ^ 2 + d.size + k + Nat.clog 2 d.p + 1 = k ^ 2 + T := by dsimp only [T]; omega
    rw [hT_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [hsz_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem highBaseLen_le_size (x : HighInput) :
    (Code.encode (Value := ℕ) (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).length ≤
      45 * PublicInput.size x := by
  have hbl := (baseCodeLen_eq (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)).symm
  rw [hbl]
  have he : (ParsedHigh.ofHighData x.1).edges.length = x.1.m := by
    simp [ParsedHigh.ofHighData, ParsedHigh.edges]
  have hd : (ParsedHigh.ofHighData x.1).demands.length = x.1.n := by
    simp [ParsedHigh.ofHighData, ParsedHigh.demands]
  have hb : (ParsedHigh.ofHighData x.1).blocks.length = x.1.J := by
    simp [ParsedHigh.ofHighData, ParsedHigh.blocks]
  have hdir := highCircuitStore_dir_length x.1.toCircData
  have hrow := highCircuitStore_rows_length x.1.toCircData
  obtain ⟨hsz1, hn, hm, hJ, hK, hKsz, _, _⟩ := highData_size_bounds x
  unfold baseCodeLen
  change 13 + (1 + 10 * (ParsedHigh.ofHighData x.1).edges.length) +
    (1 + 2 * (ParsedHigh.ofHighData x.1).demands.length) +
    (1 + (ParsedHigh.ofHighData x.1).blocks.length) + 1 +
    (1 + 3 * (highCircuitStore x.1.toCircData).2.1.length) +
    (1 + 6 * (highCircuitStore x.1.toCircData).2.2.length) ≤ 45 * PublicInput.size x
  rw [he, hd, hb, hdir]; omega

private structure PolyBound (f : ℕ → ℕ) : Type where
  C : ℕ
  d : ℕ
  bound : ∀ n, 1 ≤ n → f n ≤ C * n ^ d

private def pb_const (c : ℕ) : PolyBound (fun _ => c) :=
  ⟨c, 0, fun _ _ => by simp⟩

private def pb_id : PolyBound (fun n => n) :=
  ⟨1, 1, fun _ _ => by simp⟩

private def pb_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) :=
  ⟨hf.C + hg.C, max hf.d hg.d, fun n hn => by
    have h1 : f n ≤ hf.C * n ^ max hf.d hg.d :=
      (hf.bound n hn).trans (Nat.mul_le_mul_left hf.C (Nat.pow_le_pow_right hn (le_max_left hf.d hg.d)))
    have h2 : g n ≤ hg.C * n ^ max hf.d hg.d :=
      (hg.bound n hn).trans (Nat.mul_le_mul_left hg.C (Nat.pow_le_pow_right hn (le_max_right hf.d hg.d)))
    rw [Nat.add_mul]; omega⟩

private def pb_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) :=
  ⟨hf.C * hg.C, hf.d + hg.d, fun n hn => by
    calc f n * g n ≤ (hf.C * n ^ hf.d) * (hg.C * n ^ hg.d) :=
          Nat.mul_le_mul (hf.bound n hn) (hg.bound n hn)
      _ = (hf.C * hg.C) * (n ^ hf.d * n ^ hg.d) := by ring
      _ = (hf.C * hg.C) * n ^ (hf.d + hg.d) := by rw [pow_add]⟩

private def pb_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) :
    PolyBound (fun n => (f n) ^ k) :=
  ⟨hf.C ^ k, hf.d * k, fun n hn => by
    calc (f n) ^ k ≤ (hf.C * n ^ hf.d) ^ k := Nat.pow_le_pow_left (hf.bound n hn) k
      _ = hf.C ^ k * (n ^ hf.d) ^ k := by rw [mul_pow]
      _ = hf.C ^ k * n ^ (hf.d * k) := by rw [pow_mul]⟩

private def pb_le {f g : ℕ → ℕ} (hg : PolyBound g) (h : ∀ n, 1 ≤ n → f n ≤ g n) :
    PolyBound f :=
  ⟨hg.C, hg.d, fun n hn => (h n hn).trans (hg.bound n hn)⟩

private def pb_max {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => max (f n) (g n)) :=
  pb_le (pb_add hf hg) (fun n _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

set_option maxHeartbeats 800000 in
private theorem hierPoly_asymp (a_g : ℕ) :
    ∃ C d : ℕ, ∀ ell : ℕ,
      let L := 35 * ell + 2
      let r := gameExponent a_g
      let cAux := Nat.clog 2 (auxIterRatioP (2 ^ (35 * ell)) L r)
      hierBudgetP L a_g ≤ C * (ell + 1) ^ d ∧
      qualityP L r ≤ C * (ell + 1) ^ d ∧
      levelCountP L ≤ C * (ell + 1) ^ d ∧
      cAux ≤ C * (ell + 1) ^ d ∧
      hierWidthP ell L r cAux ≤ C * (ell + 1) ^ d := by
  set r := gameExponent a_g
  have hL : PolyBound (fun u => 35 * (u - 1) + 2) :=
    pb_le (pb_add (pb_mul (pb_const 35) pb_id) (pb_const 2)) (fun u _ => by omega)
  have hrb : PolyBound (fun u => roundBoundP (35 * (u - 1) + 2) r) :=
    pb_le (pb_mul (pb_const (829440 * (r + 8))) (pb_mul hL hL)) (fun _ _ => le_rfl)
  have hdb : PolyBound (fun u => depthBoundP (35 * (u - 1) + 2) r) :=
    pb_le (pb_mul (pb_mul (pb_const 36) hrb) hL) (fun _ _ => le_rfl)
  have hlc : PolyBound (fun u => levelCountP (35 * (u - 1) + 2)) :=
    pb_le (pb_add (pb_const 1) (pb_mul (pb_const 3) hL)) (fun _ _ => le_rfl)
  have hip : PolyBound (fun u => invPhiP (35 * (u - 1) + 2) r) :=
    pb_le (pb_mul (pb_mul (pb_const 208) (pb_add hdb (pb_const 1))) hrb) (fun _ _ => le_rfl)
  have hkb : PolyBound (fun u => KBoundP (35 * (u - 1) + 2) r) :=
    pb_le (pb_add (pb_mul (pb_const 4) hrb) (pb_const 1)) (fun _ _ => le_rfl)
  have hmc : PolyBound (fun u => mixCostP (35 * (u - 1) + 2) r) :=
    pb_le (pb_mul (pb_mul (pb_const 6) hrb) hip) (fun _ _ => le_rfl)
  have hal : PolyBound (fun u => alphaP (35 * (u - 1) + 2) r) :=
    pb_le (pb_add (pb_mul hdb hmc) (pb_const 1)) (fun u _ => by unfold alphaP; dsimp only; split_ifs <;> omega)
  have hbe : PolyBound (fun u => betaP (35 * (u - 1) + 2) r) :=
    pb_le (pb_add (pb_mul (pb_mul (pb_const 2) hdb) hkb) (pb_const 1))
      (fun u _ => by unfold betaP; dsimp only; split_ifs <;> omega)
  have hqu : PolyBound (fun u => qualityP (35 * (u - 1) + 2) r) :=
    pb_le (pb_mul (pb_mul (pb_mul (pb_const 16) (pb_mul hlc hlc)) hal) hbe) (fun _ _ => le_rfl)
  have hre : PolyBound (fun u => responseP (35 * (u - 1) + 2) r) := by
    refine pb_le (pb_add
      (pb_mul (pb_const ((729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2) * powNatSq31 (r + 8))) (pb_pow hL 74))
      (pb_mul (pb_const ((16 * 72 ^ 2 * auxQualityCoeff ^ 2) * powNatSq24 (r + 8))) (pb_pow hL 64))) (fun u _ => ?_)
    unfold responseP
    rw [powNatSq74_eq, powNatSq64_eq]
  have hpa : PolyBound (fun u => pairP (35 * (u - 1) + 2) r) := by
    unfold pairP
    exact pb_add (pb_mul (pb_const 64) (pb_add (pb_add (pb_mul (pb_const (729 * (r + 8))) hL)
      (pb_mul (pb_const 2) hL)) (pb_const 1)))
      (pb_mul (pb_add (pb_add (pb_mul (pb_const (729 * (r + 8))) hL) (pb_mul (pb_const 2) hL)) hre)
        (pb_mul (pb_const 64) hL))
  have hno : PolyBound (fun u => nodeP (35 * (u - 1) + 2) r) := by
    unfold nodeP
    exact pb_add (pb_add (pb_add (pb_const 32) hrb) (pb_mul (pb_const 4) hpa))
      (pb_mul hrb (pb_add (pb_add (pb_add (pb_const 48) (pb_mul (pb_const 16) hrb))
        (pb_mul (pb_const 40) hL)) (pb_mul (pb_const 4) hpa)))
  have hhb : PolyBound (fun u => hierBudgetP (35 * (u - 1) + 2) a_g) := by
    unfold hierBudgetP
    exact pb_mul (pb_mul (pb_const 3) hL) (pb_add (pb_const 4)
      (pb_mul (pb_mul (pb_const 2) hno) (pb_add (pb_mul (pb_const 3) hdb) (pb_const 2))))
  have hie : PolyBound (fun u => invEpsP (35 * (u - 1) + 2) r) := by
    unfold invEpsP; exact pb_mul (pb_const 18) (pb_mul hrb hrb)
  have hig : PolyBound (fun u => invGammaP (35 * (u - 1) + 2) r) := by
    unfold invGammaP; exact pb_mul (pb_mul (pb_const 2) hie) hip
  have hab : PolyBound (fun u => auxBetaP (35 * (u - 1) + 2) r) := by
    unfold auxBetaP
    exact pb_add (pb_add (pb_mul (pb_const 2) hrb) (pb_mul (pb_mul (pb_const 2) hdb) hkb)) (pb_const 2)
  have haq : PolyBound (fun u => auxQualityP (35 * (u - 1) + 2) r) := by
    unfold auxQualityP
    exact pb_add (pb_const 1) (pb_mul (pb_mul (pb_add (pb_const 3) (pb_mul (pb_const 2) hab))
      (pb_add hqu (pb_const 1))) hig)
  have hcAux : PolyBound (fun u => Nat.clog 2 (auxIterRatioP (2 ^ (35 * (u - 1))) (35 * (u - 1) + 2) r)) := by
    have hpoly := pb_mul (pb_const 48) (pb_mul hie hig)
    refine pb_le (pb_add (pb_add (pb_mul (pb_const 105) pb_id) (pb_const 10))
      (pb_add (pb_const hpoly.C) (pb_mul (pb_const hpoly.d) pb_id))) (fun u hu => ?_)
    unfold auxIterRatioP
    have hb1 : 2 ^ (35 * (u - 1)) + 1 ≤ 2 ^ (35 * (u - 1) + 1) := by
      rw [pow_succ, mul_two]; have : 1 ≤ 2 ^ (35 * (u - 1)) := Nat.one_le_pow _ _ (by decide); omega
    have hb3 : (2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1) ≤
        2 ^ (105 * (u - 1) + 3) := by
      calc _ ≤ 2 ^ (35 * (u - 1) + 1) * 2 ^ (35 * (u - 1) + 1) * 2 ^ (35 * (u - 1) + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hb1 hb1) hb1
        _ = 2 ^ (105 * (u - 1) + 3) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hfac : 48 * invEpsP (35 * (u - 1) + 2) r * invGammaP (35 * (u - 1) + 2) r ≤
        hpoly.C * u ^ hpoly.d := by
      have := hpoly.bound u hu; rw [mul_assoc]; exact this
    have htot : 48 * ((2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1) *
        (2 ^ (35 * (u - 1)) + 1)) * invEpsP (35 * (u - 1) + 2) r * invGammaP (35 * (u - 1) + 2) r ≤
        2 ^ (105 * (u - 1) + 3) * (hpoly.C * u ^ hpoly.d) := by
      have : 48 * ((2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1) *
          (2 ^ (35 * (u - 1)) + 1)) * invEpsP (35 * (u - 1) + 2) r * invGammaP (35 * (u - 1) + 2) r =
        ((2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1) * (2 ^ (35 * (u - 1)) + 1)) *
          (48 * invEpsP (35 * (u - 1) + 2) r * invGammaP (35 * (u - 1) + 2) r) := by ring
      rw [this]; exact Nat.mul_le_mul hb3 hfac
    have hcl1 := (Nat.clog_mono_right 2 htot).trans (clog_mul_le _ _)
    have hcl2 : Nat.clog 2 (2 ^ (105 * (u - 1) + 3)) ≤ 105 * (u - 1) + 3 :=
      Nat.clog_le_of_le_pow le_rfl
    have hcl3 : Nat.clog 2 (hpoly.C * u ^ hpoly.d) ≤ hpoly.C + hpoly.d * u := by
      have h1 := clog_mul_le hpoly.C (u ^ hpoly.d)
      have h2 := clog_le_self hpoly.C
      have h3 := (clog_pow_le u hpoly.d).trans (Nat.mul_le_mul_left _ (clog_le_self u))
      omega
    dsimp only; omega
  have hhw : PolyBound (fun u => hierWidthP (u - 1) (35 * (u - 1) + 2) r
      (Nat.clog 2 (auxIterRatioP (2 ^ (35 * (u - 1))) (35 * (u - 1) + 2) r))) := by
    have hfc : PolyBound (fun u => 4 * Nat.clog 2 (auxIterRatioP (2 ^ (35 * (u - 1))) (35 * (u - 1) + 2) r) + 1) :=
      pb_add (pb_mul (pb_const 4) hcAux) (pb_const 1)
    have hinvFA := pb_mul (pb_mul (pb_mul (pb_const 24) hfc) haq) hie
    have hf1 := pb_mul (pb_const 36) hinvFA
    have hres := pb_mul (pb_mul (pb_const 8) hL) (pb_mul hf1 hf1)
    have hf2 := pb_mul (pb_const 72) haq
    have hcor := pb_mul (pb_mul (pb_const 8) hL) (pb_mul hf2 hf2)
    have hq : PolyBound (fun u => 60 * (u - 1) + 1) :=
      pb_le (pb_add (pb_mul (pb_const 60) pb_id) (pb_const 1)) (fun u _ => by omega)
    have hpc := pb_mul (pb_const 10000000) (pb_add (pb_add (pb_add hrb hdb) hlc) (pb_const 13))
    have hgw := pb_add (pb_add (pb_const 6) (pb_mul (pb_const 3) (pb_add hrb (pb_const 1))))
      (pb_mul (pb_const (r + 5)) hL)
    have hbf := pb_add (pb_add (pb_add (pb_add (pb_add (pb_add (pb_add hq hpc) hgw) hrb) hres) hcor) hL) (pb_const 4)
    have hfib := pb_mul (pb_const 20) hbf
    have hfo := pb_add hlc (pb_const 2)
    have hfmb := pb_mul (pb_mul (pb_const 128) (pb_mul (pb_add hfib (pb_const 1)) (pb_add hfib (pb_const 1))))
      (pb_add hfc (pb_const 1))
    have hpb := pb_add (pb_add (pb_add (pb_add hfmb (pb_const 1)) (pb_add hfib (pb_add hfmb (pb_const 1))))
      (pb_const 4)) (pb_add hfmb (pb_const 6))
    have hew := pb_add (pb_add hfib (pb_add hfmb (pb_const 1))) (pb_const 1)
    have hgr := pb_add (pb_add (pb_add (pb_add hfmb (pb_add hfib hew)) (pb_const 1)) (pb_mul (pb_const 2) hpb)) (pb_const 2)
    have hroute := fun {K : ℕ → ℕ} (hK : PolyBound K) =>
      let hkk := pb_add (pb_const 1) (pb_mul hK hgr)
      pb_add hpb (pb_add (pb_add (pb_add (pb_mul (pb_add hfo (pb_const 1))
        (pb_add (pb_add (pb_add (pb_add hkk hkk) (pb_const 1)) hpb) (pb_const 1))) hfmb)
        (pb_add hfib hew)) (pb_const 1))
    have hpfb := pb_add (pb_add (pb_add (pb_mul (pb_const 4) hfmb) (pb_const 6)) (hroute hres)) (hroute hcor)
    have hpfob := pb_add (pb_add (pb_add (pb_add hfib (pb_mul (pb_add (pb_const 1) hfib) hfc))
      (pb_add hfib (pb_const 5))) (pb_mul (pb_add (pb_const 1) hfib) hfib))
      (pb_add (pb_mul (pb_const 4) hfib) (pb_const 26))
    have hpnb := pb_add (pb_add (pb_add hfib hpfb) hpfob) hfmb
    have htot := pb_add (pb_mul (pb_mul (pb_const 4000000) hpnb) (pb_add hrb (pb_const 1))) hq
    exact pb_le htot (fun u _ => by unfold hierWidthP; exact le_rfl)
  let hall := pb_add (pb_add (pb_add (pb_add hhb hqu) hlc) hcAux) hhw
  refine ⟨hall.C, hall.d, fun ell => ?_⟩
  have h1 := hall.bound (ell + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem highData_size_le_R_pow (x : HighInput) :
    PublicInput.size x ≤ 64 * (x.1.R + 2) ^ 10 := by
  obtain ⟨_, hdims, hpR, _, hpdR, hJm⟩ := highData_R_bounds x
  set B := x.1.R + 2
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hk_le : blockArity x.1.block ≤ B := by
    have := highData_arity_le x; omega
  have hT_le : x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1 ≤ 4 * B := by
    have := clog_le_self x.1.p; omega
  have h1 : x.1.m * blockArity x.1.block ^ 2 * (blockArity x.1.block ^ 2 +
      (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) ≤ 5 * B ^ 5 := by
    have hk2 : blockArity x.1.block ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hk_le 2
    have hsum : blockArity x.1.block ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1) ≤
        5 * B ^ 2 := by
      have : B ≤ B ^ 2 := by rw [pow_two]; exact Nat.le_mul_self B
      omega
    calc _ ≤ B * B ^ 2 * (5 * B ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hk2) hsum
      _ = 5 * B ^ 5 := by ring
  have h2 : x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) ≤ 5 * B ^ 2 := by
    calc _ ≤ B * (5 * B) := Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * B ^ 2 := by ring
  have hbase : x.1.n + x.1.m * blockArity x.1.block ^ 2 * (blockArity x.1.block ^ 2 +
      (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
      x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1 ≤ 16 * B ^ 5 := by
    have : B ≤ B ^ 5 := Nat.le_self_pow (by decide) B
    have : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hB1 (by decide)
    omega
  have hsq : Nat.sqrt (x.1.U / x.1.eps) + 1 ≤ 2 * B := by
    have : Nat.sqrt (x.1.U / x.1.eps) ≤ x.1.U / x.1.eps := Nat.sqrt_le_self _
    have : x.1.U / x.1.eps ≤ x.1.U := Nat.div_le_self _ _
    omega
  change (x.1.n + x.1.m * blockArity x.1.block ^ 2 * (blockArity x.1.block ^ 2 +
      (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
      x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1) *
    x.1.powerDegree * (Nat.sqrt (x.1.U / x.1.eps) + 1) ≤ 64 * B ^ 10
  have hB7 : B ^ 7 ≤ B ^ 10 := Nat.pow_le_pow_right hB1 (by decide)
  calc _ ≤ (16 * B ^ 5) * B * (2 * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul hbase (by change x.1.p * x.1.degree ≤ B; omega)) hsq
    _ = 32 * B ^ 7 := by ring
    _ ≤ 64 * B ^ 10 := Nat.mul_le_mul (by decide) hB7

set_option maxHeartbeats 1200000 in
-- Six-part asymptotic polylog and near-linear bounds for `highScheduleFn P` and `highScheduleRegion P`.
theorem highSchedule_asymp (P : ScheduleParams) :
    ∃ (C_tape d_tape C_L d_L C_T d_T C_s d_s : ℕ),
      ∀ (x : HighInput) (_hm : 1 ≤ x.1.m) (xsLen : ℕ),
        let h := ParsedHigh.ofHighData x.1
        let bs := highCircuitStore x.1.toCircData
        let baseLen := (Code.encode (Value := ℕ) (h, bs)).length
        let inp := schedInOf h bs baseLen xsLen
        let out := highScheduleFn P inp
        let ls := logScale x
        let lx := ls + Nat.clog 2 (xsLen + 1) + 1
        out.2.2.2.2.2 ≤ C_tape * PublicInput.size x * ls ^ d_tape ∧
        out.2.2.1.1 ≤ C_L * lx ^ d_L ∧
        out.2.2.2.1.1 ≤ C_L * lx ^ d_L ∧
        out.2.2.1.2 ≤ C_T * (PublicInput.size x + xsLen + 1) * ls ^ d_T ∧
        out.2.2.2.1.2 ≤ C_T * (PublicInput.size x + 1) * ls ^ d_T ∧
        (highScheduleRegion P).plan.cost inp ≤ C_s * lx ^ d_s := by
  obtain ⟨C_hp, d_hp, hhp⟩ := hierPoly_asymp (P.a_hier + 1)
  -- Express every polylog quantity via a clean polynomial in `ls := logScale x ≥ 2` and `lx`.
  set d_cut := cutDegree P.a_hier
  set r_g := gameExponent (P.a_hier + 1)
  -- Constants independent of `x` and `xsLen` (opaque fvars so `omega`/`ring`/`whnf` stay instant)
  obtain ⟨C_small, hC_small⟩ : ∃ c, c =
      500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) + 500 := ⟨_, rfl⟩
  obtain ⟨C_hp', hC_hp'⟩ : ∃ c, c = (C_hp + 1) * 25 ^ d_hp := ⟨_, rfl⟩
  set d_hp' := d_hp + 2
  obtain ⟨C_tape, hC_tape⟩ : ∃ c, c =
      2500 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 100 := ⟨_, rfl⟩
  set d_tape := P.e1 + 3
  obtain ⟨C_cB1, hC_cB1⟩ : ∃ c, c =
      200 * (Nat.clog 2 (P.C1 + 1) + d_tape + d_hp' + Nat.clog 2 (C_tape + C_hp' + 1) + 20) := ⟨_, rfl⟩
  obtain ⟨C_eM, hC_eM⟩ : ∃ c, c =
      (P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + C_small + C_hp' + 4 * C_cB1 + 100) + 20 := ⟨_, rfl⟩
  set d_eM := d_hp' + 2
  obtain ⟨C_L1, hC_L1⟩ : ∃ c, c =
      (P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) + 40 := ⟨_, rfl⟩
  obtain ⟨C_L, hC_L⟩ : ∃ c, c =
      (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) + 40 := ⟨_, rfl⟩
  set d_L := d_eM + 1
  obtain ⟨C_Tq, hC_Tq⟩ : ∃ c, c =
      12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) + 40 := ⟨_, rfl⟩
  obtain ⟨C_T, hC_T⟩ : ∃ c, c =
      100000000 * (P.K1 + P.K2 + 1) * (P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) *
        (P.a_hier + 20) * (C_Tq + 1) * (C_tape + 1) * (C_small + 1) ^ (P.e1 + P.e2) + 100000000 := ⟨_, rfl⟩
  set d_T := P.e1 + P.e2 + 8
  obtain ⟨C_s, hC_s⟩ : ∃ c, c = 500 * (C_cB1 + C_hp' + P.e1 + P.e2 + 400) := ⟨_, rfl⟩
  set d_s := d_hp' + 2
  refine ⟨C_tape, d_tape, C_L, d_L, C_T, d_T, C_s, d_s, fun x hm xsLen => ?_⟩
  intro h bs baseLen inp out ls lx
  have hdrv := schedDerived_ofHighData x baseLen xsLen
  have hls2 : 2 ≤ ls := by
    have hR2 : 2 ≤ x.1.R := (highData_R_bounds x).1
    have h1 : Nat.clog 2 2 ≤ Nat.clog 2 x.1.R := Nat.clog_mono_right 2 hR2
    have h2 : Nat.clog 2 2 = 1 := by decide
    change 2 ≤ Nat.clog 2 x.1.R + 1; omega
  have hls1 : 1 ≤ ls := by omega
  have hlx1 : 1 ≤ lx := by omega
  have hls_lx : ls ≤ lx := by omega
  have hU1 : 1 ≤ x.1.U := highData_U_pos x
  have hK1 : 1 ≤ x.1.K := highData_K_pos x hm
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hd1 : 1 ≤ x.1.degree := le_max_left 1 _
  have hR4 : 4 ≤ h.subR := highData_subR_ge_four x
  obtain ⟨_, hdims, hpR, hdR, hpdR, hJm⟩ := highData_R_bounds x
  obtain ⟨hsz1, hn_sz, hm_sz, hJ_sz, hK_sz, hKsz_sz, hmk_sz, hnk_sz⟩ := highData_size_bounds x
  have hbl_sz : baseLen ≤ 45 * PublicInput.size x := highBaseLen_le_size x
  have hsz_R : PublicInput.size x ≤ 64 * (x.1.R + 2) ^ 10 := highData_size_le_R_pow x
  -- Elementary `clog` bounds in terms of `ls`
  have hR2_pow : x.1.R + 2 ≤ 2 ^ ls := by
    have hR2 : 2 ≤ x.1.R := (highData_R_bounds x).1
    have h1 : x.1.R + 2 ≤ 2 * x.1.R := by omega
    have h2 : 2 * x.1.R ≤ 2 ^ (Nat.clog 2 x.1.R + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1 < 2) x.1.R)
    exact h1.trans h2
  have hclog_R2 : Nat.clog 2 (x.1.R + 2) ≤ ls := Nat.clog_le_of_le_pow hR2_pow
  have hell_le : Nat.clog 2 h.subR ≤ 24 * ls := highData_clog_subR_le x
  set ell := Nat.clog 2 h.subR
  have hB_eq : min (2 * h.subR) (2 ^ ell) = 2 ^ ell :=
    min_eq_right (two_pow_clog_le_two_mul h.subR (by omega))
  have hB35_eq : powNatSq35 (min (2 * h.subR) (2 ^ ell)) = 2 ^ (35 * ell) := by
    rw [powNatSq35_eq, hB_eq, ← pow_mul, mul_comm]
  have hsteps_le : Nat.clog 2 (32 * x.1.hi * x.1.p + 1) + 1 ≤ 8 * ls := by
    have hhi : x.1.hi ≤ (x.1.R + 2) ^ 2 := x.2.hi_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have harg : 32 * x.1.hi * x.1.p + 1 ≤ 64 * (x.1.R + 2) ^ 3 := by
      have h1 : 32 * x.1.hi * x.1.p ≤ 32 * (x.1.R + 2) ^ 2 * (x.1.R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 32 hhi) (by omega)
      have : 1 ≤ (x.1.R + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have : 32 * (x.1.R + 2) ^ 2 * (x.1.R + 2) = 32 * (x.1.R + 2) ^ 3 := by ring
      omega
    have hcl := (Nat.clog_mono_right 2 harg).trans (clog_mul_le 64 ((x.1.R + 2) ^ 3))
    have h64 : Nat.clog 2 64 = 6 := by decide
    have hp3 := clog_pow_le (x.1.R + 2) 3
    omega
  set steps := Nat.clog 2 (32 * x.1.hi * x.1.p + 1) + 1
  set tps := min (128 * x.1.hi * x.1.p + 4) (2 ^ steps)
  have htps_le_poly : tps ≤ 132 * (x.1.R + 2) ^ 3 := by
    have h1 : tps ≤ 128 * x.1.hi * x.1.p + 4 := min_le_left _ _
    have hhi : x.1.hi ≤ (x.1.R + 2) ^ 2 := x.2.hi_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have h2 : 128 * x.1.hi * x.1.p ≤ 128 * (x.1.R + 2) ^ 3 := by
      calc 128 * x.1.hi * x.1.p ≤ 128 * (x.1.R + 2) ^ 2 * (x.1.R + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 128 hhi) (by omega)
        _ = 128 * (x.1.R + 2) ^ 3 := by ring
    have : 1 ≤ (x.1.R + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hcQ_le : Nat.clog 2 (bs.1 + 1) ≤ 2 * ls := by
    have : bs.1 + 1 ≤ x.1.R + 2 := by
      change max 1 (max x.1.size x.1.degree) + 1 ≤ x.1.R + 2; omega
    exact ((Nat.clog_mono_right 2 this).trans hclog_R2).trans (by omega)
  have hcP_le : Nat.clog 2 (x.1.p + 1) ≤ 2 * ls :=
    ((Nat.clog_mono_right 2 (by omega : x.1.p + 1 ≤ x.1.R + 2)).trans hclog_R2).trans (by omega)
  have hcU_le : Nat.clog 2 (x.1.U + 1) ≤ 2 * ls :=
    ((Nat.clog_mono_right 2 (by omega : x.1.U + 1 ≤ x.1.R + 2)).trans hclog_R2).trans (by omega)
  have hcK_le : Nat.clog 2 (64 * x.1.K + 1) ≤ 6 * ls := by
    have h1 : 64 * x.1.K + 1 ≤ 65 * (x.1.R + 2) := by omega
    have h2 := (Nat.clog_mono_right 2 h1).trans (clog_mul_le 65 (x.1.R + 2))
    have h65 : Nat.clog 2 65 ≤ 7 := by decide
    omega
  have hcM_le : Nat.clog 2 (x.1.m + 1) ≤ 2 * ls :=
    ((Nat.clog_mono_right 2 (by omega : x.1.m + 1 ≤ x.1.R + 2)).trans hclog_R2).trans (by omega)
  have hcSubU_le : Nat.clog 2 (highSubU x.1 + 1) ≤ 25 * ls := by
    have : highSubU x.1 + 1 ≤ 2 * h.subR := by
      change highSubU x.1 + 1 ≤ 2 * (4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
        2 * x.1.p * x.1.degree + 2 * x.1.size)
      rw [ParsedHigh.subU_ofHighData]; omega
    have h1 := (Nat.clog_mono_right 2 this).trans (clog_mul_le 2 h.subR)
    have h2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hcInt_le : Nat.clog 2 (interiorDenom x.1 + 1) ≤ 32 * ls := by
    have hsU : highSubU x.1 ≤ h.subR := by
      change highSubU x.1 ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
        2 * x.1.p * x.1.degree + 2 * x.1.size
      rw [ParsedHigh.subU_ofHighData]; omega
    have harg : interiorDenom x.1 + 1 ≤ 65 * h.subR * (x.1.R + 2) := by
      unfold interiorDenom
      have h1 : 64 * highSubU x.1 * x.1.U ≤ 64 * h.subR * (x.1.R + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 64 hsU) (by omega)
      have h2 : 1 ≤ h.subR * (x.1.R + 2) := Nat.mul_pos (by omega) (by omega)
      have h3 : 65 * h.subR * (x.1.R + 2) = 64 * h.subR * (x.1.R + 2) + h.subR * (x.1.R + 2) := by ring
      omega
    have h1 := (Nat.clog_mono_right 2 harg).trans (clog_mul_le (65 * h.subR) (x.1.R + 2))
    have h2 := clog_mul_le 65 h.subR
    have h65 : Nat.clog 2 65 ≤ 7 := by decide
    omega
  set W_ext := Nat.clog 2 ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
    x.1.p * x.1.p + 2) + 1
  have hWext_le : W_ext ≤ 20 * ls := by
    have hhi : x.1.hi ≤ (x.1.R + 2) ^ 2 := x.2.hi_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have h1 : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) ≤ 8 * (x.1.R + 2) ^ 2 := by
      have : x.1.U ≤ (x.1.R + 2) ^ 2 := (by omega : x.1.U ≤ x.1.R + 2).trans
        (by rw [pow_two]; exact Nat.le_mul_self _)
      split_ifs <;> omega
    have h2 : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps + x.1.p * x.1.p + 2 ≤
        2048 * (x.1.R + 2) ^ 5 := by
      have hm1 : (if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps ≤
          (8 * (x.1.R + 2) ^ 2) * (132 * (x.1.R + 2) ^ 3) := Nat.mul_le_mul h1 htps_le_poly
      have hm2 : x.1.p * x.1.p ≤ (x.1.R + 2) ^ 5 := by
        have : x.1.p * x.1.p ≤ (x.1.R + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
        exact this.trans (Nat.pow_le_pow_right (by omega) (by decide))
      have h1_5 : 1 ≤ (x.1.R + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
      have : (8 * (x.1.R + 2) ^ 2) * (132 * (x.1.R + 2) ^ 3) = 1056 * (x.1.R + 2) ^ 5 := by ring
      omega
    have hcl := (Nat.clog_mono_right 2 h2).trans (clog_mul_le 2048 ((x.1.R + 2) ^ 5))
    have h2048 : Nat.clog 2 2048 = 11 := by decide
    have hp5 := clog_pow_le (x.1.R + 2) 5
    dsimp only [W_ext]; omega
  set W_0 := if 2 * Nat.clog 2 (x.1.U + 1) + 1 ≤ W_ext then W_ext else 2 * Nat.clog 2 (x.1.U + 1) + 1
  have hW0_le : W_0 ≤ 20 * ls := by dsimp only [W_0]; split_ifs <;> omega
  set kappaBits := 16 + 5 * Nat.clog 2 (bs.1 + 1) + 2 * Nat.clog 2 (x.1.p + 1)
  have hkb_le : kappaBits ≤ 22 * ls := by dsimp only [kappaBits]; omega
  set b_eval := if kappaBits + 6 ≤ Nat.clog 2 (64 * x.1.K + 1) + 1 then
      Nat.clog 2 (64 * x.1.K + 1) + 1 else kappaBits + 6
  have hbe_le : b_eval ≤ 30 * ls := by dsimp only [b_eval]; split_ifs <;> omega
  set wLoad := 120 * ell + 1 + Nat.clog 2 (x.1.m + 1) + 4 * Nat.clog 2 (x.1.U + 1) +
      Nat.clog 2 (interiorDenom x.1 + 1) + Nat.clog 2 (highSubU x.1 + 1) + 4
  set W_eval := if W_0 ≤ wLoad then wLoad else W_0
  have hWe_le : W_eval ≤ 3000 * ls := by dsimp only [W_eval, wLoad]; split_ifs <;> omega
  set unit := (d_cut + 1) *
      (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  set smallSum := ell + unit + kappaBits + W_0 + 1
  have hss_le : smallSum ≤ C_small * ls := by
    have hsum : ell + kappaBits + W_0 + 1 ≤ 67 * ls := by omega
    have hu : unit ≤ 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ls := by
      dsimp only [unit]
      have h1 : P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + (ell + kappaBits + W_0 + 1) ≤
          (P.C_w + 1) * (d_cut + 1) * (67 * ls) := by
        have hd1 : 1 ≤ d_cut + 1 := by omega
        have ha : P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) ≤ P.C_w * (d_cut + 1) * (67 * ls) :=
          Nat.mul_le_mul_left _ hsum
        have hb : ell + kappaBits + W_0 + 1 ≤ (d_cut + 1) * (67 * ls) :=
          hsum.trans (Nat.le_mul_of_pos_left _ hd1)
        have hdist : (P.C_w + 1) * (d_cut + 1) * (67 * ls) =
            P.C_w * (d_cut + 1) * (67 * ls) + (d_cut + 1) * (67 * ls) := by ring
        omega
      calc (d_cut + 1) * (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) +
            ell + kappaBits + W_0 + 1)
          ≤ (d_cut + 1) * ((P.C_w + 1) * (d_cut + 1) * (67 * ls)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ls := by ring
    dsimp only [smallSum]; rw [hC_small]
    have hfac : 1 ≤ (P.a_hier + 1) * (P.A_setup + 1) := Nat.mul_pos (by omega) (by omega)
    have hbig : 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 ≤
        500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) := by
      have h1 : 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 ≤ 500 * (P.C_w + 1) * (d_cut + 1) ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      calc _ ≤ 500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * 1 := by omega
        _ ≤ 500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ((P.a_hier + 1) * (P.A_setup + 1)) :=
            Nat.mul_le_mul_left _ hfac
        _ = _ := by ring
    have hbig_ls := Nat.mul_le_mul_right ls hbig
    rw [Nat.add_mul]; omega
  set reps := P.a_hier * ell + 15 * ell + 2
  have hreps_le : reps + 1 ≤ 25 * (P.a_hier + 16) * ls := by
    dsimp only [reps]
    have h1 : P.a_hier * ell ≤ P.a_hier * (24 * ls) := Nat.mul_le_mul_left _ hell_le
    have h2 : P.a_hier * (24 * ls) + 15 * (24 * ls) + 3 ≤ 25 * (P.a_hier + 16) * ls := by
      have : 25 * (P.a_hier + 16) * ls = 25 * (P.a_hier * ls) + 400 * ls := by ring
      have : P.a_hier * (24 * ls) = 24 * (P.a_hier * ls) := by ring
      omega
    omega
  set fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  have hfuel_le : fuel ≤ 3000000 * ls ^ 2 := by
    dsimp only [fuel]
    have h1 : 8 * ell + 12 * ell + 1 ≤ 500 * ls := by omega
    have h2 : 169 * ell + 1 ≤ 4100 * ls := by omega
    have hmul : (8 * ell + 12 * ell + 1) * (169 * ell + 1) ≤ (500 * ls) * (4100 * ls) :=
      Nat.mul_le_mul h1 h2
    have hsq : (500 * ls) * (4100 * ls) = 2050000 * ls ^ 2 := by ring
    have hls_sq : ls ≤ ls ^ 2 := by rw [pow_two]; exact Nat.le_mul_self ls
    omega
  set eFl := P.A_setup * (d_cut + 1) * ell
  have heFl_le : eFl ≤ C_small * ls := by
    dsimp only [eFl]; rw [hC_small]
    have h1 : P.A_setup * (d_cut + 1) ≤ (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) := by
      have hd2 : d_cut + 1 ≤ (d_cut + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
      have hf : 1 ≤ (P.C_w + 1) * (P.a_hier + 1) := Nat.mul_pos (by omega) (by omega)
      calc P.A_setup * (d_cut + 1) ≤ (P.A_setup + 1) * (d_cut + 1) ^ 2 := Nat.mul_le_mul (by omega) hd2
        _ ≤ (P.A_setup + 1) * (d_cut + 1) ^ 2 * ((P.C_w + 1) * (P.a_hier + 1)) := Nat.le_mul_of_pos_right _ hf
        _ = _ := by ring
    have h2 : P.A_setup * (d_cut + 1) * ell ≤ ((P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1)) * (24 * ls) :=
      Nat.mul_le_mul h1 hell_le
    have h3 : ((P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1)) * (24 * ls) ≤
        (500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) + 500) * ls := by
      rw [Nat.add_mul _ 500 ls]
      have h4 : ((P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1)) * (24 * ls) =
          24 * ((P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) * ls) := by ring
      have h5 : 500 * (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) * ls =
          500 * ((P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1) * ls) := by ring
      rw [h4, h5]; omega
    exact h2.trans h3
  -- Hierarchy polynomial bounds from `hhp ell`
  obtain ⟨hhb_le, hqu_le, hlc_le, hcAux_le, hhw_le⟩ := hhp ell
  have hell1_le : ell + 1 ≤ 25 * ls := by omega
  have hpow_ell : C_hp * (ell + 1) ^ d_hp ≤ C_hp' * ls ^ d_hp := by
    rw [hC_hp']
    calc C_hp * (ell + 1) ^ d_hp ≤ C_hp * (25 * ls) ^ d_hp :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hell1_le d_hp)
      _ = C_hp * 25 ^ d_hp * ls ^ d_hp := by rw [mul_pow]; ring
      _ ≤ (C_hp + 1) * 25 ^ d_hp * ls ^ d_hp :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  -- `sqrtS + 1 ≤ 8 * (Nat.sqrt (U / eps) + 1)`
  set ratioEps := 2 * x.1.U / x.1.eps + 1
  set sqrtS := min (4 * ratioEps + 2) (2 ^ ((Nat.clog 2 ratioEps + 1) / 2))
  have hsqrtS_le : sqrtS + 1 ≤ 8 * (Nat.sqrt (x.1.U / x.1.eps) + 1) := by
    have h1 : sqrtS ≤ 2 ^ ((Nat.clog 2 ratioEps + 1) / 2) := min_le_right _ _
    have h2 : 2 ^ ((Nat.clog 2 ratioEps + 1) / 2) ≤ 2 * (Nat.sqrt ratioEps + 1) :=
      two_pow_half_clog_le_sqrt ratioEps (Nat.le_add_left 1 _)
    have h3 : ratioEps ≤ 4 * (x.1.U / x.1.eps + 1) := by
      have : 2 * x.1.U / x.1.eps ≤ 2 * (x.1.U / x.1.eps) + 2 := by
        have heps : 0 < x.1.eps := x.2.shape.net.eps_pos
        have hdm := Nat.div_add_mod x.1.U x.1.eps
        have hmod := Nat.mod_lt x.1.U heps
        have hmul : 2 * x.1.U < (2 * (x.1.U / x.1.eps) + 2) * x.1.eps := by
          nlinarith only [hdm, hmod]
        exact (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm x.1.eps]; exact hmul)).le
      dsimp only [ratioEps]; omega
    have h4 : Nat.sqrt ratioEps ≤ 2 * (Nat.sqrt (x.1.U / x.1.eps) + 1) := by
      have hsq : ratioEps ≤ (2 * (Nat.sqrt (x.1.U / x.1.eps) + 1)) * (2 * (Nat.sqrt (x.1.U / x.1.eps) + 1)) := by
        have hlt : x.1.U / x.1.eps < (Nat.sqrt (x.1.U / x.1.eps) + 1) * (Nat.sqrt (x.1.U / x.1.eps) + 1) :=
          Nat.lt_succ_sqrt (x.1.U / x.1.eps)
        nlinarith only [h3, hlt]
      calc Nat.sqrt ratioEps ≤ Nat.sqrt ((2 * (Nat.sqrt (x.1.U / x.1.eps) + 1)) *
            (2 * (Nat.sqrt (x.1.U / x.1.eps) + 1))) := Nat.sqrt_le_sqrt hsq
        _ = 2 * (Nat.sqrt (x.1.U / x.1.eps) + 1) := Nat.sqrt_eq _
    omega
  -- 1. `totalTape` bound
  set tapeSlice := P.C1 * (reps + 1) * (x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) *
      (x.1.p * x.1.degree) * (sqrtS + 1) * smallSum ^ P.e1 + 1
  set totalTape := (steps + 2) * tapeSlice
  have hts_le : tapeSlice ≤ 200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 *
      PublicInput.size x * ls ^ (P.e1 + 1) + 1 := by
    have hsp1 : smallSum ^ P.e1 ≤ (C_small + 1) ^ P.e1 * ls ^ P.e1 := by
      calc smallSum ^ P.e1 ≤ ((C_small + 1) * ls) ^ P.e1 :=
            Nat.pow_le_pow_left (hss_le.trans (Nat.mul_le_mul_right _ (by omega))) _
        _ = (C_small + 1) ^ P.e1 * ls ^ P.e1 := by rw [mul_pow]
    have hbody : (x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) * (x.1.p * x.1.degree) * (sqrtS + 1) ≤
        8 * PublicInput.size x := by
      calc _ ≤ (x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) * (x.1.p * x.1.degree) *
            (8 * (Nat.sqrt (x.1.U / x.1.eps) + 1)) := Nat.mul_le_mul_left _ hsqrtS_le
        _ = 8 * ((x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) * x.1.powerDegree *
            (Nat.sqrt (x.1.U / x.1.eps) + 1)) := by unfold HighData.powerDegree; ring
        _ ≤ 8 * PublicInput.size x := Nat.mul_le_mul_left 8 hnk_sz
    dsimp only [tapeSlice]
    refine Nat.add_le_add_right ?_ 1
    calc P.C1 * (reps + 1) * (x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) *
          (x.1.p * x.1.degree) * (sqrtS + 1) * smallSum ^ P.e1
        = P.C1 * (reps + 1) *
          ((x.1.n + x.1.m * blockArity x.1.block + x.1.K + 1) * (x.1.p * x.1.degree) * (sqrtS + 1)) *
          smallSum ^ P.e1 := by ring
      _ ≤ (P.C1 + 1) * (25 * (P.a_hier + 16) * ls) * (8 * PublicInput.size x) *
          ((C_small + 1) ^ P.e1 * ls ^ P.e1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hreps_le) hbody) hsp1
      _ = 200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 *
          PublicInput.size x * (ls * ls ^ P.e1) := by ring
      _ = 200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 *
          PublicInput.size x * ls ^ (P.e1 + 1) := by rw [pow_succ']
  have htotTape_le : totalTape ≤ C_tape * PublicInput.size x * ls ^ d_tape := by
    have hst : steps + 2 ≤ 10 * ls := by omega
    have h1_le : 1 ≤ PublicInput.size x * ls ^ (P.e1 + 1) :=
      Nat.mul_pos hsz1 (Nat.one_le_pow _ _ hls1)
    have hts2 : tapeSlice ≤ (200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1) *
        PublicInput.size x * ls ^ (P.e1 + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hcoeff : 10 * (200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1) ≤ C_tape := by
      rw [hC_tape]
      have : 10 * (200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1) =
          2000 * ((P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1) + 10 := by ring
      have : 2500 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 =
          2500 * ((P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1) := by ring
      omega
    have hpow : ls ^ (P.e1 + 2) ≤ ls ^ d_tape := Nat.pow_le_pow_right hls1 (by dsimp only [d_tape]; omega)
    dsimp only [totalTape]
    calc (steps + 2) * tapeSlice
        ≤ (10 * ls) * ((200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1) *
            PublicInput.size x * ls ^ (P.e1 + 1)) := Nat.mul_le_mul hst hts2
      _ = (10 * (200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1)) *
            PublicInput.size x * (ls * ls ^ (P.e1 + 1)) := by ring
      _ = (10 * (200 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 + 1)) *
            PublicInput.size x * ls ^ (P.e1 + 2) := by rw [← pow_succ']
      _ ≤ C_tape * PublicInput.size x * ls ^ d_tape :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff) hpow
  -- 2. `cBig1`, `cBig2`, `eM`, `L1`, `L2` bounds
  set hierBudget := hierBudgetP (35 * ell + 2) (P.a_hier + 1)
  set quality := qualityP (35 * ell + 2) r_g
  set overlap := levelCountP (35 * ell + 2)
  set cAux := Nat.clog 2 (auxIterRatioP (powNatSq35 (min (2 * h.subR) (2 ^ ell))) (35 * ell + 2) r_g)
  set hierWidth := hierWidthP ell (35 * ell + 2) r_g cAux
  have hcAux_eq : cAux = Nat.clog 2 (auxIterRatioP (2 ^ (35 * ell)) (35 * ell + 2) r_g) := by
    dsimp only [cAux]; rw [hB35_eq]
  have hhw_le' : hierWidth ≤ C_hp' * ls ^ d_hp := by
    dsimp only [hierWidth]; rw [hcAux_eq]; exact hhw_le.trans hpow_ell
  have hhb_le' : hierBudget ≤ C_hp' * ls ^ d_hp := hhb_le.trans hpow_ell
  have hqu_le' : quality ≤ C_hp' * ls ^ d_hp := hqu_le.trans hpow_ell
  have hlc_le' : overlap ≤ C_hp' * ls ^ d_hp := hlc_le.trans hpow_ell
  have hcAux_le' : cAux ≤ C_hp' * ls ^ d_hp := by rw [hcAux_eq]; exact hcAux_le.trans hpow_ell
  set big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + h.subR + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000
  set big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + h.subR + bs.1 + x.1.m + x.1.n + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000
  set eM := (P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * Nat.clog 2 big1 + 40) + 10
  set L1 := (P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * Nat.clog 2 big2 + 40) + 20
  set L2_raw := (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits +
    hierWidth + eFl + b_eval + 4 * Nat.clog 2 big2 + 40) + 20
  set L2 := if L1 ≤ L2_raw then L2_raw else L1
  have hout_tot_eq : out.2.2.2.2.2 = totalTape := by dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_L1_eq : out.2.2.1.1 = L1 := by dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have hout_L2_eq : out.2.2.2.1.1 = L2 := by dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
  have h7_big1 : (stepFinishPre P (stepLogs2Fn P (stepLogs1Fn inp))).2.2.2.1 = big1 := by
    dsimp only [stepFinishPre, stepLogs2Fn, stepLogs1Fn]; rw [hdrv]; rfl
  have h8_big2 : (stepFinishPre P (stepLogs2Fn P (stepLogs1Fn inp))).2.2.2.2.1 = big2 := by
    dsimp only [stepFinishPre, stepLogs2Fn, stepLogs1Fn]; rw [hdrv]; rfl
  clear_value hierWidth hierBudget quality overlap
  have hls_le_R : ls ≤ 2 * (x.1.R + 2) := by
    have hR2 : 2 ≤ x.1.R := (highData_R_bounds x).1
    have h1 : Nat.clog 2 x.1.R ≤ x.1.R := clog_le_self x.1.R
    change Nat.clog 2 x.1.R + 1 ≤ 2 * (x.1.R + 2); omega
  have hclog_ls : Nat.clog 2 ls ≤ ls := clog_le_self ls
  have hcBig1_le : Nat.clog 2 big1 ≤ C_cB1 * ls := by
    have hls_pow : ∀ k ≤ d_tape + d_hp', ls ^ k ≤ ls ^ (d_tape + d_hp') :=
      fun k hk => Nat.pow_le_pow_right hls1 hk
    have hsubR_le : h.subR ≤ (x.1.R + 2) ^ 12 := highSubR_le x
    have hhi : x.1.hi ≤ (x.1.R + 2) ^ 2 := x.2.hi_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have h8hi : 8 * x.1.hi * tps ≤ 1056 * (x.1.R + 2) ^ 5 := by
      calc 8 * x.1.hi * tps ≤ (8 * (x.1.R + 2) ^ 2) * (132 * (x.1.R + 2) ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 hhi) htps_le_poly
        _ = 1056 * (x.1.R + 2) ^ 5 := by ring
    have h2Ut : 2 * x.1.U * tps ≤ 264 * (x.1.R + 2) ^ 4 := by
      calc 2 * x.1.U * tps ≤ (2 * (x.1.R + 2)) * (132 * (x.1.R + 2) ^ 3) :=
            Nat.mul_le_mul (by omega) htps_le_poly
        _ = 264 * (x.1.R + 2) ^ 4 := by ring
    have hQ_le : bs.1 ≤ x.1.R + 2 := by
      change max 1 (max x.1.size x.1.degree) ≤ x.1.R + 2; omega
    set M := (C_tape + C_hp' + 1) * (x.1.R + 2) ^ 12 * ls ^ (d_tape + d_hp')
    have hB12 : 1 ≤ (x.1.R + 2) ^ 12 := Nat.one_le_pow _ _ (by omega)
    have hlsD : 1 ≤ ls ^ (d_tape + d_hp') := Nat.one_le_pow _ _ hls1
    have hM_ge : (x.1.R + 2) ^ 12 ≤ M := by
      dsimp only [M]
      have : 1 ≤ (C_tape + C_hp' + 1) * ls ^ (d_tape + d_hp') := Nat.mul_pos (by omega) hlsD
      calc (x.1.R + 2) ^ 12 = (x.1.R + 2) ^ 12 * 1 := (Nat.mul_one _).symm
        _ ≤ (x.1.R + 2) ^ 12 * ((C_tape + C_hp' + 1) * ls ^ (d_tape + d_hp')) := Nat.mul_le_mul_left _ this
        _ = M := by dsimp only [M]; ring
    have hbase_M : baseLen ≤ 3000 * M := by
      have : baseLen ≤ 3000 * (x.1.R + 2) ^ 10 := by omega
      have h10 : (x.1.R + 2) ^ 10 ≤ (x.1.R + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      exact this.trans (Nat.mul_le_mul_left 3000 (h10.trans hM_ge))
    have htot_M : totalTape ≤ 64 * M := by
      have h10 : (x.1.R + 2) ^ 10 ≤ (x.1.R + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      calc totalTape ≤ C_tape * PublicInput.size x * ls ^ d_tape := htotTape_le
        _ ≤ (C_tape + C_hp' + 1) * (64 * (x.1.R + 2) ^ 10) * ls ^ (d_tape + d_hp') :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) hsz_R) (hls_pow _ (by omega))
        _ ≤ (C_tape + C_hp' + 1) * (64 * (x.1.R + 2) ^ 12) * ls ^ (d_tape + d_hp') :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 h10))
        _ = 64 * M := by dsimp only [M]; ring
    have hhp_M : hierBudget + quality + overlap ≤ 3 * M := by
      have h1 : C_hp' * ls ^ d_hp ≤ M := by
        dsimp only [M]
        have : C_hp' * ls ^ d_hp ≤ (C_tape + C_hp' + 1) * 1 * ls ^ (d_tape + d_hp') := by
          rw [Nat.mul_one]; exact Nat.mul_le_mul (by omega) (hls_pow _ (by dsimp only [d_hp']; omega))
        exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB12))
      omega
    have hfuel_M : fuel ≤ 3000000 * M := by
      have h1 : ls ^ 2 ≤ M := by
        dsimp only [M]
        have : 1 * 1 * ls ^ 2 ≤ (C_tape + C_hp' + 1) * (x.1.R + 2) ^ 12 * ls ^ (d_tape + d_hp') :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hB12) (hls_pow 2 (by dsimp only [d_hp']; omega))
        simpa using this
      exact hfuel_le.trans (Nat.mul_le_mul_left 3000000 h1)
    have hreps_M : reps ≤ 25 * M := by
      have h1 : (P.a_hier + 16) * ls ≤ M := by
        dsimp only [M]
        have hpa : P.a_hier + 16 ≤ C_tape + C_hp' + 1 := by
          rw [hC_tape]
          have hpos : 1 ≤ 2500 * (P.C1 + 1) * (C_small + 1) ^ P.e1 :=
            Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.one_le_pow _ _ (by omega))
          have hle : P.a_hier + 16 ≤ (P.a_hier + 16) * (2500 * (P.C1 + 1) * (C_small + 1) ^ P.e1) :=
            Nat.le_mul_of_pos_right _ hpos
          have heq : (P.a_hier + 16) * (2500 * (P.C1 + 1) * (C_small + 1) ^ P.e1) =
              2500 * (P.C1 + 1) * (P.a_hier + 16) * (C_small + 1) ^ P.e1 := by ring
          omega
        have hls_p : ls ≤ ls ^ (d_tape + d_hp') := Nat.le_self_pow (by dsimp only [d_hp']; omega) ls
        have : (P.a_hier + 16) * 1 * ls ≤ (C_tape + C_hp' + 1) * (x.1.R + 2) ^ 12 * ls ^ (d_tape + d_hp') :=
          Nat.mul_le_mul (Nat.mul_le_mul hpa hB12) hls_p
        simpa using this
      have : reps ≤ 25 * ((P.a_hier + 16) * ls) := by rw [← mul_assoc]; omega
      exact this.trans (Nat.mul_le_mul_left 25 h1)
    have hrest_M : tps + h.subR + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000 ≤ 2500 * M := by
      have h1 : (x.1.R + 2) ≤ (x.1.R + 2) ^ 12 := Nat.le_self_pow (by decide) _
      have h3 : (x.1.R + 2) ^ 3 ≤ (x.1.R + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : (x.1.R + 2) ^ 4 ≤ (x.1.R + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      have h5 : (x.1.R + 2) ^ 5 ≤ (x.1.R + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
      have : tps + h.subR + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000 ≤
          2500 * (x.1.R + 2) ^ 12 := by omega
      exact this.trans (Nat.mul_le_mul_left 2500 hM_ge)
    have hbig1_le : big1 ≤ 4000000 * M := by dsimp only [big1]; omega
    have hcl1 := (Nat.clog_mono_right 2 hbig1_le).trans (clog_mul_le 4000000 M)
    have hcl4M : Nat.clog 2 4000000 ≤ 22 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by norm_num)
    have hclM : Nat.clog 2 M ≤ Nat.clog 2 (C_tape + C_hp' + 1) + 24 * ls + (d_tape + d_hp') * ls := by
      dsimp only [M]
      have h1 := clog_mul_le ((C_tape + C_hp' + 1) * (x.1.R + 2) ^ 12) (ls ^ (d_tape + d_hp'))
      have h2 := clog_mul_le (C_tape + C_hp' + 1) ((x.1.R + 2) ^ 12)
      have h3 := clog_pow_le (x.1.R + 2) 12
      have h4 := (clog_pow_le ls (d_tape + d_hp')).trans (Nat.mul_le_mul_left _ hclog_ls)
      omega
    rw [hC_cB1]
    have h0 : Nat.clog 2 (C_tape + C_hp' + 1) + 22 ≤ (Nat.clog 2 (C_tape + C_hp' + 1) + 22) * ls :=
      Nat.le_mul_of_pos_right _ hls1
    have h1 : (Nat.clog 2 (C_tape + C_hp' + 1) + d_tape + d_hp' + 46) * ls =
        (Nat.clog 2 (C_tape + C_hp' + 1) + 22) * ls + 24 * ls + (d_tape + d_hp') * ls := by ring
    have h2 : Nat.clog 2 (C_tape + C_hp' + 1) + d_tape + d_hp' + 46 ≤
        200 * (Nat.clog 2 (P.C1 + 1) + d_tape + d_hp' + Nat.clog 2 (C_tape + C_hp' + 1) + 20) := by omega
    have h3 := Nat.mul_le_mul_right ls h2
    omega
  have hcBig2_le : Nat.clog 2 big2 ≤ (C_cB1 + 4) * lx := by
    have hbig2_le : big2 ≤ 2 * big1 + xsLen := by
      have hmn_le : x.1.m + x.1.n ≤ h.subR := by
        change x.1.m + x.1.n ≤ 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU +
          2 * x.1.p * x.1.degree + 2 * x.1.size; omega
      have hsub_le_b1 : h.subR ≤ big1 := by
        have heq : big1 = h.subR + (baseLen + totalTape + hierBudget + quality + overlap +
            fuel + reps + tps + bs.1 + 8 * x.1.hi * tps + 2 * x.1.U * tps + 1000) := by
          dsimp only [big1]; ring
        rw [heq]; exact Nat.le_add_right _ _
      have hb2_eq : big2 = big1 + xsLen + (x.1.m + x.1.n) := by
        dsimp only [big1, big2]; ring
      rw [hb2_eq]
      have : x.1.m + x.1.n ≤ big1 := hmn_le.trans hsub_le_b1
      omega
    have hcl := (Nat.clog_mono_right 2 hbig2_le).trans (clog_add_le (2 * big1) xsLen)
    have hcl2 := clog_mul_le 2 big1
    have h2 : Nat.clog 2 2 = 1 := by decide
    have hcx : Nat.clog 2 xsLen ≤ Nat.clog 2 (xsLen + 1) := Nat.clog_mono_right 2 (Nat.le_succ _)
    have h1 : C_cB1 * ls ≤ C_cB1 * lx := Nat.mul_le_mul_left _ hls_lx
    have h2' : Nat.clog 2 (xsLen + 1) + 2 ≤ 4 * lx := by dsimp only [lx]; omega
    rw [Nat.add_mul]; omega
  have hcomb_ls : ell + unit + kappaBits + eFl + b_eval ≤ C_small * ls := by
    have hsum67 : ell + kappaBits + W_0 + 1 ≤ 67 * ls := by omega
    have hu : unit ≤ 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ls := by
      dsimp only [unit]
      have h1 : P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + (ell + kappaBits + W_0 + 1) ≤
          (P.C_w + 1) * (d_cut + 1) * (67 * ls) := by
        have ha : P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) ≤
            P.C_w * (d_cut + 1) * (67 * ls) := Nat.mul_le_mul_left _ hsum67
        have hb : ell + kappaBits + W_0 + 1 ≤ 1 * (d_cut + 1) * (67 * ls) := by
          rw [Nat.one_mul]
          exact hsum67.trans (Nat.le_mul_of_pos_left _ (by omega))
        have hdist : (P.C_w + 1) * (d_cut + 1) * (67 * ls) =
            P.C_w * (d_cut + 1) * (67 * ls) + 1 * (d_cut + 1) * (67 * ls) := by ring
        omega
      calc (d_cut + 1) * (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) +
            ell + kappaBits + W_0 + 1)
          ≤ (d_cut + 1) * ((P.C_w + 1) * (d_cut + 1) * (67 * ls)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ls := by ring
    have hefl2 : eFl ≤ 24 * (P.A_setup + 1) * (d_cut + 1) * ls := by
      dsimp only [eFl]
      calc P.A_setup * (d_cut + 1) * ell ≤ (P.A_setup + 1) * (d_cut + 1) * (24 * ls) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hell_le
        _ = 24 * (P.A_setup + 1) * (d_cut + 1) * ls := by ring
    have hfac1 : 1 ≤ (P.a_hier + 1) * (P.A_setup + 1) := Nat.mul_pos (by omega) (by omega)
    have hfac2 : d_cut + 1 ≤ (d_cut + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    have hfac3 : 1 ≤ (P.C_w + 1) * (P.a_hier + 1) := Nat.mul_pos (by omega) (by omega)
    set X := (P.C_w + 1) * (d_cut + 1) ^ 2 * (P.a_hier + 1) * (P.A_setup + 1)
    have ht1 : 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 ≤ 67 * X := by
      have := Nat.le_mul_of_pos_right (67 * (P.C_w + 1) * (d_cut + 1) ^ 2) hfac1
      calc _ ≤ 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 * ((P.a_hier + 1) * (P.A_setup + 1)) := this
        _ = 67 * X := by dsimp only [X]; ring
    have ht2 : 24 * (P.A_setup + 1) * (d_cut + 1) ≤ 24 * X := by
      calc 24 * (P.A_setup + 1) * (d_cut + 1) = (24 * (d_cut + 1)) * 1 * (P.A_setup + 1) := by ring
        _ ≤ (24 * (d_cut + 1) ^ 2) * ((P.C_w + 1) * (P.a_hier + 1)) * (P.A_setup + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 24 hfac2) hfac3)
        _ = 24 * X := by dsimp only [X]; ring
    have hbig : 67 * (P.C_w + 1) * (d_cut + 1) ^ 2 + 24 * (P.A_setup + 1) * (d_cut + 1) ≤
        500 * X := by omega
    have hbig_ls := Nat.mul_le_mul_right ls hbig
    have hrem : ell + kappaBits + b_eval ≤ 500 * ls := by omega
    have hX_eq : C_small * ls = 500 * X * ls + 500 * ls := by rw [hC_small]; dsimp only [X]; ring
    rw [Nat.add_mul] at hbig_ls
    omega
  have heM_le : eM ≤ C_eM * ls ^ d_eM := by
    have h1 : ls ≤ ls ^ d_eM := Nat.le_self_pow (by dsimp only [d_eM, d_hp']; omega) ls
    have h2 : ls ^ d_hp ≤ ls ^ d_eM := Nat.pow_le_pow_right hls1 (by dsimp only [d_eM, d_hp']; omega)
    have h3 : 1 ≤ ls ^ d_eM := Nat.one_le_pow _ _ hls1
    have hhw' : hierWidth ≤ C_hp' * ls ^ d_eM := hhw_le'.trans (Nat.mul_le_mul_left _ h2)
    have hsum : Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth +
        eFl + b_eval + 4 * Nat.clog 2 big1 + 40 ≤
        (Nat.clog 2 (P.C1 + 1) + C_small + C_hp' + 4 * C_cB1 + 100) * ls ^ d_eM := by
      have hcomb' : ell + unit + kappaBits + eFl + b_eval ≤ C_small * ls ^ d_eM :=
        hcomb_ls.trans (Nat.mul_le_mul_left _ h1)
      have hcb' : 4 * Nat.clog 2 big1 ≤ 4 * C_cB1 * ls ^ d_eM := by
        calc 4 * Nat.clog 2 big1 ≤ 4 * (C_cB1 * ls) := Nat.mul_le_mul_left 4 hcBig1_le
          _ = 4 * C_cB1 * ls := by ring
          _ ≤ 4 * C_cB1 * ls ^ d_eM := Nat.mul_le_mul_left _ h1
      have hcc : Nat.clog 2 (P.C1 + 1) + 40 ≤ (Nat.clog 2 (P.C1 + 1) + 100) * ls ^ d_eM :=
        (by omega : Nat.clog 2 (P.C1 + 1) + 40 ≤ Nat.clog 2 (P.C1 + 1) + 100).trans
          (Nat.le_mul_of_pos_right _ h3)
      have hdist : (Nat.clog 2 (P.C1 + 1) + C_small + C_hp' + 4 * C_cB1 + 100) * ls ^ d_eM =
          (Nat.clog 2 (P.C1 + 1) + 100) * ls ^ d_eM + C_small * ls ^ d_eM +
          C_hp' * ls ^ d_eM + 4 * C_cB1 * ls ^ d_eM := by ring
      omega
    dsimp only [eM]; rw [hC_eM]
    have hmul := Nat.mul_le_mul_left (P.e1 + 1) hsum
    have h10 : 10 ≤ 20 * ls ^ d_eM := (by decide : 10 ≤ 20).trans (Nat.le_mul_of_pos_right _ h3)
    have hdist : ((P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + C_small + C_hp' + 4 * C_cB1 + 100) + 20) * ls ^ d_eM =
        (P.e1 + 1) * ((Nat.clog 2 (P.C1 + 1) + C_small + C_hp' + 4 * C_cB1 + 100) * ls ^ d_eM) + 20 * ls ^ d_eM := by
      ring
    rw [hdist]; exact Nat.add_le_add hmul h10
  have hL1_le : L1 ≤ C_L1 * lx ^ d_L := by
    have hlx_pow1 : lx ≤ lx ^ d_L := Nat.le_self_pow (by dsimp only [d_L, d_eM, d_hp']; omega) lx
    have hls_pow_eM : ls ^ d_eM ≤ lx ^ d_L :=
      (Nat.pow_le_pow_left hls_lx d_eM).trans (Nat.pow_le_pow_right hlx1 (by dsimp only [d_L]; omega))
    have hls_pow_hp : ls ^ d_hp ≤ lx ^ d_L :=
      (Nat.pow_le_pow_left hls_lx d_hp).trans (Nat.pow_le_pow_right hlx1 (by dsimp only [d_L, d_eM, d_hp']; omega))
    have hlx_pos : 1 ≤ lx ^ d_L := Nat.one_le_pow _ _ hlx1
    have hsum : Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth +
        eFl + b_eval + 4 * Nat.clog 2 big2 + 40 ≤
        (Nat.clog 2 (P.C1_ex + 1) + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) * lx ^ d_L := by
      have h1 : eM ≤ C_eM * lx ^ d_L := heM_le.trans (Nat.mul_le_mul_left _ hls_pow_eM)
      have h2 : ell + unit + kappaBits + eFl + b_eval ≤ C_small * lx ^ d_L :=
        hcomb_ls.trans (Nat.mul_le_mul_left _ (hls_lx.trans hlx_pow1))
      have h3 : hierWidth ≤ C_hp' * lx ^ d_L := hhw_le'.trans (Nat.mul_le_mul_left _ hls_pow_hp)
      have h4 : 4 * Nat.clog 2 big2 ≤ (4 * C_cB1 + 16) * lx ^ d_L := by
        calc 4 * Nat.clog 2 big2 ≤ 4 * ((C_cB1 + 4) * lx) := Nat.mul_le_mul_left 4 hcBig2_le
          _ = (4 * C_cB1 + 16) * lx := by ring
          _ ≤ (4 * C_cB1 + 16) * lx ^ d_L := Nat.mul_le_mul_left _ hlx_pow1
      have h5 : Nat.clog 2 (P.C1_ex + 1) + 40 ≤ (Nat.clog 2 (P.C1_ex + 1) + 184) * lx ^ d_L :=
        (by omega : Nat.clog 2 (P.C1_ex + 1) + 40 ≤ Nat.clog 2 (P.C1_ex + 1) + 184).trans
          (Nat.le_mul_of_pos_right _ hlx_pos)
      have hdist : (Nat.clog 2 (P.C1_ex + 1) + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) * lx ^ d_L =
          (Nat.clog 2 (P.C1_ex + 1) + 184) * lx ^ d_L + C_eM * lx ^ d_L + C_small * lx ^ d_L +
          C_hp' * lx ^ d_L + (4 * C_cB1 + 16) * lx ^ d_L := by ring
      omega
    dsimp only [L1]; rw [hC_L1]
    have hmul := Nat.mul_le_mul_left (P.d1_ex + 1) hsum
    have h20 : 20 ≤ 40 * lx ^ d_L := (by decide : 20 ≤ 40).trans (Nat.le_mul_of_pos_right _ hlx_pos)
    have hdist : ((P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) + 40) *
        lx ^ d_L =
        (P.d1_ex + 1) * ((Nat.clog 2 (P.C1_ex + 1) + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) * lx ^ d_L) +
        40 * lx ^ d_L := by ring
    rw [hdist]; exact Nat.add_le_add hmul h20
  have hCL1_le_CL : C_L1 ≤ C_L := by
    rw [hC_L]
    have h1 : C_L1 ≤ (P.d2_ex + 1) * C_L1 := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (P.d2_ex + 1) * C_L1 ≤
        (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hL2_le : L2 ≤ C_L * lx ^ d_L := by
    have hraw : L2_raw ≤ C_L * lx ^ d_L := by
      have hlx_pow1 : lx ≤ lx ^ d_L := Nat.le_self_pow (by dsimp only [d_L, d_eM, d_hp']; omega) lx
      have hls_pow_eM : ls ^ d_eM ≤ lx ^ d_L :=
        (Nat.pow_le_pow_left hls_lx d_eM).trans (Nat.pow_le_pow_right hlx1 (by dsimp only [d_L]; omega))
      have hls_pow_hp : ls ^ d_hp ≤ lx ^ d_L :=
        (Nat.pow_le_pow_left hls_lx d_hp).trans (Nat.pow_le_pow_right hlx1 (by dsimp only [d_L, d_eM, d_hp']; omega))
      have hlx_pos : 1 ≤ lx ^ d_L := Nat.one_le_pow _ _ hlx1
      have hsum : Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits + hierWidth +
          eFl + b_eval + 4 * Nat.clog 2 big2 + 40 ≤
          (Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) * lx ^ d_L := by
        have h1 : eM ≤ C_eM * lx ^ d_L := heM_le.trans (Nat.mul_le_mul_left _ hls_pow_eM)
        have h2 : ell + unit + kappaBits + eFl + b_eval ≤ C_small * lx ^ d_L :=
          hcomb_ls.trans (Nat.mul_le_mul_left _ (hls_lx.trans hlx_pow1))
        have h3 : hierWidth ≤ C_hp' * lx ^ d_L := hhw_le'.trans (Nat.mul_le_mul_left _ hls_pow_hp)
        have h4 : 4 * Nat.clog 2 big2 ≤ (4 * C_cB1 + 16) * lx ^ d_L := by
          calc 4 * Nat.clog 2 big2 ≤ 4 * ((C_cB1 + 4) * lx) := Nat.mul_le_mul_left 4 hcBig2_le
            _ = (4 * C_cB1 + 16) * lx := by ring
            _ ≤ (4 * C_cB1 + 16) * lx ^ d_L := Nat.mul_le_mul_left _ hlx_pow1
        have h5 : Nat.clog 2 (P.C2_ex + 1) + 40 ≤ (Nat.clog 2 (P.C2_ex + 1) + 184) * lx ^ d_L :=
          (by omega : Nat.clog 2 (P.C2_ex + 1) + 40 ≤ Nat.clog 2 (P.C2_ex + 1) + 184).trans
            (Nat.le_mul_of_pos_right _ hlx_pos)
        have hdist : (Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' + 4 * C_cB1 + 200) * lx ^ d_L =
            (Nat.clog 2 (P.C2_ex + 1) + 184) * lx ^ d_L + C_L1 * lx ^ d_L + C_eM * lx ^ d_L +
            C_small * lx ^ d_L + C_hp' * lx ^ d_L + (4 * C_cB1 + 16) * lx ^ d_L := by ring
        omega
      dsimp only [L2_raw]; rw [hC_L]
      have hmul := Nat.mul_le_mul_left (P.d2_ex + 1) hsum
      have h20 : 20 ≤ 40 * lx ^ d_L := (by decide : 20 ≤ 40).trans (Nat.le_mul_of_pos_right _ hlx_pos)
      have hdist : ((P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' +
          4 * C_cB1 + 200) + 40) * lx ^ d_L =
          (P.d2_ex + 1) * ((Nat.clog 2 (P.C2_ex + 1) + C_L1 + C_eM + C_small + C_hp' +
            4 * C_cB1 + 200) * lx ^ d_L) + 40 * lx ^ d_L := by ring
      rw [hdist]; exact Nat.add_le_add hmul h20
    dsimp only [L2]; split_ifs
    · exact hraw
    · exact hL1_le.trans (Nat.mul_le_mul_right _ hCL1_le_CL)
  have hgoal_tot : out.2.2.2.2.2 ≤ C_tape * PublicInput.size x * ls ^ d_tape := by
    rw [hout_tot_eq]; exact htotTape_le
  have hgoal_L1 : out.2.2.1.1 ≤ C_L * lx ^ d_L := by
    rw [hout_L1_eq]; exact hL1_le.trans (Nat.mul_le_mul_right _ hCL1_le_CL)
  have hgoal_L2 : out.2.2.2.1.1 ≤ C_L * lx ^ d_L := by
    rw [hout_L2_eq]; exact hL2_le
  clear_value big1 big2 eM L1 L2_raw L2
  have hgoal_cost : (highScheduleRegion P).plan.cost inp ≤ C_s * lx ^ d_s := by
    have hcost := highScheduleRegion_cost_le P inp
    dsimp only at hcost
    have h1 : (stepLogs1Fn inp).1.2.2.2.2.1 = h.subR := by
      dsimp only [stepLogs1Fn]; rw [hdrv]
    have h2 : (stepLogs1Fn inp).1.2.2.2.2.2 = interiorDenom x.1 := by
      dsimp only [stepLogs1Fn]; rw [hdrv]
    have h3 : (stepLogs1Fn inp).1.2.2.1 = highSubU x.1 := by
      dsimp only [stepLogs1Fn]; rw [hdrv]
    have h4 : (stepLogs1Fn inp).2.1.1 = ell := by
      dsimp only [stepLogs1Fn]; rw [hdrv]
    have h5 : (stepLogs1Fn inp).2.1.2.1 = min (2 * h.subR) (2 ^ ell) := by
      dsimp only [stepLogs1Fn]; rw [hdrv]
    have h6 : (stepLogs1Fn inp).2.1.2.2.2 = tps := rfl
    rw [h1, h2, h3, h4, h5, h6, h7_big1, h8_big2] at hcost
    change (highScheduleRegion P).plan.cost inp ≤
        2 * (h.subR.log2 + (32 * x.1.hi * x.1.p + 1).log2 + (bs.1 + 1).log2 + (x.1.p + 1).log2 +
          (x.1.U + 1).log2 + (64 * x.1.K + 1).log2 + (x.1.m + 1).log2 +
          (interiorDenom x.1 + 1).log2 + (highSubU x.1 + 1).log2 +
          ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
            x.1.p * x.1.p + 2).log2 +
          (2 * x.1.U / x.1.eps + 1).log2 +
          (auxIterRatioP (powNatSq35 (min (2 * h.subR) (2 ^ ell))) (35 * ell + 2)
            (gameExponent (P.a_hier + 1))).log2 +
          big1.log2 + big2.log2 + (2 * h.subR).log2 + (128 * x.1.hi * x.1.p + 4).log2 +
          (4 * (2 * x.1.U / x.1.eps + 1) + 2).log2) + P.e1 + P.e2 + 350 at hcost
    have hl_le : ∀ n : ℕ, n.log2 ≤ Nat.clog 2 n := log2_le_clog
    have hl_subR : h.subR.log2 ≤ 24 * ls := (hl_le _).trans hell_le
    have hl_2subR : (2 * h.subR).log2 ≤ 25 * ls := by
      have h2c : Nat.clog 2 2 = 1 := by decide
      have hcl := clog_mul_le 2 h.subR
      exact (hl_le _).trans (by omega)
    have hl_32hp : (32 * x.1.hi * x.1.p + 1).log2 ≤ 8 * ls := (hl_le _).trans (by omega)
    have hl_128hp : (128 * x.1.hi * x.1.p + 4).log2 ≤ 12 * ls := by
      have harg : 128 * x.1.hi * x.1.p + 4 ≤ 4 * (32 * x.1.hi * x.1.p + 1) := by
        rw [show 4 * (32 * x.1.hi * x.1.p + 1) = 128 * x.1.hi * x.1.p + 4 by ring]
      have hcl := (Nat.clog_mono_right 2 harg).trans (clog_mul_le 4 _)
      have h4' : Nat.clog 2 4 = 2 := by decide
      exact (hl_le _).trans (by omega)
    have hl_Wext : ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
        x.1.p * x.1.p + 2).log2 ≤ 20 * ls := (hl_le _).trans (by dsimp only [W_ext] at hWext_le; omega)
    have hl_rat : (2 * x.1.U / x.1.eps + 1).log2 ≤ 4 * ls := by
      have harg : 2 * x.1.U / x.1.eps + 1 ≤ 2 * x.1.U + 1 := by
        have := Nat.div_le_self (2 * x.1.U) x.1.eps; omega
      have harg2 : 2 * x.1.U + 1 ≤ 2 * (x.1.R + 2) := by omega
      have hcl := (Nat.clog_mono_right 2 (harg.trans harg2)).trans (clog_mul_le 2 _)
      have h2' : Nat.clog 2 2 = 1 := by decide
      exact (hl_le _).trans (by omega)
    have hl_4rat : (4 * (2 * x.1.U / x.1.eps + 1) + 2).log2 ≤ 8 * ls := by
      have harg : 4 * (2 * x.1.U / x.1.eps + 1) + 2 ≤ 16 * (x.1.R + 2) := by
        have := Nat.div_le_self (2 * x.1.U) x.1.eps; omega
      have hcl := (Nat.clog_mono_right 2 harg).trans (clog_mul_le 16 _)
      have h16' : Nat.clog 2 16 = 4 := by decide
      exact (hl_le _).trans (by omega)
    have hl_aux : (auxIterRatioP (powNatSq35 (min (2 * h.subR) (2 ^ ell))) (35 * ell + 2)
        (gameExponent (P.a_hier + 1))).log2 ≤ C_hp' * ls ^ d_hp := (hl_le _).trans hcAux_le'
    have hl_b1 : big1.log2 ≤ C_cB1 * ls := (hl_le _).trans hcBig1_le
    have hl_b2 : big2.log2 ≤ (C_cB1 + 4) * lx := (hl_le _).trans hcBig2_le
    have hlx_pow1 : lx ≤ lx ^ d_s := Nat.le_self_pow (by dsimp only [d_s, d_hp']; omega) lx
    have hls_pow_hp : ls ^ d_hp ≤ lx ^ d_s :=
      (Nat.pow_le_pow_left hls_lx d_hp).trans (Nat.pow_le_pow_right hlx1 (by dsimp only [d_s, d_hp']; omega))
    have hlx_pos : 1 ≤ lx ^ d_s := Nat.one_le_pow _ _ hlx1
    have haux_lx : C_hp' * ls ^ d_hp ≤ C_hp' * lx ^ d_s := Nat.mul_le_mul_left _ hls_pow_hp
    have hb1_lx : C_cB1 * ls ≤ C_cB1 * lx ^ d_s := Nat.mul_le_mul_left _ (hls_lx.trans hlx_pow1)
    have hb2_lx : (C_cB1 + 4) * lx ≤ (C_cB1 + 4) * lx ^ d_s := Nat.mul_le_mul_left _ hlx_pow1
    have hsum_logs :
        (h.subR.log2 + (32 * x.1.hi * x.1.p + 1).log2 + (bs.1 + 1).log2 + (x.1.p + 1).log2 +
         (x.1.U + 1).log2 + (64 * x.1.K + 1).log2 + (x.1.m + 1).log2 +
         (interiorDenom x.1 + 1).log2 + (highSubU x.1 + 1).log2 +
         ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
           x.1.p * x.1.p + 2).log2 +
         (2 * x.1.U / x.1.eps + 1).log2 +
         (auxIterRatioP (powNatSq35 (min (2 * h.subR) (2 ^ ell))) (35 * ell + 2)
           (gameExponent (P.a_hier + 1))).log2 +
         big1.log2 + big2.log2 + (2 * h.subR).log2 + (128 * x.1.hi * x.1.p + 4).log2 +
         (4 * (2 * x.1.U / x.1.eps + 1) + 2).log2) ≤
        (2 * C_cB1 + C_hp' + 200) * lx ^ d_s := by
      have hls_lx' : ls ≤ lx ^ d_s := hls_lx.trans hlx_pow1
      have hQ' : (bs.1 + 1).log2 ≤ 2 * ls := (hl_le _).trans hcQ_le
      have hP' : (x.1.p + 1).log2 ≤ 2 * ls := (hl_le _).trans hcP_le
      have hU' : (x.1.U + 1).log2 ≤ 2 * ls := (hl_le _).trans hcU_le
      have hK' : (64 * x.1.K + 1).log2 ≤ 6 * ls := (hl_le _).trans hcK_le
      have hM' : (x.1.m + 1).log2 ≤ 2 * ls := (hl_le _).trans hcM_le
      have hI' : (interiorDenom x.1 + 1).log2 ≤ 32 * ls := (hl_le _).trans hcInt_le
      have hSU' : (highSubU x.1 + 1).log2 ≤ 25 * ls := (hl_le _).trans hcSubU_le
      have h196 : 196 * ls + 4 * lx ^ d_s ≤ 200 * lx ^ d_s := by
        have := Nat.mul_le_mul_left 196 hls_lx'; omega
      have hdist : (2 * C_cB1 + C_hp' + 200) * lx ^ d_s =
          C_cB1 * lx ^ d_s + C_cB1 * lx ^ d_s + C_hp' * lx ^ d_s + 200 * lx ^ d_s := by ring
      have hdist2 : (C_cB1 + 4) * lx ^ d_s = C_cB1 * lx ^ d_s + 4 * lx ^ d_s := by ring
      omega
    have hconst : P.e1 + P.e2 + 350 ≤ (P.e1 + P.e2 + 350) * lx ^ d_s := Nat.le_mul_of_pos_right _ hlx_pos
    have hfin : 2 * ((2 * C_cB1 + C_hp' + 200) * lx ^ d_s) + (P.e1 + P.e2 + 350) * lx ^ d_s ≤
        C_s * lx ^ d_s := by
      rw [hC_s]
      have hcoeff : 2 * (2 * C_cB1 + C_hp' + 200) + (P.e1 + P.e2 + 350) ≤
          500 * (C_cB1 + C_hp' + P.e1 + P.e2 + 400) :=
        (fun a b c d : ℕ => (by omega : 2 * (2 * a + b + 200) + (c + d + 350) ≤ 500 * (a + b + c + d + 400)))
          C_cB1 C_hp' P.e1 P.e2
      have hlhs : 2 * ((2 * C_cB1 + C_hp' + 200) * lx ^ d_s) + (P.e1 + P.e2 + 350) * lx ^ d_s =
          (2 * (2 * C_cB1 + C_hp' + 200) + (P.e1 + P.e2 + 350)) * lx ^ d_s := by ring
      rw [hlhs]
      exact Nat.mul_le_mul_right _ hcoeff
    have hcost' : (highScheduleRegion P).plan.cost inp ≤
        2 * (h.subR.log2 + (32 * x.1.hi * x.1.p + 1).log2 + (bs.1 + 1).log2 + (x.1.p + 1).log2 +
          (x.1.U + 1).log2 + (64 * x.1.K + 1).log2 + (x.1.m + 1).log2 +
          (interiorDenom x.1 + 1).log2 + (highSubU x.1 + 1).log2 +
          ((if 8 * x.1.hi ≤ 2 * x.1.U then 2 * x.1.U else 8 * x.1.hi) * tps +
            x.1.p * x.1.p + 2).log2 +
          (2 * x.1.U / x.1.eps + 1).log2 +
          (auxIterRatioP (powNatSq35 (min (2 * h.subR) (2 ^ ell))) (35 * ell + 2)
            (gameExponent (P.a_hier + 1))).log2 +
          big1.log2 + big2.log2 + (2 * h.subR).log2 + (128 * x.1.hi * x.1.p + 4).log2 +
          (4 * (2 * x.1.U / x.1.eps + 1) + 2).log2) + (P.e1 + P.e2 + 350) := by
      have hassoc : ∀ a b c d : ℕ, a + b + c + d = a + (b + c + d) := fun a b c d => by omega
      rw [hassoc] at hcost
      exact hcost
    exact hcost'.trans ((Nat.add_le_add (Nat.mul_le_mul_left 2 hsum_logs) hconst).trans hfin)
  -- Clear heavy hierarchy/width/log `set`s and unused constants before bounding `T1` and `T2`!
  clear_value d_hp' d_eM d_L d_s
  clear hL2_le hCL1_le_CL hL1_le heM_le hcomb_ls hcBig2_le hcBig1_le hclog_ls hls_le_R
    hhw_le' hhb_le' hqu_le' hlc_le' hcAux_le' hcAux_eq hpow_ell hell1_le
    hhb_le hqu_le hlc_le hcAux_le hhw_le heFl_le hB35_eq hB_eq
    hout_tot_eq hout_L1_eq hout_L2_eq h7_big1 h8_big2
    L2 L2_raw L1 eM big2 big1 hierWidth cAux overlap quality hierBudget eFl
    hC_hp' hC_cB1 hC_eM hC_L1 hC_L hC_s C_hp' d_hp' C_cB1 C_eM d_eM C_L1 C_hp d_hp hhp
  -- 3. `T1` and `T2` bounds
  have h3100_Csmall : 3100 ≤ 8 * (C_small + 1) := by rw [hC_small]; omega
  have hCTq_def : C_Tq = 12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) + 40 := hC_Tq
  have hCTq_7 : C_Tq + 7 ≤ 2 * (C_Tq + 1) := by rw [hCTq_def]; omega
  have hCTq_300 : 16 * C_Tq + 370 ≤ 300 * (C_Tq + 1) := by rw [hCTq_def]; omega
  set k := blockArity x.1.block
  set tBase := x.1.size + k + Nat.clog 2 (x.1.p + 1) + 1
  set T_q1 := P.A_clip * tBase * (2 * P.C1 * smallSum + Nat.clog 2 (bs.1 + 1) + 1)
  set T_q2 := P.A_clip * tBase * (2 * P.C2 * smallSum + Nat.clog 2 (bs.1 + 1) + 1)
  set T_eval := P.A_clip * tBase * (b_eval + W_eval + Nat.clog 2 (bs.1 + 1) + 1)
  have htBase_le : tBase ≤ 2 * (x.1.size + k + Nat.clog 2 x.1.p + 1) := by
    have h1 : Nat.clog 2 (x.1.p + 1) ≤ Nat.clog 2 x.1.p + 1 := by
      have : x.1.p + 1 ≤ 2 * x.1.p := by omega
      have h2 := (Nat.clog_mono_right 2 this).trans (clog_mul_le 2 x.1.p)
      have h3 : Nat.clog 2 2 = 1 := by decide
      omega
    dsimp only [tBase]; omega
  have hTq1_le : T_q1 ≤ C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
    have hfac : 2 * P.C1 * smallSum + Nat.clog 2 (bs.1 + 1) + 1 ≤
        (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4) * ls := by
      have : 2 * P.C1 * smallSum ≤ 2 * (P.C1 + P.C2 + 1) * (C_small + 1) * ls := by
        calc 2 * P.C1 * smallSum ≤ 2 * (P.C1 + P.C2 + 1) * (C_small * ls) :=
              Nat.mul_le_mul (by omega) hss_le
          _ ≤ 2 * (P.C1 + P.C2 + 1) * ((C_small + 1) * ls) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = 2 * (P.C1 + P.C2 + 1) * (C_small + 1) * ls := by ring
      rw [Nat.add_mul]; omega
    dsimp only [T_q1]
    calc P.A_clip * tBase * _
        ≤ (P.A_clip + 1) * (2 * (x.1.size + k + Nat.clog 2 x.1.p + 1)) *
            ((2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4) * ls) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) htBase_le) hfac
      _ = (2 * (P.A_clip + 1) * (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4)) *
            (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by ring
      _ ≤ C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          rw [hCTq_def]
          have hpos : 1 ≤ (P.C1 + P.C2 + 1) * (C_small + 1) := Nat.mul_pos (by omega) (by omega)
          have hinner : 2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4 ≤
              6 * ((P.C1 + P.C2 + 1) * (C_small + 1)) := by rw [mul_assoc 2]; omega
          calc 2 * (P.A_clip + 1) * (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4)
              ≤ 2 * (P.A_clip + 1) * (6 * ((P.C1 + P.C2 + 1) * (C_small + 1))) :=
                Nat.mul_le_mul_left _ hinner
            _ = 12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) := by ring
            _ ≤ _ := Nat.le_add_right _ 40
  have hTq2_le : T_q2 ≤ C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
    have hfac : 2 * P.C2 * smallSum + Nat.clog 2 (bs.1 + 1) + 1 ≤
        (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4) * ls := by
      have : 2 * P.C2 * smallSum ≤ 2 * (P.C1 + P.C2 + 1) * (C_small + 1) * ls := by
        calc 2 * P.C2 * smallSum ≤ 2 * (P.C1 + P.C2 + 1) * (C_small * ls) :=
              Nat.mul_le_mul (by omega) hss_le
          _ ≤ 2 * (P.C1 + P.C2 + 1) * ((C_small + 1) * ls) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = 2 * (P.C1 + P.C2 + 1) * (C_small + 1) * ls := by ring
      rw [Nat.add_mul]; omega
    dsimp only [T_q2]
    calc P.A_clip * tBase * _
        ≤ (P.A_clip + 1) * (2 * (x.1.size + k + Nat.clog 2 x.1.p + 1)) *
            ((2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4) * ls) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) htBase_le) hfac
      _ = (2 * (P.A_clip + 1) * (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4)) *
            (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by ring
      _ ≤ C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          rw [hCTq_def]
          have hpos : 1 ≤ (P.C1 + P.C2 + 1) * (C_small + 1) := Nat.mul_pos (by omega) (by omega)
          have hinner : 2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4 ≤
              6 * ((P.C1 + P.C2 + 1) * (C_small + 1)) := by rw [mul_assoc 2]; omega
          calc 2 * (P.A_clip + 1) * (2 * (P.C1 + P.C2 + 1) * (C_small + 1) + 4)
              ≤ 2 * (P.A_clip + 1) * (6 * ((P.C1 + P.C2 + 1) * (C_small + 1))) :=
                Nat.mul_le_mul_left _ hinner
            _ = 12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) := by ring
            _ ≤ _ := Nat.le_add_right _ 40
  have hTeval_le : T_eval ≤ 16 * C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
    have hfac : b_eval + W_eval + Nat.clog 2 (bs.1 + 1) + 1 ≤ 3100 * ls := by omega
    dsimp only [T_eval]
    calc P.A_clip * tBase * _
        ≤ (P.A_clip + 1) * (2 * (x.1.size + k + Nat.clog 2 x.1.p + 1)) * (8 * (C_small + 1) * ls) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) htBase_le)
            (hfac.trans (Nat.mul_le_mul_right ls h3100_Csmall))
      _ = (16 * (P.A_clip + 1) * (C_small + 1)) * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by ring
      _ ≤ (16 * C_Tq) * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          rw [hCTq_def]
          have hle : (P.A_clip + 1) * (C_small + 1) ≤
              (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) := by
            calc (P.A_clip + 1) * (C_small + 1) = (P.A_clip + 1) * 1 * (C_small + 1) := by ring
              _ ≤ (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          have h16 := Nat.mul_le_mul_left 16 hle
          have h12 : 16 * ((P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1)) ≤
              16 * (12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) + 40) := by
            apply Nat.mul_le_mul_left 16
            have h12a : (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) ≤
                12 * ((P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1)) :=
              Nat.le_mul_of_pos_left _ (by decide)
            have h12b : 12 * ((P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1)) =
                12 * (P.A_clip + 1) * (P.C1 + P.C2 + 1) * (C_small + 1) := by ring
            rw [h12b] at h12a
            exact h12a.trans (Nat.le_add_right _ 40)
          calc 16 * (P.A_clip + 1) * (C_small + 1) = 16 * ((P.A_clip + 1) * (C_small + 1)) := by ring
            _ ≤ _ := h16.trans h12
  have hKT_sz : x.1.K * (1 + (x.1.size + k + Nat.clog 2 x.1.p + 1)) ≤ PublicInput.size x := by
    change x.1.K * (1 + (x.1.size + k + Nat.clog 2 x.1.p + 1)) ≤
      (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + (x.1.size + k + Nat.clog 2 x.1.p + 1)) +
        x.1.K * (1 + (x.1.size + k + Nat.clog 2 x.1.p + 1)) + 1) *
      x.1.powerDegree * (Nat.sqrt (x.1.U / x.1.eps) + 1)
    have hpd1 : 1 ≤ x.1.powerDegree := Nat.mul_pos hp1 hd1
    have hfac1 : 1 ≤ x.1.powerDegree * (Nat.sqrt (x.1.U / x.1.eps) + 1) := Nat.mul_pos hpd1 (by omega)
    rw [mul_assoc]
    exact (by omega : x.1.K * (1 + _) ≤ _).trans (Nat.le_mul_of_pos_right _ hfac1)
  have hKTeval_le : x.1.K * (T_eval + 10 * b_eval + 70) ≤ 300 * (C_Tq + 1) * PublicInput.size x * ls := by
    have hK_sz' : x.1.K * (x.1.size + k + Nat.clog 2 x.1.p + 1) ≤ PublicInput.size x :=
      (Nat.mul_le_mul_left x.1.K (by omega)).trans hKT_sz
    have h1 : x.1.K * T_eval ≤ 16 * C_Tq * PublicInput.size x * ls := by
      calc x.1.K * T_eval ≤ x.1.K * (16 * C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls) :=
            Nat.mul_le_mul_left _ hTeval_le
        _ = 16 * C_Tq * (x.1.K * (x.1.size + k + Nat.clog 2 x.1.p + 1)) * ls := by ring
        _ ≤ 16 * C_Tq * PublicInput.size x * ls :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_sz')
    have h2 : x.1.K * (10 * b_eval + 70) ≤ 370 * PublicInput.size x * ls := by
      have : 10 * b_eval + 70 ≤ 370 * ls := by omega
      calc x.1.K * (10 * b_eval + 70) ≤ PublicInput.size x * (370 * ls) :=
            Nat.mul_le_mul hK_sz this
        _ = 370 * PublicInput.size x * ls := by ring
    calc x.1.K * (T_eval + 10 * b_eval + 70)
        = x.1.K * T_eval + x.1.K * (10 * b_eval + 70) := by rw [Nat.add_assoc, Nat.mul_add]
      _ ≤ 16 * C_Tq * PublicInput.size x * ls + 370 * PublicInput.size x * ls := Nat.add_le_add h1 h2
      _ = (16 * C_Tq + 370) * (PublicInput.size x * ls) := by ring
      _ ≤ 300 * (C_Tq + 1) * (PublicInput.size x * ls) := Nat.mul_le_mul_right _ hCTq_300
      _ = 300 * (C_Tq + 1) * PublicInput.size x * ls := by ring
  have hKTq2_le : x.1.K * (1 + T_q2) ≤ (C_Tq + 1) * PublicInput.size x * ls := by
    have hK_sz' : x.1.K * (x.1.size + k + Nat.clog 2 x.1.p + 1) ≤ PublicInput.size x :=
      (Nat.mul_le_mul_left x.1.K (by omega)).trans hKT_sz
    have h1 : x.1.K * T_q2 ≤ C_Tq * PublicInput.size x * ls := by
      calc x.1.K * T_q2 ≤ x.1.K * (C_Tq * (x.1.size + k + Nat.clog 2 x.1.p + 1) * ls) :=
            Nat.mul_le_mul_left _ hTq2_le
        _ = C_Tq * (x.1.K * (x.1.size + k + Nat.clog 2 x.1.p + 1)) * ls := by ring
        _ ≤ C_Tq * PublicInput.size x * ls :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_sz')
    have h2 : x.1.K ≤ PublicInput.size x * ls := hK_sz.trans (Nat.le_mul_of_pos_right _ hls1)
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hcs_le : bs.2.1.length + bs.2.2.length + 1 ≤ 3 * PublicInput.size x := by
    have hdir : bs.2.1.length = x.1.K := highCircuitStore_dir_length x.1.toCircData
    have hrow : bs.2.2.length ≤ x.1.K * x.1.size := highCircuitStore_rows_length x.1.toCircData
    omega
  have hsp1 : smallSum ^ P.e1 ≤ (C_small + 1) ^ P.e1 * ls ^ P.e1 := by
    calc smallSum ^ P.e1 ≤ ((C_small + 1) * ls) ^ P.e1 :=
          Nat.pow_le_pow_left (hss_le.trans (Nat.mul_le_mul_right _ (by omega))) _
      _ = (C_small + 1) ^ P.e1 * ls ^ P.e1 := by rw [mul_pow]
  have hsp2 : smallSum ^ P.e2 ≤ (C_small + 1) ^ P.e2 * ls ^ P.e2 := by
    calc smallSum ^ P.e2 ≤ ((C_small + 1) * ls) ^ P.e2 :=
          Nat.pow_le_pow_left (hss_le.trans (Nat.mul_le_mul_right _ (by omega))) _
      _ = (C_small + 1) ^ P.e2 * ls ^ P.e2 := by rw [mul_pow]
  have hcore_mult : (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
      (x.1.p * x.1.degree) * (sqrtS + 1) ≤ 8 * (C_Tq + 1) * PublicInput.size x * ls := by
    set T0 := x.1.size + k + Nat.clog 2 x.1.p + 1
    have hinner : x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1 ≤
        (C_Tq + 1) * ls * (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T0) + x.1.K * (1 + T0) + 1) := by
      have h1 : k * k + T_q1 ≤ (C_Tq + 1) * ls * (k ^ 2 + T0) := by
        rw [pow_two]
        have : k * k ≤ (C_Tq + 1) * ls * (k * k) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hls1)
        have : T_q1 ≤ (C_Tq + 1) * ls * T0 := by
          calc T_q1 ≤ C_Tq * T0 * ls := hTq1_le
            _ ≤ (C_Tq + 1) * T0 * ls := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            _ = (C_Tq + 1) * ls * T0 := by ring
        rw [Nat.mul_add]; omega
      have h2 : 1 + T_q1 ≤ (C_Tq + 1) * ls * (1 + T0) := by
        have : 1 ≤ (C_Tq + 1) * ls := Nat.mul_pos (by omega) hls1
        have : T_q1 ≤ (C_Tq + 1) * ls * T0 := by
          calc T_q1 ≤ C_Tq * T0 * ls := hTq1_le
            _ ≤ (C_Tq + 1) * T0 * ls := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            _ = (C_Tq + 1) * ls * T0 := by ring
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h3 : x.1.m * (k * k) * (k * k + T_q1) ≤
          (C_Tq + 1) * ls * (x.1.m * k ^ 2 * (k ^ 2 + T0)) := by
        rw [pow_two] at h1 ⊢
        calc x.1.m * (k * k) * (k * k + T_q1) ≤ x.1.m * (k * k) * ((C_Tq + 1) * ls * (k * k + T0)) :=
              Nat.mul_le_mul_left _ h1
          _ = (C_Tq + 1) * ls * (x.1.m * (k * k) * (k * k + T0)) := by ring
      have h4 : x.1.K * (1 + T_q1) ≤ (C_Tq + 1) * ls * (x.1.K * (1 + T0)) := by
        calc x.1.K * (1 + T_q1) ≤ x.1.K * ((C_Tq + 1) * ls * (1 + T0)) := Nat.mul_le_mul_left _ h2
          _ = (C_Tq + 1) * ls * (x.1.K * (1 + T0)) := by ring
      have h5 : x.1.n + 1 ≤ (C_Tq + 1) * ls * (x.1.n + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hls1)
      have hdist : (C_Tq + 1) * ls * (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T0) + x.1.K * (1 + T0) + 1) =
          (C_Tq + 1) * ls * (x.1.n + 1) + (C_Tq + 1) * ls * (x.1.m * k ^ 2 * (k ^ 2 + T0)) +
          (C_Tq + 1) * ls * (x.1.K * (1 + T0)) := by ring
      omega
    calc _ ≤ ((C_Tq + 1) * ls * (x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T0) + x.1.K * (1 + T0) + 1)) *
          x.1.powerDegree * (8 * (Nat.sqrt (x.1.U / x.1.eps) + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hinner) hsqrtS_le
      _ = 8 * (C_Tq + 1) * ((x.1.n + x.1.m * k ^ 2 * (k ^ 2 + T0) + x.1.K * (1 + T0) + 1) *
          x.1.powerDegree * (Nat.sqrt (x.1.U / x.1.eps) + 1)) * ls := by ring
      _ = 8 * (C_Tq + 1) * PublicInput.size x * ls := rfl
  -- Bound `B_R1`, `B_R2`, `cost1`, `T1`, `cost2`, `T2`
  set csOps := (P.C_sc + P.C_sm) * (bs.2.1.length + bs.2.2.length + 1)
  set B_R1 :=
    P.C1 * (reps + 1) *
      (csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
        (x.1.p * x.1.degree) * (sqrtS + 1) + 1) * smallSum ^ P.e1 +
    P.C1 * fuel * (tapeSlice + 1) + 1
  set B_R2 :=
    P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) * smallSum ^ P.e2 + 1
  set M_c := (P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
      (C_tape + 1) * (C_small + 1) ^ (P.e1 + P.e2)
  have hCT_eq : C_T = 100000000 * (P.K1 + P.K2 + 1) * M_c + 100000000 := by
    rw [hC_T]; dsimp only [M_c]; simp only [Nat.mul_assoc]
  have hM_c_pos : 1 ≤ M_c := by
    have hp : 1 ≤ (C_small + 1) ^ (P.e1 + P.e2) := Nat.one_le_pow _ _ (by omega)
    dsimp only [M_c]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by omega) (by omega)) (by omega)) (by omega)) (by omega)) hp
  have hMc_1 : (P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
      (C_small + 1) ^ (P.e1 + P.e2) ≤ M_c := by
    dsimp only [M_c]
    have : 1 ≤ C_tape + 1 := by omega
    calc _ = ((P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
        (C_small + 1) ^ (P.e1 + P.e2)) * 1 := (Nat.mul_one _).symm
      _ ≤ _ * (C_tape + 1) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hMc_2 : (P.C1 + P.C2 + 1) * (C_tape + 1) ≤ M_c := by
    dsimp only [M_c]
    have hp : 1 ≤ (C_small + 1) ^ (P.e1 + P.e2) := Nat.one_le_pow _ _ (by omega)
    have hpos : 1 ≤ (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
        (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hp
    calc (P.C1 + P.C2 + 1) * (C_tape + 1) = (P.C1 + P.C2 + 1) * (C_tape + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C1 + P.C2 + 1) * (C_tape + 1) * _ := Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  have hMc_3 : (P.C1 + P.C2 + 1) * (C_Tq + 1) * (C_small + 1) ^ (P.e1 + P.e2) ≤ M_c := by
    dsimp only [M_c]
    have hpos : 1 ≤ (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_tape + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc (P.C1 + P.C2 + 1) * (C_Tq + 1) * (C_small + 1) ^ (P.e1 + P.e2)
        = ((P.C1 + P.C2 + 1) * (C_Tq + 1) * (C_small + 1) ^ (P.e1 + P.e2)) * 1 := (Nat.mul_one _).symm
      _ ≤ _ * _ := Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  have hMc_4 : P.C_sc + 1 ≤ M_c := by
    dsimp only [M_c]
    have hp : 1 ≤ (C_small + 1) ^ (P.e1 + P.e2) := Nat.one_le_pow _ _ (by omega)
    have hpos : 1 ≤ (P.C1 + P.C2 + 1) * (P.a_hier + 20) * (C_Tq + 1) * (C_tape + 1) *
        (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) hp
    calc P.C_sc + 1 ≤ P.C_sc + P.C_sm + 1 := by omega
      _ = (P.C_sc + P.C_sm + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C_sc + P.C_sm + 1) * _ := Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  have hMc_5 : C_Tq + 1 ≤ M_c := by
    dsimp only [M_c]
    have hp : 1 ≤ (C_small + 1) ^ (P.e1 + P.e2) := Nat.one_le_pow _ _ (by omega)
    have hpos : 1 ≤ (P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_tape + 1) *
        (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) hp
    calc C_Tq + 1 = (C_Tq + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (C_Tq + 1) * _ := Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  have hMc_6 : C_tape ≤ M_c := by
    dsimp only [M_c]
    have hp : 1 ≤ (C_small + 1) ^ (P.e1 + P.e2) := Nat.one_le_pow _ _ (by omega)
    have hpos : 1 ≤ (P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
        (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) hp
    calc C_tape ≤ C_tape + 1 := Nat.le_succ _
      _ = (C_tape + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (C_tape + 1) * _ := Nat.mul_le_mul_left _ hpos
      _ = _ := by ring
  clear_value M_c
  have hBR1_le : B_R1 ≤ 4000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have hpow_sp : (C_small + 1) ^ P.e1 ≤ (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hcs_b : csOps ≤ 3 * (P.C_sc + P.C_sm + 1) * PublicInput.size x := by
      dsimp only [csOps]
      calc (P.C_sc + P.C_sm) * (bs.2.1.length + bs.2.2.length + 1)
          ≤ (P.C_sc + P.C_sm + 1) * (3 * PublicInput.size x) := Nat.mul_le_mul (by omega) hcs_le
        _ = 3 * (P.C_sc + P.C_sm + 1) * PublicInput.size x := by ring
    have hmid : csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
        (x.1.p * x.1.degree) * (sqrtS + 1) + 1 ≤
        12 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls := by
      have h1 : csOps + 1 ≤ 4 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls := by
        have hpos1 : 1 ≤ (P.C_sc + P.C_sm + 1) * PublicInput.size x := Nat.mul_pos (by omega) hsz1
        have hcs1 : csOps + 1 ≤ 4 * (P.C_sc + P.C_sm + 1) * PublicInput.size x := by
          calc csOps + 1 ≤ 3 * (P.C_sc + P.C_sm + 1) * PublicInput.size x + (P.C_sc + P.C_sm + 1) * PublicInput.size x :=
                Nat.add_le_add hcs_b hpos1
            _ = 4 * (P.C_sc + P.C_sm + 1) * PublicInput.size x := by ring
        have hfac : 1 ≤ (C_Tq + 1) * ls := Nat.mul_pos (by omega) hls1
        calc csOps + 1 ≤ 4 * (P.C_sc + P.C_sm + 1) * PublicInput.size x * 1 := by omega
          _ ≤ 4 * (P.C_sc + P.C_sm + 1) * PublicInput.size x * ((C_Tq + 1) * ls) :=
              Nat.mul_le_mul_left _ hfac
          _ = 4 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls := by ring
      have h2 : 8 * (C_Tq + 1) * PublicInput.size x * ls ≤
          8 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls := by
        calc 8 * (C_Tq + 1) * PublicInput.size x * ls
            = 8 * 1 * (C_Tq + 1) * PublicInput.size x * ls := by ring
          _ ≤ 8 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_left 8 (by omega))))
      calc csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
            (x.1.p * x.1.degree) * (sqrtS + 1) + 1
          = (csOps + 1) + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) + x.1.K * (1 + T_q1) + 1) *
            (x.1.p * x.1.degree) * (sqrtS + 1) := by omega
        _ ≤ 4 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls +
            8 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls :=
            Nat.add_le_add h1 (hcore_mult.trans h2)
        _ = 12 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls := by ring
    have ht1 : P.C1 * (reps + 1) * (csOps + (x.1.n + x.1.m * (k * k) * (k * k + T_q1) +
        x.1.K * (1 + T_q1) + 1) * (x.1.p * x.1.degree) * (sqrtS + 1) + 1) * smallSum ^ P.e1 ≤
        300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
      have hls_p : ls ^ (P.e1 + 2) ≤ ls ^ (P.e1 + P.e2 + 6) := Nat.pow_le_pow_right hls1 (by omega)
      calc _ ≤ (P.C1 + P.C2 + 1) * (25 * (P.a_hier + 20) * ls) *
            (12 * (P.C_sc + P.C_sm + 1) * (C_Tq + 1) * PublicInput.size x * ls) *
            ((C_small + 1) ^ (P.e1 + P.e2) * ls ^ P.e1) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) ?_) hmid)
              (hsp1.trans (Nat.mul_le_mul_right _ hpow_sp))
            exact hreps_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 (by omega)))
        _ = 300 * ((P.C1 + P.C2 + 1) * (P.C_sc + P.C_sm + 1) * (P.a_hier + 20) * (C_Tq + 1) *
            (C_small + 1) ^ (P.e1 + P.e2)) * PublicInput.size x * (ls * ls * ls ^ P.e1) := by ring
        _ ≤ 300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
          have hlp : ls * ls * ls ^ P.e1 = ls ^ (P.e1 + 2) := by
            rw [show P.e1 + 2 = P.e1 + 1 + 1 by omega, pow_succ, pow_succ]; ring
          rw [hlp]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 300 hMc_1)) hls_p
    have ht2 : P.C1 * fuel * (tapeSlice + 1) + 1 ≤
        3500000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
      have hls_p : ls ^ (2 + d_tape) ≤ ls ^ (P.e1 + P.e2 + 6) :=
        Nat.pow_le_pow_right hls1 (by dsimp only [d_tape]; omega)
      have hts_tot' : tapeSlice + 1 ≤ totalTape := by
        have hst2 : 2 ≤ steps + 2 := by omega
        have hts1 : 1 ≤ tapeSlice := by dsimp only [tapeSlice]; omega
        have hmul : 2 * tapeSlice ≤ (steps + 2) * tapeSlice := Nat.mul_le_mul_right _ hst2
        dsimp only [totalTape]; omega
      have hprod' : P.C1 * fuel * (tapeSlice + 1) ≤
          3000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
        calc P.C1 * fuel * (tapeSlice + 1)
            ≤ (P.C1 + P.C2 + 1) * (3000000 * ls ^ 2) * ((C_tape + 1) * PublicInput.size x * ls ^ d_tape) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) hfuel_le)
                ((hts_tot'.trans htotTape_le).trans
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
          _ = 3000000 * ((P.C1 + P.C2 + 1) * (C_tape + 1)) * PublicInput.size x * (ls ^ 2 * ls ^ d_tape) := by ring
          _ ≤ 3000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
              rw [← pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3000000 hMc_2)) hls_p
      have h1 : 1 ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
        Nat.mul_pos (Nat.mul_pos hM_c_pos hsz1) (Nat.one_le_pow _ _ hls1)
      calc P.C1 * fuel * (tapeSlice + 1) + 1
          ≤ 3000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) +
              M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := Nat.add_le_add hprod' h1
        _ = 3000001 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) := by ring
        _ ≤ 3500000 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 3500000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by ring
    dsimp only [B_R1]
    calc _ ≤ 300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) +
            3500000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
          rw [Nat.add_assoc]; exact Nat.add_le_add ht1 ht2
      _ = 3500300 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) := by ring
      _ ≤ 4000000 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 4000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by ring
  have hBR2_le : B_R2 ≤ 10 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have hpow_sp : (C_small + 1) ^ P.e2 ≤ (C_small + 1) ^ (P.e1 + P.e2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1 ≤
        (C_Tq + 7) * PublicInput.size x * ls := by
      have h1 : x.1.n + x.1.m + x.1.J + x.1.m + x.1.n + 1 ≤ 6 * PublicInput.size x * ls := by
        have : x.1.n + x.1.m + x.1.J + x.1.m + x.1.n + 1 ≤ 6 * PublicInput.size x := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ hls1)
      have hdist : (C_Tq + 7) * PublicInput.size x * ls =
          (C_Tq + 1) * PublicInput.size x * ls + 6 * PublicInput.size x * ls := by ring
      omega
    have hls_p : ls ^ (P.e2 + 1) ≤ ls ^ (P.e1 + P.e2 + 6) := Nat.pow_le_pow_right hls1 (by omega)
    have h1 : 1 ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
      Nat.mul_pos (Nat.mul_pos hM_c_pos hsz1) (Nat.one_le_pow _ _ hls1)
    dsimp only [B_R2]
    have hprod : P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
        smallSum ^ P.e2 ≤ 2 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
      calc _ ≤ (P.C1 + P.C2 + 1) * (2 * (C_Tq + 1) * PublicInput.size x * ls) *
            ((C_small + 1) ^ (P.e1 + P.e2) * ls ^ P.e2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega)
            (hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCTq_7))))
            (hsp2.trans (Nat.mul_le_mul_right _ hpow_sp))
        _ = 2 * ((P.C1 + P.C2 + 1) * (C_Tq + 1) * (C_small + 1) ^ (P.e1 + P.e2)) *
            PublicInput.size x * (ls * ls ^ P.e2) := by ring
        _ ≤ 2 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
          rw [← pow_succ']; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hMc_3)) hls_p
    calc _ ≤ 2 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) +
            M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := Nat.add_le_add hprod h1
      _ = 3 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) := by ring
      _ ≤ 10 * (M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by ring
  -- Assemble all 6 inequalities!
  have hunit_Mc : PublicInput.size x * ls ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have hls_p : ls ≤ ls ^ (P.e1 + P.e2 + 6) := Nat.le_self_pow (by omega) ls
    calc PublicInput.size x * ls = 1 * PublicInput.size x * ls := by ring
      _ ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hM_c_pos) hls_p
  have hunit_Mc1 : 1 ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
    Nat.mul_pos (Nat.mul_pos hM_c_pos hsz1) (Nat.one_le_pow _ _ hls1)
  have hsz_Mc : PublicInput.size x ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
    (Nat.le_mul_of_pos_right _ hls1).trans hunit_Mc
  have hCsc_Mc : P.C_sc * (bs.2.1.length + bs.2.2.length + 1) ≤
      3 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have hls_p : 1 ≤ ls ^ (P.e1 + P.e2 + 6) := Nat.one_le_pow _ _ hls1
    calc P.C_sc * (bs.2.1.length + bs.2.2.length + 1) ≤ M_c * (3 * PublicInput.size x) :=
          Nat.mul_le_mul (by omega) hcs_le
      _ = 3 * M_c * PublicInput.size x * 1 := by ring
      _ ≤ 3 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := Nat.mul_le_mul_left _ hls_p
  have hKTev_Mc : x.1.K * (T_eval + 10 * b_eval + 70) ≤
      300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have hls_p : ls ≤ ls ^ (P.e1 + P.e2 + 6) := Nat.le_self_pow (by omega) ls
    calc x.1.K * (T_eval + 10 * b_eval + 70) ≤ 300 * (C_Tq + 1) * PublicInput.size x * ls := hKTeval_le
      _ ≤ 300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 300 hMc_5)) hls_p
  have hts_Mc : tapeSlice ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
    have h1 : tapeSlice ≤ totalTape := Nat.le_mul_of_pos_left _ (by omega)
    have hls_p : ls ^ d_tape ≤ ls ^ (P.e1 + P.e2 + 6) :=
      Nat.pow_le_pow_right hls1 (by dsimp only [d_tape]; omega)
    calc tapeSlice ≤ C_tape * PublicInput.size x * ls ^ d_tape := h1.trans htotTape_le
      _ ≤ M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hMc_6) hls_p
  refine ⟨hgoal_tot, hgoal_L1, hgoal_L2, ?_, ?_, hgoal_cost⟩
  · -- `T1 ≤ C_T * (PublicInput.size x + xsLen + 1) * ls ^ d_T`
    set cost1 :=
      (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
        2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 600) +
      6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200
    have hT1_eq : out.2.2.1.2 = P.K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50 := by
      dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
    rw [hT1_eq]
    have hbody1 : B_R1 + B_R2 + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
        2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 600 ≤
        4001010 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
      set U_Mc := M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)
      have h6cs : 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) ≤ 18 * U_Mc := by
        calc 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1)
            = 6 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) := by ring
          _ ≤ 6 * (3 * U_Mc) := Nat.mul_le_mul_left 6 (by rw [show 3 * U_Mc = 3 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]; exact hCsc_Mc)
          _ = 18 * U_Mc := by ring
      have hBR1' : B_R1 ≤ 4000000 * U_Mc := by
        rw [show 4000000 * U_Mc = 4000000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]
        exact hBR1_le
      have hBR2' : B_R2 ≤ 10 * U_Mc := by
        rw [show 10 * U_Mc = 10 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]
        exact hBR2_le
      have hKTev' : x.1.K * (T_eval + 10 * b_eval + 70) ≤ 300 * U_Mc := by
        rw [show 300 * U_Mc = 300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]
        exact hKTev_Mc
      have hts' : tapeSlice ≤ U_Mc := hts_Mc
      have hsz' : PublicInput.size x ≤ U_Mc := hsz_Mc
      have h1' : 1 ≤ U_Mc := hunit_Mc1
      rw [show 4001010 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) = 4001010 * U_Mc by dsimp only [U_Mc]; ring]
      clear_value U_Mc
      omega
    have hst : steps + 2 ≤ 10 * ls := by omega
    have hls7 : ls * ls ^ (P.e1 + P.e2 + 6) = ls ^ (P.e1 + P.e2 + 7) := by
      rw [← pow_succ']
    have hls7_dT : ls ^ (P.e1 + P.e2 + 7) ≤ ls ^ d_T :=
      Nat.pow_le_pow_right hls1 (by dsimp only [d_T]; omega)
    have hls_dT : 1 ≤ ls ^ d_T := Nat.one_le_pow _ _ hls1
    have hmul1 : (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
        2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 600) ≤
        40010100 * M_c * PublicInput.size x * ls ^ d_T := by
      calc _ ≤ (10 * ls) * (4001010 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)) :=
            Nat.mul_le_mul hst hbody1
        _ = 40010100 * M_c * PublicInput.size x * (ls * ls ^ (P.e1 + P.e2 + 6)) := by ring
        _ ≤ 40010100 * M_c * PublicInput.size x * ls ^ d_T := by
            rw [hls7]; exact Nat.mul_le_mul_left _ hls7_dT
    have hrest : 6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200 + baseLen + 23 + xsLen + 20 ≤
        400 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T := by
      have h1 : 6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200 + baseLen + 23 + xsLen + 20 ≤
          400 * (PublicInput.size x + xsLen + 1) := by omega
      have h2 : 1 ≤ M_c * ls ^ d_T := Nat.mul_pos hM_c_pos hls_dT
      calc _ ≤ 400 * (PublicInput.size x + xsLen + 1) * 1 := by omega
        _ ≤ 400 * (PublicInput.size x + xsLen + 1) * (M_c * ls ^ d_T) := Nat.mul_le_mul_left _ h2
        _ = 400 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T := by ring
    have hmul1' : 40010100 * M_c * PublicInput.size x * ls ^ d_T ≤
        40010100 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hsum1 : cost1 + baseLen + 23 + xsLen + 20 ≤
        40010500 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T := by
      set V := M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T
      have hA : (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
          2 * tapeSlice + 20 * x.1.n + 35 * x.1.m + 25 * x.1.J +
          x.1.K * (T_eval + 10 * b_eval + 70) + 600) ≤ 40010100 * V := by
        rw [show 40010100 * V = 40010100 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T by dsimp only [V]; ring]
        exact hmul1.trans hmul1'
      have hB : 6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200 + baseLen + 23 + xsLen + 20 ≤ 400 * V := by
        rw [show 400 * V = 400 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T by dsimp only [V]; ring]
        exact hrest
      rw [show 40010500 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T = 40010500 * V by dsimp only [V]; ring]
      dsimp only [cost1]; clear_value V; omega
    have h1_big : 1 ≤ (PublicInput.size x + xsLen + 1) * ls ^ d_T :=
      Nat.mul_pos (by omega) hls_dT
    rw [hCT_eq]
    calc P.K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50
        ≤ (P.K1 + P.K2 + 1) * (40010500 * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T) + 50 :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) hsum1) 50
      _ = 40010500 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T + 50 := by ring
      _ ≤ (100000000 * (P.K1 + P.K2 + 1) * M_c + 100000000) * (PublicInput.size x + xsLen + 1) * ls ^ d_T := by
          rw [Nat.add_mul, Nat.add_mul]
          have hA : 40010500 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T ≤
              100000000 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + xsLen + 1) * ls ^ d_T :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (by decide))))
          have hB : 50 ≤ 100000000 * (PublicInput.size x + xsLen + 1) * ls ^ d_T := by
            rw [mul_assoc 100000000]; exact (by decide : 50 ≤ 100000000).trans (Nat.le_mul_of_pos_right _ h1_big)
          omega
  · -- `T2 ≤ C_T * (PublicInput.size x + 1) * ls ^ d_T`
    set cost2 :=
      2 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) * smallSum ^ P.e2 +
      2 * (10 * x.1.m + 22 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 120) +
      2 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) +
      6 * (x.1.n + x.1.m + x.1.J + x.1.K + 1) + 200
    have hT2_eq : out.2.2.2.1.2 = P.K2 * (cost2 + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50 := by
      dsimp only [out, highScheduleFn]; rw [hdrv]; rfl
    rw [hT2_eq]
    have hls6_dT : ls ^ (P.e1 + P.e2 + 6) ≤ ls ^ d_T :=
      Nat.pow_le_pow_right hls1 (by dsimp only [d_T]; omega)
    have hls_dT : 1 ≤ ls ^ d_T := Nat.one_le_pow _ _ hls1
    have hcost2_le : cost2 + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20 ≤
        2000 * M_c * (PublicInput.size x + 1) * ls ^ d_T := by
      set U_Mc := M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6)
      have h2BR2 : 2 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
          smallSum ^ P.e2 ≤ 20 * U_Mc := by
        have h1 : 2 * P.C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q2) + x.1.m + x.1.n + 1) *
            smallSum ^ P.e2 ≤ 2 * B_R2 := by
          dsimp only [B_R2]; rw [mul_assoc 2, mul_assoc 2]; omega
        have h2 : B_R2 ≤ 10 * U_Mc := by
          rw [show 10 * U_Mc = 10 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]
          exact hBR2_le
        omega
      have h2cs : 2 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1) ≤ 6 * U_Mc := by
        calc 2 * P.C_sc * (bs.2.1.length + bs.2.2.length + 1)
            = 2 * (P.C_sc * (bs.2.1.length + bs.2.2.length + 1)) := by ring
          _ ≤ 2 * (3 * U_Mc) := Nat.mul_le_mul_left 2 (by rw [show 3 * U_Mc = 3 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]; exact hCsc_Mc)
          _ = 6 * U_Mc := by ring
      have hKTev' : x.1.K * (T_eval + 10 * b_eval + 70) ≤ 300 * U_Mc := by
        rw [show 300 * U_Mc = 300 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) by dsimp only [U_Mc]; ring]
        exact hKTev_Mc
      have hsz' : PublicInput.size x ≤ U_Mc := hsz_Mc
      have h1' : 1 ≤ U_Mc := hunit_Mc1
      have htot6 : cost2 + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20 ≤
          2000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := by
        rw [show 2000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) = 2000 * U_Mc by dsimp only [U_Mc]; ring]
        dsimp only [cost2]; clear_value U_Mc; omega
      calc cost2 + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20
          ≤ 2000 * M_c * PublicInput.size x * ls ^ (P.e1 + P.e2 + 6) := htot6
        _ ≤ 2000 * M_c * (PublicInput.size x + 1) * ls ^ d_T :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hls6_dT
    have h1_big : 1 ≤ (PublicInput.size x + 1) * ls ^ d_T := Nat.mul_pos (by omega) hls_dT
    rw [hCT_eq]
    calc P.K2 * (cost2 + baseLen + 26 + 4 * x.1.m + 4 * x.1.n + 20) + 50
        ≤ (P.K1 + P.K2 + 1) * (2000 * M_c * (PublicInput.size x + 1) * ls ^ d_T) + 50 :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) hcost2_le) 50
      _ = 2000 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + 1) * ls ^ d_T + 50 := by ring
      _ ≤ (100000000 * (P.K1 + P.K2 + 1) * M_c + 100000000) * (PublicInput.size x + 1) * ls ^ d_T := by
          rw [Nat.add_mul, Nat.add_mul]
          have hA : 2000 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + 1) * ls ^ d_T ≤
              100000000 * (P.K1 + P.K2 + 1) * M_c * (PublicInput.size x + 1) * ls ^ d_T :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (by decide))))
          have hB : 50 ≤ 100000000 * (PublicInput.size x + 1) * ls ^ d_T := by
            rw [mul_assoc 100000000]; exact (by decide : 50 ≤ 100000000).trans (Nat.le_mul_of_pos_right _ h1_big)
          omega

end BlockFlow.Word.Applications.High

