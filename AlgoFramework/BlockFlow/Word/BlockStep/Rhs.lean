import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts

/-! Accuracy of the gathered right side. -/

namespace BlockFlow.Word.BlockStep

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) (k : ℕ)

/-! ## The `H` kernels at `ℚ` -/

private theorem ratLink_powM {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y)
    (e : ℕ) : RatLink ScalarRep (Applications.Power.Arithmetic.powM a b e)
      (Applications.Power.Arithmetic.powM x y e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [Applications.Power.Arithmetic.powM.eq_def a b,
      Applications.Power.Arithmetic.powM.eq_def x y]
    by_cases h : e = 0
    · simp only [h, dite_true]
      exact RatLink.pure ha
    · simp only [h, dite_false]
      refine (ih (e / 2) (by omega)).bind fun z z' hz => ?_
      refine (ratLink_mul hz hz).bind fun w w' hw => ?_
      split
      · exact RatLink.pure hw
      · exact ratLink_mul hw hb

private theorem ratLink_powerTwo (e : ℕ) :
    RatLink ScalarRep (Parameters.powerTwoM (V := ℚ) e) (Parameters.powerTwoM (V := ℝ) e) := by
  unfold Parameters.powerTwoM
  exact (ratLink_const 1).bind fun _ _ h1 => (ratLink_const 2).bind fun _ _ h2 =>
    ratLink_powM h1 h2 e

private theorem ratLink_ceilingSearch {t : ℕ → Method (OpRet ℚ) Bool}
    {t' : ℕ → Method (OpRet ℝ) Bool} (ht : ∀ j, RatLink Eq (t j) (t' j)) (fuel lo : ℕ) :
    RatLink Eq (Parameters.ceilingSearchM t fuel lo) (Parameters.ceilingSearchM t' fuel lo) := by
  induction fuel generalizing lo with
  | zero =>
    unfold Parameters.ceilingSearchM
    refine (ht lo).bind fun a b h => ?_
    subst h
    split <;> exact RatLink.pure rfl
  | succ fuel ih =>
    unfold Parameters.ceilingSearchM
    refine (ht _).bind fun a b h => ?_
    subst h
    split <;> exact ih _

private theorem ratLink_ceiling {t : ℕ → Method (OpRet ℚ) Bool}
    {t' : ℕ → Method (OpRet ℝ) Bool} (ht : ∀ j, RatLink Eq (t j) (t' j)) (fuel : ℕ) :
    RatLink Eq (Parameters.ceilingM t fuel) (Parameters.ceilingM t' fuel) := by
  unfold Parameters.ceilingM
  refine (ht _).bind fun a b h => ?_
  subst h
  split
  · exact (ratLink_ceilingSearch ht fuel 0).bind fun k k' h => RatLink.pure (by rw [h])
  · exact RatLink.pure rfl

private theorem ratLink_hPositive {x : ℚ} {y : ℝ} (hx : ScalarRep x y) (f : ℕ) :
    RatLink ScalarRep (hPositiveM x f) (hPositiveM y f) := by
  unfold hPositiveM
  simp only [hExpr, HAdd.hAdd, HSub.hSub, HDiv.hDiv, Add.add, Sub.sub, Div.div,
    OfNat.ofNat, Parameters.Expr.run]
  refine ((RatLink.pure hx).bind fun _ _ ha => (ratLink_const _).bind fun _ _ h1 =>
    ratLink_add ha h1).bind fun t t' ht => ?_
  have hd : RatLink Eq (dyadicM t f) (dyadicM t' f) := by
    refine ratLink_ceiling (fun j => ?_) f
    unfold powerTestM
    exact (ratLink_powerTwo _).bind fun _ _ hp => ratLink_le ht hp
  refine hd.bind fun k k' hk => ?_
  subst hk
  cases k with
  | none => exact ratLink_const 0
  | some k =>
    refine (ratLink_powerTwo _).bind fun p p' hp => ?_
    exact (((RatLink.pure ht).bind fun _ _ ha => (RatLink.pure hp).bind fun _ _ hb =>
      ratLink_div ha hb).bind fun _ _ ha => (ratLink_const _).bind fun _ _ hb =>
      ratLink_add ha hb).bind fun _ _ ha => (ratLink_const _).bind fun _ _ hb =>
      ratLink_sub ha hb

private theorem ratLink_invPositive {x : ℚ} {y : ℝ} (hx : ScalarRep x y) (f : ℕ) :
    RatLink ScalarRep (invPositiveM x f) (invPositiveM y f) := by
  unfold invPositiveM
  have hd : RatLink Eq (Parameters.natCeilM x f) (Parameters.natCeilM y f) := by
    refine ratLink_ceiling (fun j => ?_) f
    unfold Parameters.ceilTestM
    exact (ratLink_const _).bind fun _ _ hp => ratLink_le hx hp
  refine hd.bind fun k k' hk => ?_
  subst hk
  cases k with
  | none => exact ratLink_const 0
  | some k =>
    refine (ratLink_powerTwo _).bind fun p p' hp => ?_
    simp only [invExpr, HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul,
      OfNat.ofNat, Parameters.Expr.run]
    exact ((RatLink.pure hp).bind fun _ _ ha =>
      (((RatLink.pure hx).bind fun _ _ hb => (ratLink_const _).bind fun _ _ h1 =>
        ratLink_add hb h1).bind fun _ _ hb => (ratLink_const _).bind fun _ _ hj =>
        ratLink_sub hb hj).bind fun _ _ hb => ratLink_mul ha hb).bind fun _ _ ha =>
      (ratLink_const _).bind fun _ _ h1 => ratLink_sub ha h1

private theorem ratLink_signed {g : ℚ → Method (OpRet ℚ) ℚ} {g' : ℝ → Method (OpRet ℝ) ℝ}
    (hg : ∀ x y, ScalarRep x y → RatLink ScalarRep (g x) (g' y)) {x : ℚ} {y : ℝ}
    (hx : ScalarRep x y) : RatLink ScalarRep (signedM g x) (signedM g' y) := by
  unfold signedM
  refine (ratLink_const 0).bind fun z z' hz => ?_
  refine (ratLink_le hz hx).bind fun a a' ha => ?_
  subst ha
  refine (ratLink_abs hx).bind fun t t' ht => ?_
  refine (hg t t' ht).bind fun w w' hw => ?_
  split
  · exact RatLink.pure hw
  · exact ratLink_sub hz hw

/-- `qH` is `H` within the exponent cap. -/
theorem qH_cast (f : ℕ) (x : ℚ) (hx : |(x : ℝ)| + 1 ≤ (2 : ℝ) ^ exponentCap f) :
    (qH f x : ℝ) = H x := by
  have h : RatLink ScalarRep (hM x f) (hM (x : ℝ) f) :=
    ratLink_signed (fun _ _ h => ratLink_hPositive h f) rfl
  obtain ⟨a, ha, hr⟩ := h
  rw [hM_eval _ _ hx] at hr
  rw [qH, ha]
  exact hr

/-- `qHinv` is `Hinv` within the exponent cap. -/
theorem qHinv_cast (f : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ (exponentCap f : ℝ)) :
    (qHinv f x : ℝ) = Hinv x := by
  have h : RatLink ScalarRep (hinvM x f) (hinvM (x : ℝ) f) :=
    ratLink_signed (fun _ _ h => ratLink_invPositive h f) rfl
  obtain ⟨a, ha, hr⟩ := h
  rw [hinvM_eval _ _ hx] at hr
  rw [qHinv, ha]
  exact hr

/-! ## Scalar facts -/

private theorem abs_H_le_cap {t : ℝ} {E : ℕ} (h : |t| + 1 ≤ (2 : ℝ) ^ E) : |H t| ≤ E := by
  have h1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have hE : H ((2 : ℝ) ^ E - 1) = E := by
    rw [BregGrid.H_affine (x := (2 : ℝ) ^ E - 1) E (by linarith) (by linarith)
      (by rw [pow_succ]; linarith)]
    have : (2 : ℝ) ^ E ≠ 0 := by positivity
    field_simp
    ring
  have hm : H |t| ≤ E := hE ▸ H_strictMono.monotone (by linarith)
  have h0 : H 0 ≤ H |t| := H_strictMono.monotone (abs_nonneg _)
  have hz : H 0 = 0 := abs_nonpos_iff.mp (by simpa using abs_H_le_abs 0)
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hm h0
    rw [abs_of_nonneg (hz ▸ h0)]
    exact hm
  · rw [abs_of_neg ht, H_neg] at hm h0
    rw [abs_of_nonpos (by linarith)]
    exact hm

private theorem gridVal_cast (n : ℕ) (p : Parts) : (gridVal n p : ℝ) = FixedGrid.value n p := by
  simp [gridVal, FixedGrid.value, raw]

private theorem weight_arith {N p B e : ℝ} (hN : 0 ≤ N) (hp : 0 ≤ p) (hB : 1 ≤ B)
    (he : 0 ≤ e) :
    (1 + 2 * B) * e / 200 + (e + N * ((N + B) * e)) / 100 ≤
      ((B + 1) + (N + p + 1) * ((N + p + 1) * (B + 1))) / 100 * e := by
  set T := N + p + 1 with hT
  have h2 : N + B ≤ T * (B + 1) - 1 := by
    have h : (N + 1) * (B + 1) ≤ T * (B + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [mul_nonneg hN (zero_le_one.trans hB)]
  have h4 : N * (N + B) ≤ (T - 1) * (T * (B + 1) - 1) :=
    mul_le_mul (by linarith) h2 (by linarith) (by linarith)
  have h1 : N * (N + B) ≤ T * (T * (B + 1)) - 1 := by
    have h5 : 1 ≤ T * (B + 1) - 1 := by linarith
    nlinarith
  have h6 := mul_le_mul_of_nonneg_right h1 he
  nlinarith

private theorem price_arith {T B Z : ℝ} (hB : 1 ≤ B) (hT : 0 ≤ T) (hTZ : T ≤ Z)
    (hBZ : B + 1 ≤ Z) (hZ : 4 ≤ Z) :
    6 * (B + 1) * (((B + 1) + T * Z) / 100) + 1 + 2 * (2 * B + 1) ≤ Z ^ 3 := by
  have h0 : 0 ≤ Z := by linarith
  have h1 : (B + 1) + T * Z ≤ 2 * Z ^ 2 := by
    have := mul_le_mul_of_nonneg_right hTZ h0
    nlinarith
  have h2 : 6 * (B + 1) * (((B + 1) + T * Z) / 100) ≤ 6 * Z * (2 * Z ^ 2 / 100) :=
    mul_le_mul (by linarith) (by linarith)
      (div_nonneg (add_nonneg (by linarith) (mul_nonneg hT h0)) (by norm_num)) (by linarith)
  have h3 : 16 * Z ≤ Z ^ 3 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul hZ hZ (by norm_num) h0) h0
    nlinarith
  nlinarith

private theorem sum_arith {p B Z e : ℝ} (hZ : 4 ≤ Z) (hp : p ≤ Z - 1) (hB : B + 1 ≤ Z)
    (he : 0 ≤ e) : p * (Z ^ 3 * e) + e * B ≤ Z ^ 5 * e := by
  have h1 : p * Z ^ 3 ≤ (Z - 1) * Z ^ 3 :=
    mul_le_mul_of_nonneg_right hp (pow_nonneg (by linarith) 3)
  have h2 : Z ≤ Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h3 : Z ^ 4 ≤ Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : p * Z ^ 3 + B ≤ Z ^ 5 := by nlinarith
  have := mul_le_mul_of_nonneg_right h4 he
  nlinarith

/-! ## The predicted price -/

private theorem predictQ_close (n f : ℕ) (hn : 0 < n)
    (hf : R c + 1 ≤ (2 : ℝ) ^ exponentCap f) (z : Mutable) (hz : LiveState c n z)
    (j : Fin c.saddle.p) :
    |(predictQ f n (priceTableOf c n) z j.val : ℝ) -
        c.saddle.predict (observe c.saddle n z).1 (observe c.saddle n z).2 j| ≤
      (6 * (cutoff (initialBound c) + 1) *
        (((cutoff (initialBound c) + 1) +
          ((c.saddle.N : ℝ) + c.saddle.p + 1) *
            (((c.saddle.N : ℝ) + c.saddle.p + 1) * (cutoff (initialBound c) + 1))) / 100)
        + 1) / n := by
  obtain ⟨_, _, _, hinit⟩ := call_initial c
  have hU : 1 ≤ initialBound c := hinit.one_le
  let S : SaddleSystem := c.saddle
  set r := (observe S n z).1 with hr
  set v := (observe S n z).2 with hv
  set B := cutoff (initialBound c) with hB
  have hnorm : (∑ a, |r a|) + ∑ l, |v l| < B := hz.norm
  have hB1 : 1 ≤ B := by rw [hB]; unfold Rbcd.Budget.cutoff; linarith
  have hRB : 2 * B + 2 ≤ R c + 1 := by
    have : R c = 7 * (initialBound c + B) := rfl
    have : B = 260 * initialBound c := rfl
    linarith
  have hrs : 0 ≤ ∑ a, |r a| := sum_nonneg fun _ _ => abs_nonneg _
  have hvs : 0 ≤ ∑ l, |v l| := sum_nonneg fun _ _ => abs_nonneg _
  have hvB : |v j| ≤ B := by
    have := single_le_sum (f := fun l => |v l|) (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set e : ℝ := 1 / n with he
  have he0 : 0 ≤ e := by positivity
  set gt := FixedGrid.value n (truncateReal n (S.g j)) with hgt
  set mt := FixedGrid.value n (truncateReal n S.mu) with hmt
  set m : Fin S.N → ℝ := fun a => FixedGrid.value n (truncateReal n (S.M a j)) with hm
  have hge : |gt - S.g j| ≤ e := (truncateReal_bound hn _).2.le
  have hme : |mt - S.mu| ≤ e := (truncateReal_bound hn _).2.le
  have hmt1 : |mt| ≤ 1 := (truncateReal_bound hn _).1.trans
    (by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one)
  have habs : ∀ a, |m a| = (magnitude (truncateReal n (S.M a j)) : ℝ) / n := by
    intro a
    simp only [hm]
    rw [truncateReal_abs, truncateReal_magnitude]
  -- the two weights, both sums over coordinates
  set wt : ℝ := ∑ a, |m a| * S.bCoef r (S.blk a) with hwt
  set w : ℝ := ∑ i, S.mBlock i j * S.bCoef r i with hw
  have hfib : ∀ x : Fin S.N → ℝ, (∑ i, (∑ a with S.blk a = i, x a) * S.bCoef r i) =
      ∑ a, x a * S.bCoef r (S.blk a) := by
    intro x
    rw [← sum_fiberwise univ S.blk (fun a => x a * S.bCoef r (S.blk a))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2]
  have hwt' : (∑ i, (Words.Sampler.blockGridMass S n i j : ℝ) / n * S.bCoef r i) = wt := by
    rw [hwt, ← hfib]
    refine sum_congr rfl fun i _ => ?_
    rw [Words.Sampler.blockGridMass, Nat.cast_sum, sum_div]
    simp only [habs]
  have hw' : w = ∑ a, |S.M a j| * S.bCoef r (S.blk a) := by
    rw [hw, ← hfib]
    rfl
  have hb0 : ∀ i, 0 ≤ S.bCoef r i := fun i => by
    unfold SaddleSystem.bCoef
    exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hbN : ∀ i, S.bCoef r i ≤ S.N + B := by
    intro i
    unfold SaddleSystem.bCoef
    refine add_le_add ?_ ?_
    · exact_mod_cast (card_le_univ _).trans (by simp)
    · have : (∑ a with S.blk a = i, |r a|) ≤ ∑ a, |r a| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      linarith
  have hwe : |wt - w| ≤ S.N * ((S.N + B) * e) := by
    rw [hwt, hw', ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ a ∈ (univ : Finset (Fin S.N)),
        |(|m a| * S.bCoef r (S.blk a) - |S.M a j| * S.bCoef r (S.blk a))| ≤ (S.N + B) * e := by
      intro a _
      rw [← sub_mul, abs_mul, abs_of_nonneg (hb0 _), mul_comm (S.N + B : ℝ)]
      refine mul_le_mul ?_ (hbN _) (hb0 _) he0
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (truncateReal_bound hn _).2.le
    refine (sum_le_sum this).trans ?_
    simp
  have hwt0 : 0 ≤ wt := sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hb0 _)
  have hw0 : 0 ≤ w := hw' ▸ sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hb0 _)
  set dt : ℝ := ∑ a, m a * r a with hdt
  have hdtw : |dt| ≤ wt := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold SaddleSystem.bCoef
    have : |r a| ≤ ∑ a' with S.blk a' = S.blk a, |r a'| :=
      single_le_sum (f := fun a' => |r a'|) (fun _ _ => abs_nonneg _)
        (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    exact this.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hdte : |dt - S.MT r j| ≤ B * e := by
    rw [hdt, SaddleSystem.MT, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ a ∈ (univ : Finset (Fin S.N)), |m a * r a - S.M a j * r a| ≤ e * |r a| := by
      intro a _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (truncateReal_bound hn _).2.le (abs_nonneg _)
    refine (sum_le_sum this).trans ?_
    rw [← mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (by linarith) he0
  have hHv : |H (v j)| ≤ |v j| := abs_H_le_abs _
  set nt := gt + dt + mt * H (v j) with hnt
  set Dt := 200 * (1 + |v j| + |gt| + wt) with hDt
  set num := S.priceResidual r v j with hnum
  set D := S.priceRate r v j with hD
  have hDe : D = 200 * (1 + |v j| + |S.g j| + w) := rfl
  have hDt0 : 200 ≤ Dt := by
    rw [hDt]; linarith [abs_nonneg (v j), abs_nonneg gt]
  have hD0 : 0 < D := by
    rw [hDe]; linarith [abs_nonneg (v j), abs_nonneg (S.g j)]
  have hDtpos : 0 < Dt := by linarith
  have hclose := (S.predict_close r v j).1
  have hHp : H (S.predict r v j) = H (v j) - num / D := by
    rw [SaddleSystem.predict, H_Hinv]
  have hnD : |num / D| ≤ 1 / 100 := by
    rw [hHp] at hclose
    rwa [sub_sub_cancel_left, abs_neg] at hclose
  have hsmall : |nt / Dt| ≤ 1 / 200 := by
    rw [abs_div, abs_of_pos hDtpos, div_le_iff₀ hDtpos]
    have h1 := abs_add_le (gt + dt) (mt * H (v j))
    have h2 := abs_add_le gt dt
    have h3 : |mt * H (v j)| ≤ |v j| := by
      rw [abs_mul]
      exact (mul_le_mul hmt1 hHv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← hnt] at h1
    rw [hDt]
    linarith
  set Y := H (v j) - nt / Dt with hY
  have hYb : |Hinv Y - v j| ≤ 2 * (1 + |v j|) * (1 / 200) := by
    have hl : |-(nt / Dt)| ≤ (1 / 4 : ℝ) := by rw [abs_neg]; linarith
    have := Hinv_perturb (v j) (-(nt / Dt)) hl
    rw [← sub_eq_add_neg, ← hY, abs_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hYcap : |Y| ≤ (exponentCap f : ℝ) := by
    have h1 : |Hinv Y| ≤ 2 * B + 1 := by
      have := abs_sub_abs_le_abs_sub (Hinv Y) (v j)
      linarith [abs_nonneg (v j)]
    have := abs_H_le_cap (t := Hinv Y) (E := exponentCap f) (by linarith)
    rwa [H_Hinv] at this
  -- the word values
  have hcol : Storage.read (priceTableOf c n).2.2 j.val = PriceTable.column S n j :=
    congrFun (Engine.Coordinates.vector_materialize (PriceTable.column S n)) j
  have hwv : (gridVal n (Storage.read z.1.2.1 j.val).1 : ℝ) = v j := gridVal_cast _ _
  have hqv : (qH f (gridVal n (Storage.read z.1.2.1 j.val).1) : ℝ) = H (v j) := by
    rw [qH_cast, hwv]
    rw [hwv]; linarith
  have hdot : (((Storage.read z.1.2.1 j.val).2.1.1 : ℝ) -
      (Storage.read z.1.2.1 j.val).2.1.2) / (n : ℝ) ^ 2 = dt :=
    hz.cache.dot j
  have hwgt : ((Storage.read z.1.2.1 j.val).2.2 : ℝ) / (n : ℝ) ^ 2 = wt :=
    (hz.cache.weight j).trans hwt'
  have hmu : (gridVal n (priceTableOf c n).2.1 : ℝ) = mt := gridVal_cast _ _
  have hg : (gridVal n (PriceTable.column S n j).1 : ℝ) = gt := gridVal_cast _ _
  have key : |(predictQ f n (priceTableOf c n) z j.val : ℝ) - Hinv Y| ≤ 1 / n := by
    unfold predictQ
    simp only [hcol]
    set y : ℚ := qH f (gridVal n (Storage.read z.1.2.1 j.val).1) -
      (gridVal n (PriceTable.column S n j).1 +
        (((Storage.read z.1.2.1 j.val).2.1.1 : ℚ) - (Storage.read z.1.2.1 j.val).2.1.2) /
          (n : ℚ) ^ 2 +
        gridVal n (priceTableOf c n).2.1 * qH f (gridVal n (Storage.read z.1.2.1 j.val).1)) /
      (200 * (1 + |gridVal n (Storage.read z.1.2.1 j.val).1| +
        |gridVal n (PriceTable.column S n j).1| +
        ((Storage.read z.1.2.1 j.val).2.2 : ℚ) / (n : ℚ) ^ 2)) with hy
    have hyY : (y : ℝ) = Y := by
      rw [hy, hY, hnt, hDt]
      push_cast
      rw [hqv, hg, hwv, hmu, hdot, hwgt]
    have hys : |(y : ℝ) - H (v j)| ≤ 1 := by
      rw [hyY, hY, sub_sub_cancel_left, abs_neg]; linarith
    have hclamp : max (qH f (gridVal n (Storage.read z.1.2.1 j.val).1) - 1)
        (min (qH f (gridVal n (Storage.read z.1.2.1 j.val).1) + 1) y) = y := by
      rw [abs_le] at hys
      have h1 : y ≤ qH f (gridVal n (Storage.read z.1.2.1 j.val).1) + 1 := by
        rw [← Rat.cast_le (K := ℝ)]; push_cast; rw [hqv]; linarith [hys.2]
      have h2 : qH f (gridVal n (Storage.read z.1.2.1 j.val).1) - 1 ≤ y := by
        rw [← Rat.cast_le (K := ℝ)]; push_cast; rw [hqv]; linarith [hys.1]
      rw [min_eq_right h1, max_eq_right h2]
    rw [hclamp]
    have hi : (qHinv f y : ℝ) = Hinv Y := by
      rw [qHinv_cast _ _ (by rw [hyY]; exact hYcap), hyY]
    rw [← hi]
    exact gridQ_close hn _
  -- perturbation of the exponent
  have hnume : |num - nt| ≤ (1 + 2 * B) * e := by
    have h3 : |S.mu * H (v j) - mt * H (v j)| ≤ e * B := by
      rw [← sub_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul hme (hHv.trans hvB) (abs_nonneg _) he0
    have h1 := abs_add_le ((S.g j - gt) + (S.MT r j - dt)) (S.mu * H (v j) - mt * H (v j))
    have h2 := abs_add_le (S.g j - gt) (S.MT r j - dt)
    rw [abs_sub_comm] at hge hdte
    have : num - nt = (S.g j - gt) + (S.MT r j - dt) + (S.mu * H (v j) - mt * H (v j)) := by
      rw [hnum, hnt, SaddleSystem.priceResidual]; ring
    rw [this]
    linarith
  have hDD : |Dt - D| ≤ 200 * (e + S.N * ((S.N + B) * e)) := by
    have h1 := abs_add_le (|gt| - |S.g j|) (wt - w)
    have h2 := (abs_abs_sub_abs_le_abs_sub gt (S.g j)).trans hge
    have : Dt - D = 200 * ((|gt| - |S.g j|) + (wt - w)) := by rw [hDt, hDe]; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
    linarith
  have hl : |Y - H (S.predict r v j)| ≤
      (1 + 2 * B) * e / 200 + (e + S.N * ((S.N + B) * e)) / 100 := by
    have hid : Y - H (S.predict r v j) = (num - nt) / Dt + num / D * ((Dt - D) / Dt) := by
      rw [hHp, hY]
      field_simp
      ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hDtpos]
      exact div_le_div₀ (by positivity) hnume (by norm_num) hDt0
    · have h2 : |(Dt - D) / Dt| ≤ e + S.N * ((S.N + B) * e) := by
        rw [abs_div, abs_of_pos hDtpos, div_le_iff₀ hDtpos]
        refine hDD.trans ?_
        rw [mul_comm (e + _)]
        exact mul_le_mul_of_nonneg_right hDt0 (by positivity)
      rw [abs_mul]
      refine (mul_le_mul hnD h2 (abs_nonneg _) (by norm_num)).trans_eq ?_
      ring
  set T : ℝ := (S.N : ℝ) + S.p + 1 with hT
  have hN0 : (0 : ℝ) ≤ S.N := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ S.p := Nat.cast_nonneg _
  have hT1 : 1 ≤ T := by linarith
  have hl' : |Y - H (S.predict r v j)| ≤ ((B + 1) + T * (T * (B + 1))) / 100 * e :=
    hl.trans (weight_arith hN0 hp0 hB1 he0)
  have hsmalll : |Y - H (S.predict r v j)| ≤ 1 / 4 := by
    have h1 : |Y - H (v j)| ≤ 1 / 200 := by
      rwa [hY, sub_sub_cancel_left, abs_neg]
    have h2 := abs_sub_le Y (H (v j)) (H (S.predict r v j))
    rw [abs_sub_comm (H (v j))] at h2
    linarith
  have hper := Hinv_perturb (S.predict r v j) _ hsmalll
  rw [add_sub_cancel] at hper
  have hpred : |S.predict r v j| ≤ 2 * B + 1 := by
    have h := (S.predict_close r v j).2
    unfold SaddleSystem.aCoef at h
    linarith
  have h1 : |Hinv Y - S.predict r v j| ≤
      6 * (B + 1) * (((B + 1) + T * (T * (B + 1))) / 100 * e) := by
    refine hper.trans ?_
    exact mul_le_mul (by linarith) hl' (abs_nonneg _) (by linarith)
  have h2 := abs_sub_le (predictQ f n (priceTableOf c n) z j.val : ℝ) (Hinv Y)
    (S.predict r v j)
  have h3 : 1 / (n : ℝ) + 6 * (B + 1) * (((B + 1) + T * (T * (B + 1))) / 100 * e) =
      (6 * (B + 1) * (((B + 1) + T * (T * (B + 1))) / 100) + 1) / n := by
    rw [he]; ring
  exact h2.trans ((add_le_add key h1).trans_eq h3)

/-! ## The gathered sum -/

private theorem columnsAt_staticOf (n : ℕ) (slot : LocalBlock.Slots c.saddle)
    (offset : Fin c.saddle.N → Parts) (i : Fin c.saddle.q) :
    columnsAt (staticOf c n slot offset) i.val =
      Incident.columns c.saddle n i (slot i) := by
  have hlen : i.val < (LocalBlock.rowsWith c.saddle n slot offset).length := by
    simp [LocalBlock.rowsWith]
  have hrow : ((LocalBlock.rowsWith c.saddle n slot offset)[i.val]).2 =
      Incident.columns c.saddle n i (slot i) := by
    simp [LocalBlock.rowsWith]
  unfold columnsAt staticOf
  dsimp only
  rw [GlobalBlockTable.output_of _ hlen, hrow]
  generalize Incident.columns c.saddle n i (slot i) = cols
  simp only [IncidentWords.tableOf, List.length_map]
  refine List.ext_getElem (by simp) fun m h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [Segments.slice_encode (by simpa using h2)]
  simp [List.getD_eq_getElem?_getD, h2]

private theorem numerQ_eq (n f : ℕ) (slot : LocalBlock.Slots c.saddle)
    (offset : Fin c.saddle.N → Parts) (z : Mutable) (pt : PriceTable)
    (i : Fin c.saddle.q) (a : Fin c.saddle.N) (ha : c.saddle.blk a = i)
    (hinj : ∀ b, c.saddle.blk b = i → slot i b = slot i a → b = a) :
    numerQ f n pt (columnsAt (staticOf c n slot offset) i.val) z (slot i a) a.val =
      (∑ j : Fin c.saddle.p,
        gridVal n (truncateReal n (c.saddle.M a j)) * predictQ f n pt z j.val) -
      gridVal n pt.2.1 * qH f (gridVal n (Storage.read z.1.1 a.val)) := by
  have h0 : ∀ j, c.saddle.M a j = 0 → gridVal n (truncateReal n (c.saddle.M a j)) = 0 := by
    intro j hj
    rw [hj]
    simp [truncateReal, gridVal]
  have hrow : ∀ j : Fin c.saddle.p,
      ((((Incident.column c.saddle n i (slot i) j).2.2.filter fun row => row.2.1 = slot i a).map
        fun row => gridVal n row.2.2 *
          predictQ f n pt z (Incident.column c.saddle n i (slot i) j).1)).sum =
      gridVal n (truncateReal n (c.saddle.M a j)) * predictQ f n pt z j.val := by
    intro j
    have hf : (Incident.rowSupport c.saddle i j).filter
          (fun b => decide (slot i b = slot i a)) =
        (Incident.rowSupport c.saddle i j).filter (fun b => b == a) := by
      refine List.filter_congr fun b hb => ?_
      have hb' : c.saddle.blk b = i := by
        simp only [Incident.rowSupport, List.mem_filter, decide_eq_true_eq] at hb
        exact hb.2.1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨hinj b hb', fun h => h ▸ rfl⟩
    have hnd : (Incident.rowSupport c.saddle i j).Nodup :=
      (List.nodup_finRange _).filter _
    simp only [Incident.column, List.filter_map, Function.comp_def, List.map_map]
    rw [hf, List.filter_beq, hnd.count]
    by_cases hm : a ∈ Incident.rowSupport c.saddle i j
    · simp [hm]
    · have : c.saddle.M a j = 0 := by
        by_contra h
        exact hm (by simp [Incident.rowSupport, ha, h])
      simp [hm, h0 j this]
  unfold numerQ
  rw [columnsAt_staticOf]
  congr 1
  unfold Incident.columns
  rw [List.map_map]
  simp only [Function.comp_def, hrow]
  have hnd : (Incident.support c.saddle i).Nodup := Incident.support_nodup _ _
  rw [← List.sum_toFinset _ hnd]
  refine sum_subset (subset_univ _) fun j _ hj => ?_
  have : c.saddle.M a j = 0 := by
    rw [List.mem_toFinset, Incident.support_mem, not_not] at hj
    unfold SaddleSystem.mBlock at hj
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hj a
      (mem_filter.mpr ⟨mem_univ _, ha⟩))
  rw [h0 j this, zero_mul]

/-- The gathered price term is accurate to `poly/n`; it replaces the exact
right side, which a block-local gather cannot form. -/
theorem rhs_of_cache : ∃ A : ℕ, ∀ (I : BlockInstance) (d : Problem I) (q : ℝ) (overlap : ℕ)
    (c : Call d q overlap) (n f : ℕ), 0 < n → R c + 1 ≤ (2 : ℝ) ^ exponentCap f →
    ∀ (slot : LocalBlock.Slots c.saddle) (offset : Fin c.saddle.N → Parts) (z : Mutable),
      LiveState c n z → ∀ (i : Fin c.saddle.q) (a : Fin c.saddle.N), c.saddle.blk a = i →
      (∀ b, c.saddle.blk b = i → slot i b = slot i a → b = a) →
      |(numerQ f n (priceTableOf c n)
          (columnsAt (staticOf c n slot offset) i.val) z (slot i a) a.val : ℝ) -
        numer c (observe c.saddle n z).1 (observe c.saddle n z).2 a| ≤
        (((c.saddle.N : ℝ) + c.saddle.p + 1) * (cutoff (initialBound c) + 1)) ^ A / n := by
  refine ⟨5, ?_⟩
  intro I d q overlap c n f hn hf slot offset z hz i a ha hinj
  rw [numerQ_eq c n f slot offset z _ i a ha hinj]
  have hpred := predictQ_close c n f hn hf z hz
  obtain ⟨_, _, _, hinit⟩ := call_initial c
  have hU : 1 ≤ initialBound c := hinit.one_le
  let S : SaddleSystem := c.saddle
  set r := (observe S n z).1 with hr
  set v := (observe S n z).2 with hv
  set B := cutoff (initialBound c) with hB
  have hnorm : (∑ a, |r a|) + ∑ l, |v l| < B := hz.norm
  have hB1 : 1 ≤ B := by rw [hB]; unfold Rbcd.Budget.cutoff; linarith
  have hRB : B + 1 ≤ R c + 1 := by
    have : R c = 7 * (initialBound c + B) := rfl
    linarith
  have hrs : 0 ≤ ∑ a, |r a| := sum_nonneg fun _ _ => abs_nonneg _
  have hvs : 0 ≤ ∑ l, |v l| := sum_nonneg fun _ _ => abs_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set e : ℝ := 1 / n with he
  have he0 : 0 ≤ e := by positivity
  set T : ℝ := (S.N : ℝ) + S.p + 1 with hT
  have hN1 : (1 : ℝ) ≤ S.N := by exact_mod_cast (show 1 ≤ S.N from a.pos)
  have hp0 : (0 : ℝ) ≤ S.p := Nat.cast_nonneg _
  have hT2 : 2 ≤ T := by linarith
  set Z : ℝ := T * (B + 1) with hZ
  have hTZ : T ≤ Z := le_mul_of_one_le_right (by linarith) (by linarith)
  have hBZ : B + 1 ≤ Z := le_mul_of_one_le_left (by linarith) (by linarith)
  have hZ4 : 4 ≤ Z := by
    have := mul_le_mul hT2 (show 2 ≤ B + 1 by linarith) (by norm_num) (by linarith : 0 ≤ T)
    linarith
  -- one predicted price
  set D : ℝ := 6 * (B + 1) * (((B + 1) + T * Z) / 100) + 1 with hD
  have hDZ : D + 2 * (2 * B + 1) ≤ Z ^ 3 :=
    price_arith hB1 (by linarith) hTZ hBZ hZ4
  have hterm : ∀ j : Fin S.p,
      |(gridVal n (truncateReal n (S.M a j)) : ℝ) *
          predictQ f n (priceTableOf c n) z j.val - S.M a j * S.predict r v j| ≤
        Z ^ 3 * e := by
    intro j
    rw [gridVal_cast]
    set mt := FixedGrid.value n (truncateReal n (S.M a j)) with hmt
    set pt : ℝ := (predictQ f n (priceTableOf c n) z j.val : ℝ) with hpt
    have h1 : |pt - S.predict r v j| ≤ D * e := by
      rw [he, mul_one_div]
      exact hpred j
    have hM1 : |S.M a j| ≤ 1 :=
      (single_le_sum (f := fun c' => |S.M c' j|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
        (S.col_sum j)
    have hmt1 : |mt| ≤ 1 := (truncateReal_bound hn _).1.trans hM1
    have hme : |mt - S.M a j| ≤ e := (truncateReal_bound hn _).2.le
    have hp : |S.predict r v j| ≤ 2 * (2 * B + 1) / 2 := by
      have h := (S.predict_close r v j).2
      unfold SaddleSystem.aCoef at h
      have := single_le_sum (f := fun l => |v l|) (fun _ _ => abs_nonneg _) (mem_univ j)
      linarith
    have hid : mt * pt - S.M a j * S.predict r v j =
        mt * (pt - S.predict r v j) + (mt - S.M a j) * S.predict r v j := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul hmt1 h1 (abs_nonneg _) zero_le_one
    have h3 := mul_le_mul hme hp (abs_nonneg _) he0
    refine (add_le_add h2 h3).trans ?_
    have h4 := mul_le_mul_of_nonneg_right hDZ he0
    nlinarith [mul_nonneg he0 (show 0 ≤ 2 * B + 1 by linarith)]
  -- the regularizer term
  have hHra : |r a| ≤ B := by
    have := single_le_sum (f := fun c' => |r c'|) (fun _ _ => abs_nonneg _) (mem_univ a)
    linarith
  have hra : (gridVal n (Storage.read z.1.1 a.val) : ℝ) = r a := gridVal_cast _ _
  have hqr : (qH f (gridVal n (Storage.read z.1.1 a.val)) : ℝ) = H (r a) := by
    rw [qH_cast, hra]
    rw [hra]; linarith
  have hmu : (gridVal n (priceTableOf c n).2.1 : ℝ) = FixedGrid.value n (truncateReal n S.mu) :=
    gridVal_cast _ _
  have hreg : |(gridVal n (priceTableOf c n).2.1 : ℝ) *
      qH f (gridVal n (Storage.read z.1.1 a.val)) - S.mu * H (r a)| ≤ e * B := by
    rw [hmu, hqr, ← sub_mul, abs_mul]
    exact mul_le_mul (truncateReal_bound hn _).2.le ((abs_H_le_abs _).trans hHra)
      (abs_nonneg _) he0
  have hsum : |(∑ j : Fin S.p, (gridVal n (truncateReal n (S.M a j)) : ℝ) *
        predictQ f n (priceTableOf c n) z j.val) - ∑ j, S.M a j * S.predict r v j| ≤
      S.p * (Z ^ 3 * e) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hterm j).trans_eq ?_)
    simp
  have hfinal : (S.p : ℝ) * (Z ^ 3 * e) + e * B ≤ Z ^ 5 * e :=
    sum_arith hZ4 (by linarith) hBZ he0
  rw [div_eq_mul_one_div, ← he]
  unfold numer SaddleSystem.Mv
  push_cast
  refine le_trans ?_ hfinal
  refine le_trans ?_ (add_le_add hsum hreg)
  refine le_trans (le_of_eq (congrArg _ ?_)) (abs_sub _ _)
  ring

end BlockFlow.Word.BlockStep
