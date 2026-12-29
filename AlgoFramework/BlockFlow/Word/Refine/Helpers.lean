import BlockFlow.Word.Controller
import BlockFlow.Word.Trial

/-! # Lemmas for the refinement callback (WP4b)

Finite support of binary methods, exact fractions, the price bound of an accepted
output of a mounted call, and the rounded exact solution of a call. -/

set_option autoImplicit false

namespace BlockFlow.Word

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Gen
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Cap.Stored

open private H_lipschitz_r from BlockFlow.Rbcd.Residual

/-! ## Binary methods -/

theorem fair_full (x : Fin 2) : x ∈ (BinaryReplay.fair ()).support :=
  PMF.mem_support_uniformOfFintype x

theorem support_finite {A : Type} (m : Method BinaryReplay.Ret A) :
    (m.interpret BinaryReplay.fair).support.Finite := by
  induction m with
  | done a =>
    change (PMF.pure a).support.Finite
    simp
  | call q k ih =>
    change ((BinaryReplay.fair q).bind fun x => (k x).interpret BinaryReplay.fair).support.Finite
    rw [PMF.support_bind]
    exact Set.Finite.biUnion (s := (BinaryReplay.fair q).support)
      (Set.toFinite (α := Fin 2) _) fun x _ => ih x

/-- Every reply path of a binary method has positive probability. -/
theorem ensures_support {A : Type} (m : Method BinaryReplay.Ret A) :
    m.Ensures (fun a => a ∈ (m.interpret BinaryReplay.fair).support) := by
  induction m with
  | done a =>
    change a ∈ (PMF.pure a).support
    simp
  | call q k ih =>
    intro x
    refine (ih x).weaken fun a ha => ?_
    change a ∈ ((BinaryReplay.fair q).bind fun y => (k y).interpret BinaryReplay.fair).support
    rw [PMF.mem_support_bind_iff]
    exact ⟨x, fair_full x, ha⟩

theorem accounts_and {A : Type} (m : Method BinaryReplay.Ret A) {P : A → ℕ → Prop}
    {Q : A → Prop} {fee : Unit → ℕ} (h : m.Accounts fee P) (g : m.Ensures Q) :
    m.Accounts fee (fun a t => P a t ∧ Q a) := by
  induction m generalizing P with
  | done a => exact ⟨h, g⟩
  | call q k ih => exact fun x => ih x (h x) (g x)

/-! ## Exact fractions -/

theorem exists_fraction (x : ℝ) (h : ∃ q : ℚ, x = q) (hx : 0 ≤ x) :
    ∃ F : Fraction, F.model = x := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 ≤ q := by exact_mod_cast hx
  refine ⟨⟨q.num.toNat, q.den, q.den_pos⟩, ?_⟩
  have hn : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  unfold Fraction.model
  rw [hn, Rat.cast_def]

theorem sqrtUpper_rat (x : ℝ) :
    ∃ q : ℚ, BlockFlow.Ipm.Nonlinear.Parameters.sqrtUpper x = q := by
  unfold BlockFlow.Ipm.Nonlinear.Parameters.sqrtUpper
    BlockFlow.Ipm.Nonlinear.Parameters.sqrtLarge
  split
  · exact ⟨2 ^ ((scaleBits x + 1) / 2), by push_cast; rfl⟩
  · exact ⟨2 / 2 ^ ((scaleBits x⁻¹ + 1) / 2), by push_cast; rfl⟩

/-! ## Mounted calls -/

variable {I : BlockInstance} {d : Problem I} {quality : ℝ} {overlap k : ℕ}
  {c : Call d quality overlap} {hk : Refine.BlockWidth I k}

/-- Every output of a ready mounted call passes the test, and its canonical price
words are bounded by the stopping radius. -/
theorem mounted_accepts (l : CallSetup.ApproxLocal c hk) (h : l.Ready)
    (gs : List (Fin (callPlan c k).K → Draw (callPlan c k).D))
    {y : Mutable} (hy : l.program.execute gs = some y) :
    BlockFlow.Algo.Passes c.saddle c.params.eta (observe c.saddle l.n y) ∧
      ∀ j : Fin c.saddle.p,
        magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤
          ⌊(l.n : ℝ) * cutoff (initialBound c)⌋₊ := by
  refine ⟨l.sound h gs hy, ?_⟩
  have ha : Config l.precision l.n l.layout := Setup.config_with l.sample l.words
  have hx : InitialData l.precision l.n l.layout
      (Setup.initialWith l.trial l.n (offsetWords l.words.primal)) :=
    Setup.initial_valid_with l.sample l.words
  obtain ⟨hr, hz⟩ := hx.reset ha.positive
  unfold Program.execute at hy
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
  have hvalid := Correct.run_output (l.correct h) ha
    ⟨hr, by rw [hz]; exact c.saddle.lo_neg⟩ _ gs _ hv
  have hstate := hvalid.1.1
  have htest : FinalCheck.check l.layout (FinalCheck.threshold l.trial l.n)
      l.residuals v.val = true := v.property
  have hstop : v.val.1.2.2 < l.layout.stop := by
    by_contra hn
    unfold FinalCheck.check at htest
    rw [if_pos (not_lt.mp hn)] at htest
    exact Bool.false_ne_true htest
  rw [ha.stop] at hstop
  have hnorm : (v.val.1.2.2 : ℝ) < (l.n : ℝ) * cutoff (initialBound c) :=
    Nat.lt_ceil.mp hstop
  have hn : (0 : ℝ) < l.n := by exact_mod_cast ha.positive
  intro j
  apply Nat.le_floor
  have hsum := hstate.toBuffers.norm_value l.n
  have hj : |(observe c.saddle l.n v.val).2 j| ≤ (v.val.1.2.2 : ℝ) / l.n := by
    rw [hsum]
    have h1 := Finset.single_le_sum
      (f := fun j => |(observe c.saddle l.n v.val).2 j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i, |(observe c.saddle l.n v.val).1 i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hm : (magnitude (FixedGrid.normalize (Storage.read v.val.1.2.1 j.val).1) : ℝ) =
      |(observe c.saddle l.n v.val).2 j| * l.n := by
    rw [magnitude_eq_abs _ (normalize_canonical _), raw_normalize]
    change _ = |FixedGrid.value l.n (Storage.read v.val.1.2.1 j.val).1| * l.n
    unfold FixedGrid.value
    rw [abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
  rw [hm]
  exact ((le_div_iff₀ hn).mp hj).trans hnorm.le

/-! ## The rounded exact solution -/

/-- A grid on which the truncation of an exact solution passes. It depends on the
call only through the Newton budget and the number of cuts. -/
noncomputable def needGrid (d : Problem I) (quality : ℝ) (overlap : ℕ) (Γ : ℝ) (L : ℕ) : ℝ :=
  let p := Parameters.roundedRefineParameters I.m Γ d.L d.ε quality (refineDimension I L)
  let U := refinementU I L p (2 * overlap + 1)
  let prog := p.alpha * p.h ^ 2 * (3 * U ^ 2)
  max ((Local.lip I p.alpha d.L prog (200 * I.m / d.ε) + (2 * overlap + 1) + 1) / p.eta)
    (max (2 / p.eta) (1 / Local.radius p.h d.L prog))

theorem rounded_passes (c : Call d quality overlap) (n : ℕ) (hn0 : 0 < n)
    (hn : needGrid d quality overlap c.t.Γ c.cuts.length ≤ n) :
    ∃ y : Mutable,
      BlockFlow.Algo.Passes c.saddle c.params.eta (observe c.saddle n y) ∧
      ∀ j : Fin c.saddle.p,
        magnitude (FixedGrid.normalize (Storage.read y.1.2.1 j.val).1) ≤
          ⌊(n : ℝ) * initialBound c⌋₊ := by
  obtain ⟨rs, vs, hsol, hu⟩ := call_initial c
  let y : Mutable := ((List.ofFn (fun i => truncateReal n (rs i)),
    List.ofFn (fun j => (truncateReal n (vs j), default)), 0), [])
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : ∀ i, (observe c.saddle n y).1 i = FixedGrid.value n (truncateReal n (rs i)) := by
    intro i
    change FixedGrid.value n (Storage.read (List.ofFn fun i => truncateReal n (rs i)) i.val) = _
    simp [Storage.read, Coordinates.read, i.isLt]
  have h2 : ∀ j, (observe c.saddle n y).2 j = FixedGrid.value n (truncateReal n (vs j)) := by
    intro j
    change FixedGrid.value n
      (Storage.read (List.ofFn fun j => (truncateReal n (vs j), default)) j.val).1 = _
    simp [Storage.read, Coordinates.read, j.isLt]
  set r := (observe c.saddle n y).1 with hr
  set v := (observe c.saddle n y).2 with hv
  have hrc : ∀ i, |r i - rs i| ≤ 1 / (n : ℝ) := fun i => by
    rw [h1]; exact (truncateReal_bound hn0 (rs i)).2.le
  have hvc : ∀ j, |v j - vs j| ≤ 1 / (n : ℝ) := fun j => by
    rw [h2]; exact (truncateReal_bound hn0 (vs j)).2.le
  have hdom : c.saddle.Dom r := by
    intro i
    have hd := hsol.1 i
    have hl := c.saddle.lo_neg i
    rw [h1]
    unfold truncateReal FixedGrid.value raw
    by_cases hx : 0 ≤ rs i
    · rw [if_pos hx]
      simp only [Nat.cast_zero, sub_zero]
      exact lt_of_lt_of_le hl (by positivity)
    · rw [if_neg hx]
      simp only [Nat.cast_zero, zero_sub, neg_div]
      have hf : (⌊(n : ℝ) * |rs i|⌋₊ : ℝ) / n ≤ |rs i| := by
        rw [div_le_iff₀ hnr, mul_comm |rs i|]
        exact Nat.floor_le (by positivity)
      rw [abs_of_neg (lt_of_not_ge hx)] at hf ⊢
      linarith
  have heta : 0 < c.params.eta := c.valid.eta_pos
  have hrad : 0 < callRadius c := callRadius_pos c
  have hlip : 0 ≤ callLip c := callLip_nonneg c
  change max ((callLip c + (2 * overlap + 1) + 1) / c.params.eta)
    (max (2 / c.params.eta) (1 / callRadius c)) ≤ (n : ℝ) at hn
  have hA : (callLip c + (2 * overlap + 1) + 1) * (1 / (n : ℝ)) ≤ c.params.eta := by
    have := (div_le_iff₀ heta).mp ((le_max_left _ _).trans hn)
    rw [mul_one_div, div_le_iff₀ hnr]
    linarith
  have hB : 2 * (1 / (n : ℝ)) ≤ c.params.eta := by
    have := (div_le_iff₀ heta).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    rw [mul_one_div, div_le_iff₀ hnr]
    linarith
  have hC : 1 / (n : ℝ) ≤ callRadius c := by
    have := (div_le_iff₀ hrad).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    rw [div_le_iff₀ hnr]
    linarith
  have hF : ∀ i, |c.saddle.F r i - c.saddle.F rs i| ≤ callLip c * (1 / (n : ℝ)) :=
    call_local c hsol hu r hdom (fun i => (hrc i).trans hC) _ hrc
  have hrow := ((system_rowSupport_with c.reply.property.overlap :
      c.saddle.RowSupport _)).mass
  have hmu := c.saddle.mu_pos
  have hmu1 := c.saddle.mu_le_one
  have hH : ∀ a b : ℝ, |a - b| ≤ 1 / (n : ℝ) →
      |c.saddle.mu * H a - c.saddle.mu * H b| ≤ 1 / (n : ℝ) := by
    intro a b hab
    rw [← mul_sub, abs_mul, abs_of_pos hmu]
    exact (mul_le_of_le_one_left (abs_nonneg _) hmu1).trans ((H_lipschitz_r a b).trans hab)
  refine ⟨y, ⟨fun j => ?_, fun i => ?_, hdom⟩, fun j => ?_⟩
  · change |c.saddle.priceResidual r v j| ≤ _
    have hs := hsol.2.1 j
    have hMT : |c.saddle.MT r j - c.saddle.MT rs j| ≤ 1 / (n : ℝ) := by
      unfold SaddleSystem.MT
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i, |c.saddle.M i j| * (1 / (n : ℝ)) := Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hrc i) (abs_nonneg _)
        _ ≤ 1 * (1 / (n : ℝ)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (c.saddle.col_sum j) (by positivity)
        _ = _ := one_mul _
    have e : c.saddle.priceResidual r v j =
        (c.saddle.MT r j - c.saddle.MT rs j) +
          (c.saddle.mu * H (v j) - c.saddle.mu * H (vs j)) := by
      unfold SaddleSystem.priceResidual at hs ⊢
      linear_combination hs
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith [hH _ _ (hvc j)]
  · change |c.saddle.primalResidual r v i| ≤ _
    have hs := hsol.2.2 i
    have hMv : |c.saddle.Mv v i - c.saddle.Mv vs i| ≤ (2 * overlap + 1) * (1 / (n : ℝ)) := by
      unfold SaddleSystem.Mv
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j, |c.saddle.M i j| * (1 / (n : ℝ)) := Finset.sum_le_sum fun j _ => by
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hvc j) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := hrow i
          push_cast at this
          exact this
    have e : c.saddle.primalResidual r v i =
        (c.saddle.F r i - c.saddle.F rs i) - (c.saddle.Mv v i - c.saddle.Mv vs i) +
          (c.saddle.mu * H (r i) - c.saddle.mu * H (rs i)) := by
      unfold SaddleSystem.primalResidual at hs ⊢
      linear_combination hs
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) (hH _ _ (hrc i))).trans ?_
    linarith [hF i]
  · apply Nat.le_floor
    have hj : |vs j| ≤ initialBound c := by
      have h3 := Finset.single_le_sum (f := fun j => |vs j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
      have h4 : 0 ≤ ∑ i, |rs i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [hu.norm]
    have e : (Storage.read y.1.2.1 j.val).1 = truncateReal n (vs j) := by
      change (Storage.read (List.ofFn fun j => (truncateReal n (vs j), default)) j.val).1 = _
      simp [Storage.read, Coordinates.read, j.isLt]
    rw [e, canonical_normalize _ (truncateReal_canonical _ _), truncateReal_magnitude]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hj hnr.le)

end BlockFlow.Word
