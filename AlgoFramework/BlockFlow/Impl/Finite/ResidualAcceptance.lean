import BlockFlow.Impl.Finite.ResidualBounds
import BlockFlow.Impl.Finite.ScatterRep
import BlockFlow.Algo.Solve

/-!
# Sound outward finite acceptance

The final checker uses an outward denominator lower guard and an
inward residual threshold. A public error allowance accounts for both
the approximate dyadic regularizer and the rounded barrier. Acceptance
implies the original saddle residual predicate. Any iterate with the
specified residual slack and scalar denominator margin is accepted.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Algo
open BlockFlow.Ipm.Driver Finset
open Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

variable {S : SaddleSystem}

/-- The integer norm threshold uses the original grid; both local
residual thresholds use the squared grid. -/
noncomputable def acceptanceControls (n : Nat) (U θ η τ : ℝ) : CheckControls :=
  (ceilReal n (cutoff U),ceilReal (n*n) (θ/4),⌊(n : ℝ)^2*(η-τ/2)⌋₊)

/-- All public assumptions needed to interpret the finite comparisons.
M bounds the dimensions, barrier coefficients and every active coordinate.
θ is the supplied solution denominator margin, and τ is the residual slack. -/
structure ResidualBudget (a : ScalarData S) (n : Nat) (U θ η τ M : ℝ) : Prop where
  grid_pos : 0 < n
  magnitude : 1 ≤ M
  primals : (S.N : ℝ) ≤ M
  prices : (S.p : ℝ) ≤ M
  cutoff : Budget.cutoff U ≤ M
  coefficient : ∀ c, |a.B c| ≤ M
  margin : 1/M ≤ θ
  denominator_error : M*(1/(n : ℝ)) ≤ θ/8
  residual_error : residualError M n ≤ τ/2
  slack_pos : 0 < τ
  slack_le : τ ≤ η

private theorem norm_bounds {n : Nat} {st : FiniteState S} {M U : ℝ}
    (hc : cutoff U ≤ M)
    (hr : (∑ c, |(decoded n st).1 c|)+(∑ j, |(decoded n st).2 j|)<cutoff U) :
    (∀ c, |value n (st.1 c)|≤M) ∧ (∀ j, |value n (st.2 j)|≤M) := by
  constructor
  · intro c
    have h := single_le_sum (f := fun c => |(decoded n st).1 c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    have hn : 0≤∑ j, |(decoded n st).2 j| := by positivity
    change |(decoded n st).1 c|≤M
    linarith
  · intro j
    have h := single_le_sum (f := fun j => |(decoded n st).2 j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have hn : 0≤∑ c, |(decoded n st).1 c| := by positivity
    change |(decoded n st).2 j|≤M
    linarith

theorem normAccept_iff {n : Nat} (hn : 0 < n)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (U θ η τ : ℝ) :
    t.2.2 < (acceptanceControls n U θ η τ).1 ↔
      (∑ c, |(decoded n st).1 c|)+∑ j, |(decoded n st).2 j| < cutoff U := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  rw [← not_le,← not_le,← ht.norm_value]
  change ¬ ceilReal n (cutoff U)≤t.2.2 ↔ _
  rw [ceilReal,Nat.ceil_le,le_div_iff₀ hnR,mul_comm]

/-- The natural floor is an exact inward comparison for an integer
numerator, so it creates no additional rounding allowance. -/
theorem residualAccept_iff {a : ScalarData S} {n : Nat} {U θ η τ M : ℝ}
    (b : ResidualBudget a n U θ η τ M) (p : Parts) :
    absNumerator p ≤ (acceptanceControls n U θ η τ).2.2 ↔
      |squaredValue n p| ≤ η-τ/2 := by
  have hnonneg : 0≤η-τ/2 := by linarith [b.slack_pos,b.slack_le]
  have hs : 0<(n : ℝ)^2 := by positivity [b.grid_pos]
  change absNumerator p ≤ ⌊(n : ℝ)^2*(η-τ/2)⌋₊ ↔ _
  rw [Nat.le_floor_iff (by positivity : 0≤(n : ℝ)^2*(η-τ/2))]
  have he := absNumerator_value (n*n) p
  unfold squaredValue
  rw [← he,Nat.cast_mul,← pow_two,div_le_iff₀ hs,mul_comm (η-τ/2)]

theorem denominatorGuard_bounds {a : ScalarData S} {n : Nat} {U θ η τ M : ℝ}
    (b : ResidualBudget a n U θ η τ M) :
    θ/4≤((acceptanceControls n U θ η τ).2.1 : ℝ)/(n : ℝ)^2 ∧
    ((acceptanceControls n U θ η τ).2.1 : ℝ)/(n : ℝ)^2≤3*θ/8 := by
  have hnR : (1 : ℝ)≤n := by exact_mod_cast b.grid_pos
  have hM : 0 < M := zero_lt_one.trans_le b.magnitude
  have hθ : 0 < θ := (by positivity : 0 < 1/M).trans_le b.margin
  have h := ceilReal_bound (Nat.mul_pos b.grid_pos b.grid_pos) (by positivity : 0≤θ/4)
  rw [show ((n*n : Nat) : ℝ)=(n : ℝ)^2 by push_cast; ring] at h
  have hunit : 1/(n : ℝ)^2≤M*(1/(n : ℝ)) := calc
    _ ≤ 1/(n : ℝ) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith [sq_nonneg ((n : ℝ)-1)])
    _ ≤ M*(1/(n : ℝ)) := by simpa using
      mul_le_mul_of_nonneg_right b.magnitude (by positivity : 0≤1/(n : ℝ))
  change θ/4 ≤ (ceilReal (n*n) (θ/4) : ℝ)/(n : ℝ)^2 ∧ _
  refine ⟨h.1,?_⟩
  change (ceilReal (n*n) (θ/4) : ℝ)/(n : ℝ)^2≤3*θ/8
  linarith [h.2,hunit,b.denominator_error]

private theorem checked_denom {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {n : Nat} (hn : 0 < n) {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (ctrl : CheckControls) (i : Fin S.q) :
    denomAccept (primalAt (s,parameters a R k g n U ss Bmin Bmax,t,ctrl) i.val)=true ↔
      (ctrl.2.1 : ℝ)/(n : ℝ)^2 ≤ 1+value n (truncateReal n a.h)*value n (st.1 (d.coord i)) := by
  let dot := rowDot (rowArgs (primalFrame (s,parameters a R k g n U ss Bmin Bmax,t,ctrl) i.val))
  rw [primalAt_eq hs ht R k g U ss Bmin Bmax ctrl i]
  exact denomAccept_iff (x := (n,truncateReal n S.mu,truncateReal n a.h,
    truncateReal n (S.F 0 (d.coord i)),truncateReal n (a.B (d.coord i)),st.1 (d.coord i),
    dot,ctrl.2.1,ctrl.2.2)) hn

/-- Every accepted represented state satisfies the original exact
domain and residual tests. -/
theorem residualCheck_sound (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    {U θ η τ M : ℝ} (b : ResidualBudget a n U θ η τ M)
    (R : ℝ) (k g : Nat) (ss Bmin Bmax : ℝ)
    (ha : check (s,parameters a R k g n U ss Bmin Bmax,t,acceptanceControls n U θ η τ)=true) :
    Passes S η (decoded n st) := by
  let ctrl := acceptanceControls n U θ η τ
  let x : CheckInput := (s,parameters a R k g n U ss Bmin Bmax,t,ctrl)
  have hc := (check_iff x).mp ha
  have hreg := (normAccept_iff b.grid_pos ht U θ η τ).mp hc.1
  obtain ⟨hr,hv⟩ := norm_bounds b.cutoff hreg
  have hguards := denominatorGuard_bounds b
  have hden (i : Fin S.q) :
      θ/4≤1+value n (truncateReal n a.h)*value n (st.1 (d.coord i)) := by
    have hi : i.val<x.1.1.length := hs.blocks.symm ▸ i.isLt
    have h := hc.2.2 i.val hi
    unfold primalAccept at h
    simp only [Bool.and_eq_true] at h
    have h' := h.1
    exact hguards.1.trans ((checked_denom b.grid_pos hs ht R k g U ss Bmin Bmax ctrl i).mp h')
  have htrue (c : Fin S.N) : θ/8≤1+a.h*value n (st.1 c) := by
    have h := hden (S.blk c)
    rw [hd.2.1 c] at h
    have he := abs_le.mp (denom_grid_error b.grid_pos (h := a.h) (st.1 c) (hr c))
    linarith [he.2,b.denominator_error]
  have hM : 0 < M := zero_lt_one.trans_le b.magnitude
  have hθ : 0 < θ := (by positivity : 0 < 1/M).trans_le b.margin
  have hd8 : 1/(8*M)≤θ/8 := by
    rw [show 1/(8*M)=(1/M)/8 by ring]
    linarith [b.margin]
  have hd4 : 1/(4*M)≤θ/4 := by
    rw [show 1/(4*M)=(1/M)/4 by ring]
    linarith [b.margin]
  have hdom : S.Dom (decoded n st).1 := (a.dom_iff _).mpr fun c =>
    (by positivity : 0<θ/8).trans_le (htrue c)
  refine ⟨?_,?_,hdom⟩
  · intro j
    have hj : j.val<x.1.2.2.length := hs.columns.symm ▸ j.isLt
    have h := hc.2.1 j.val hj
    have h' : absNumerator (priceRaw (priceArgs x j.val))≤ctrl.2.2 := of_decide_eq_true h
    have hb := (residualAccept_iff b _).mp h'
    have he := priceResidual_error b.grid_pos hs ht b.magnitude b.primals hr hv R k g U ss Bmin Bmax ctrl j
    have ht := abs_sub_le (S.priceResidual (decoded n st).1 (decoded n st).2 j)
      (squaredValue n (priceRaw (priceArgs x j.val))) 0
    simp only [sub_zero] at ht
    rw [abs_sub_comm (S.priceResidual _ _ _) _] at ht
    change _ ≤ |squaredValue n (priceRaw (priceArgs x j.val)) -
      S.priceResidual (decoded n st).1 (decoded n st).2 j|+_ at ht
    linarith [b.residual_error]
  · intro c
    let i := S.blk c
    have heq : d.coord i=c := hd.2.1 c
    have hi : i.val<x.1.1.length := hs.blocks.symm ▸ i.isLt
    have h := hc.2.2 i.val hi
    unfold primalAccept at h
    simp only [Bool.and_eq_true] at h
    have h := h.2
    have h' : absNumerator (primalRaw (primalAt x i.val))≤ctrl.2.2 := of_decide_eq_true h
    have hb := (residualAccept_iff b _).mp h'
    have he := primalResidual_error hd b.grid_pos hs ht b.magnitude b.prices hr hv b.coefficient
      hdom R k g U ss Bmin Bmax ctrl i (hd8.trans (htrue (d.coord i))) (hd4.trans (hden i))
    rw [heq] at he
    have ht := abs_sub_le (S.primalResidual (decoded n st).1 (decoded n st).2 c)
      (squaredValue n (primalRaw (primalAt x i.val))) 0
    simp only [sub_zero] at ht
    rw [abs_sub_comm (S.primalResidual _ _ _) _] at ht
    change _ ≤ |squaredValue n (primalRaw (primalAt x i.val)) -
      S.primalResidual (decoded n st).1 (decoded n st).2 c|+_ at ht
    linarith [b.residual_error]

/-- An iterate inside the norm cutoff with the stronger residual
margin and the true denominator margin passes the actual finite check. -/
theorem residualCheck_complete (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {n : Nat} {s : Static} (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    {U θ η τ M : ℝ} (b : ResidualBudget a n U θ η τ M)
    (R : ℝ) (k g : Nat) (ss Bmin Bmax : ℝ)
    (hreg : (∑ c, |(decoded n st).1 c|)+∑ j, |(decoded n st).2 j| < cutoff U)
    (hp : Passes S (η-τ) (decoded n st))
    (hmargin : ∀ c, θ/2≤1+a.h*value n (st.1 c)) :
    check (s,parameters a R k g n U ss Bmin Bmax,t,acceptanceControls n U θ η τ)=true := by
  let ctrl := acceptanceControls n U θ η τ
  let x : CheckInput := (s,parameters a R k g n U ss Bmin Bmax,t,ctrl)
  obtain ⟨hr,hv⟩ := norm_bounds b.cutoff hreg
  have hguards := denominatorGuard_bounds b
  have hM : 0 < M := zero_lt_one.trans_le b.magnitude
  have hθ : 0 < θ := (by positivity : 0 < 1/M).trans_le b.margin
  have hd8 : 1/(8*M)≤θ/8 := by rw [show 1/(8*M)=(1/M)/8 by ring]; linarith [b.margin]
  have hd4 : 1/(4*M)≤θ/4 := by rw [show 1/(4*M)=(1/M)/4 by ring]; linarith [b.margin]
  have hden (c : Fin S.N) : 3*θ/8≤1+value n (truncateReal n a.h)*value n (st.1 c) := by
    have he := abs_le.mp (denom_grid_error b.grid_pos (h := a.h) (st.1 c) (hr c))
    linarith [he.1,hmargin c,b.denominator_error]
  apply (check_iff x).mpr
  refine ⟨(normAccept_iff b.grid_pos ht U θ η τ).mpr hreg,?_,?_⟩
  · intro j hj
    let j' : Fin S.p := ⟨j,hs.columns ▸ hj⟩
    have he := priceResidual_error b.grid_pos hs ht b.magnitude b.primals hr hv
      R k g U ss Bmin Bmax ctrl j'
    have ht' := abs_sub_le (squaredValue n (priceRaw (priceArgs x j)))
      (S.priceResidual (decoded n st).1 (decoded n st).2 j') 0
    simp only [sub_zero] at ht'
    have h : |squaredValue n (priceRaw (priceArgs x j))| ≤ η-τ/2 := by
      linarith [hp.1 j',b.residual_error]
    exact decide_eq_true ((residualAccept_iff b _).mpr h)
  · intro i hi
    let i' : Fin S.q := ⟨i,hs.blocks ▸ hi⟩
    let c := d.coord i'
    have hdg : 1/(4*M)≤1+value n (truncateReal n a.h)*value n (st.1 c) :=
      hd4.trans ((by linarith : θ/4≤3*θ/8).trans (hden c))
    have hdt : 1/(8*M)≤1+a.h*value n (st.1 c) :=
      hd8.trans ((by linarith : θ/8≤θ/2).trans (hmargin c))
    have he := primalResidual_error hd b.grid_pos hs ht b.magnitude b.prices hr hv b.coefficient
      hp.2.2 R k g U ss Bmin Bmax ctrl i' hdt hdg
    have ht' := abs_sub_le (squaredValue n (primalRaw (primalAt x i)))
      (S.primalResidual (decoded n st).1 (decoded n st).2 c) 0
    simp only [sub_zero] at ht'
    have h : |squaredValue n (primalRaw (primalAt x i))| ≤ η-τ/2 := by
      linarith [hp.2.1 c,b.residual_error]
    have hguard := (checked_denom b.grid_pos hs ht R k g U ss Bmin Bmax ctrl i').mpr
      (hguards.2.trans (hden c))
    unfold primalAccept
    simp only [Bool.and_eq_true]
    exact ⟨hguard,decide_eq_true ((residualAccept_iff b _).mpr h)⟩

end BlockFlow.Impl.Finite
