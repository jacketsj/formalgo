import BlockFlow.Impl.Finite.ResidualRep
import BlockFlow.Rbcd.Scalar.Regularity

/-! The actual local finite residual values approximate the original
price and primal residuals at the decoded state. The finite barrier's
affine denominator has an outward guard; the real denominator is
therefore separated from zero before the residual error bound is used. -/

namespace BlockFlow.Impl.Finite
open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Ipm.Driver
open Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Residual

variable {S : SaddleSystem}

/-- A single public bound includes the exact row/column dots,
regularizer product, coefficient rounding and barrier quotient. -/
noncomputable def residualError (M : ℝ) (n : Nat) : ℝ := 100*M^4*(1/(n : ℝ))

private theorem error_power {M q : ℝ} (hM : 1≤M) (hq : 0≤q) :
    M^2*q≤M^4*q ∧ M*q≤M^4*q ∧ q≤M^4*q := by
  refine ⟨mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) hq,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hM (show 1≤4 by decide)) hq
  · simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hM : 1≤M^4) hq

theorem priceResidual_error {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    {s : Static} {n : Nat} (hn : 0<n) (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    {M : ℝ} (hM : 1≤M) (hN : (S.N : ℝ)≤M)
    (hr : ∀ c, |value n (st.1 c)|≤M) (hv : ∀ j, |value n (st.2 j)|≤M)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (ctrl : CheckControls) (j : Fin S.p) :
    |squaredValue n (priceRaw (priceArgs (s,parameters a R k g n U ss Bmin Bmax,t,ctrl) j.val)) -
      S.priceResidual (decoded n st).1 (decoded n st).2 j| ≤ residualError M n := by
  let q := 1/(n : ℝ)
  rw [priceArgs_eq hs ht R k g U ss Bmin Bmax ctrl j]
  rw [priceRaw_value (x := (n,truncateReal n S.mu,truncateReal n (S.g j),st.2 j,
    fullDot n (fun c => S.M c j) st.1,ctrl.2.2)) hn]
  have hg := (truncateReal_bound hn (S.g j)).2.le
  have hd := fullDot_error hn hM hN (fun c => S.M c j) st.1 hr
  have hμ : |S.mu|≤1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
  have hm := muH_grid_error hn hM hμ (st.2 j) (hv j)
  have hpow := error_power hM (show 0≤q by positivity)
  change |value n (truncateReal n (S.g j))+squaredValue n (fullDot n (fun c => S.M c j) st.1)+
    value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.2 j))-
    (S.g j+(∑ c, S.M c j*value n (st.1 c))+S.mu*H (value n (st.2 j)))|≤_
  rw [show value n (truncateReal n (S.g j))+squaredValue n (fullDot n (fun c => S.M c j) st.1)+
    value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.2 j))-
    (S.g j+(∑ c, S.M c j*value n (st.1 c))+S.mu*H (value n (st.2 j))) =
    (value n (truncateReal n (S.g j))-S.g j)+
    (squaredValue n (fullDot n (fun c => S.M c j) st.1)-(∑ c,S.M c j*value n (st.1 c)))+
    (value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.2 j))-S.mu*H (value n (st.2 j)))
    by ring]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hg hd)) hm)).trans ?_
  unfold residualError
  change q+M^2*q+3*M*q≤100*M^4*q
  linarith [hpow.1,hpow.2.1,hpow.2.2,show 0≤M^4*q by positivity]

theorem primalResidual_error {a : ScalarData S} {d : SysData ℝ S.N S.p S.q}
    (hd : d.Rep S) {s : Static} {n : Nat} (hn : 0<n) (hs : StaticRep a d n s)
    {t : Storage.Dynamic} {st : FiniteState S} (ht : DynamicRep n t st)
    {M : ℝ} (hM : 1≤M) (hp : (S.p : ℝ)≤M)
    (hr : ∀ c, |value n (st.1 c)|≤M) (hv : ∀ j, |value n (st.2 j)|≤M)
    (hB : ∀ c, |a.B c|≤M) (hdom : S.Dom (decoded n st).1)
    (R : ℝ) (k g : Nat) (U ss Bmin Bmax : ℝ) (ctrl : CheckControls) (i : Fin S.q)
    (hden : 1/(8*M)≤1+a.h*value n (st.1 (d.coord i)))
    (hdenGrid : 1/(4*M)≤1+value n (truncateReal n a.h)*value n (st.1 (d.coord i))) :
    |squaredValue n (primalRaw (primalAt (s,parameters a R k g n U ss Bmin Bmax,t,ctrl) i.val)) -
      S.primalResidual (decoded n st).1 (decoded n st).2 (d.coord i)| ≤ residualError M n := by
  let c := d.coord i
  let q := 1/(n : ℝ)
  let p := parameters a R k g n U ss Bmin Bmax
  let dot := rowDot (rowArgs (primalFrame (s,p,t,ctrl) i.val))
  let bar := barrierFraction n (add (truncateReal n (S.F 0 c)) (truncateReal n (a.B c)))
    (truncateReal n (a.B c)) (n,0) (truncateReal n a.h) (st.1 c)
  rw [primalAt_eq hs ht R k g U ss Bmin Bmax ctrl i]
  rw [primalRaw_value (x := (n,truncateReal n S.mu,truncateReal n a.h,truncateReal n (S.F 0 c),
    truncateReal n (a.B c),st.1 c,dot,ctrl.2.1,ctrl.2.2)) hn]
  have hbar := barrier_grid_error hn (f := S.F 0 c) hM (hB c) (st.1 c) (hr c) hden hdenGrid
  have hdot := fullDot_error hn hM hp (S.M c) st.2 hv
  have he : squaredValue n dot = squaredValue n (fullDot n (S.M c) st.2) :=
    rowDot_value_eq hd hs ht p ctrl i
  rw [← he] at hdot
  have hμ : |S.mu|≤1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
  have hm := muH_grid_error hn hM hμ (st.1 c) (hr c)
  have hpow := error_power hM (show 0≤q by positivity)
  unfold SaddleSystem.primalResidual
  rw [a.F_eq (decoded n st).1 hdom c]
  change |value n bar-squaredValue n dot+value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.1 c))-
    (S.F 0 c+a.B c-a.B c/(1+a.h*value n (st.1 c))-(∑ j,S.M c j*value n (st.2 j))+
      S.mu*H (value n (st.1 c)))|≤_
  rw [show value n bar-squaredValue n dot+
    value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.1 c))-
    (S.F 0 c+a.B c-a.B c/(1+a.h*value n (st.1 c))-(∑ j,S.M c j*value n (st.2 j))+
      S.mu*H (value n (st.1 c))) =
      (value n bar-(S.F 0 c+a.B c-a.B c/(1+a.h*value n (st.1 c))))-
        (squaredValue n dot-(∑ j,S.M c j*value n (st.2 j)))+
        (value n (truncateReal n S.mu)*value n (Dyadic.forward n (st.1 c))-S.mu*H (value n (st.1 c)))
    by ring]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hbar hdot)) hm)).trans ?_
  unfold residualError
  change 64*M^4*q+M^2*q+3*M*q≤100*M^4*q
  linarith [hpow.1,hpow.2.1,show 0≤M^4*q by positivity]

end BlockFlow.Impl.Finite
