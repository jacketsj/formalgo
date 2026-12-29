import BlockFlow.Ipm.Driver.GridFiniteStep
import BlockFlow.Ipm.Driver.GridAttempt
import BlockFlow.Rbcd.Scalar.GridProjectedTrial

/-! The full finite numerical state trajectory. Each selected local
arithmetic call is the actual fixed-grid source; the selector is its
rounded two-level law (realized by the integer tree queries). The
proof carries canonical dynamic prices and domain validity along the
stopped process. Cache access is expressed by its exact reference
value, so this theorem is a numerical trajectory contract, before
charging global sparse storage and tree maintenance. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo
open BlockFlow.Rbcd.Budget BlockFlow.Rbcd.SaddleSystem Finset
open Engine.Independent Engine.Stochastic Engine.FixedGrid

variable {S : SaddleSystem}

/-- The finite reference process for the original trial draws. -/
noncomputable def finiteProcess (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n D : Nat) (U s Bmin Bmax : ℝ) (hn : 0<n) :
    Process (Fin D × Fin D) (FiniteState S) where
  stop := fun st => decide (cutoff U  ≤  (∑ c, |(decoded n st).1 c|) + ∑ j, |(decoded n st).2 j|)
  step := fun st x =>
    match (SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U s) D
      (decoded n st).1 (decoded n st).2 x with
    | none => st
    | some l => finiteStep a d R k g n U s Bmin Bmax st l

/-- Each decoded transition is the grid step used in the drift theorem. -/
theorem finiteProcess_decoded_step (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n D : Nat) (U s Bmin Bmax : ℝ) (hn : 0<n) (st : FiniteState S)
    (x : Fin D × Fin D) :
    let approx := fun i => finiteResponse d n st.1 i (finiteRoot a d R k g n U s Bmin Bmax st i)
    let rounded := fun l => (decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).2
    decoded n ((finiteProcess a d R k g n D U s Bmin Bmax hn).step st x) =
      gridStep S ((SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U s) D
        (decoded n st).1 (decoded n st).2) approx rounded (decoded n st).1 (decoded n st).2 x := by
  intro approx rounded
  cases hsel : (SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U s) D
      (decoded n st).1 (decoded n st).2 x with
  | none => simp only [finiteProcess,gridStep,hsel]
  | some l =>
    simp only [finiteProcess,gridStep,hsel]
    apply Prod.ext
    · exact finiteStep_primal a d R k g n U s Bmin Bmax st l
    · rfl

/-- One actual finite numerical trial has the original quarter tail
bound with no externally supplied root or rounded-price functions. -/
theorem finite_trial_tail (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U Bmin Bmax ε η ζ radius LF : ℝ} {k g n s D K : Nat} [NeZero D] (hR : 2  ≤  R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hUB : U  ≤  dyadicScale R^(k+20)) (hs : (s : ℝ)  ≤  dyadicScale R^(k+2))
    (hrow : ∀ c, ∑ j, |S.M c j|  ≤  s) (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ s)
    (hh : 1/dyadicScale R^85  ≤  a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1/dyadicScale R^(k+10) ≤ Bmin) (hmax : Bmax ≤ dyadicScale R^87)
    (hε : 1/dyadicScale R^(33*k+1366)  ≤  ε) (hgrid : blockGridMin R k ≤ n)
    (hgu : n ≤ BlockFlow.Ipm.GridTrim.gridAt R g) (hn : 0<n)
    (b : TrialBudget S U s (a.priceBound (cutoff U)) radius LF η ζ ε s D K)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)) :
    let P := finiteProcess a d R k g n D U s Bmin Bmax hn
    let start : FiniteState S := (fun _ => (0,0),fun _ => (0,0))
    ((Law.uniform (Fin D × Fin D)).probability K
      (fun xs => P.stop (P.run xs start) = true ∨
        ζ  ≤  S.lyap rs vs (decoded n (P.run xs start)).1 (decoded n (P.run xs start)).2) : ℝ)  ≤  1/4 := by
  classical
  intro P start
  let B := dyadicScale R
  let M := blockMagnitude R k
  let Y := a.priceBound (cutoff U)
  let ρ := numerator U S.p S.q s / D + lam Y s*ε + gridSamplerError R k + priceLyapError R k
  let Inv := fun st : FiniteState S => ∀ j, canonical (st.2 j)
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0<B := by linarith
  have hU0 : 0 ≤ U := by linarith [hu.one_le]
  have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hY : 0 ≤ Y := (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have hYM : Y  ≤  M := (scalar_priceBound_power a hB hu.one_le hUB hu.dim hh).trans
    (pow_le_pow_right₀ (by linarith) (by omega))
  have hq : (S.q : ℝ) ≤ M := by
    let e : Fin S.q ≃ Fin S.N := ⟨d.coord,S.blk,hd.1,hd.2.1⟩
    have he : S.q=S.N := by simpa using Fintype.card_congr e
    rw [he]
    exact (show (S.N : ℝ) ≤ U by linarith [hu.dim,Nat.cast_nonneg (α := ℝ) S.p]).trans
      (hUB.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have he : 0<ε := (by positivity : 0<1/B^(33*k+1366)).trans_le hε
  have hzU : ζ ≤ U := b.gap_le.trans ((min_le_left _ _).trans hu.one_le)
  have hm0 := zero_le_one.trans (blockMagnitude_ge hR k)
  have hq0 : 0 ≤ blockGridError R k := div_nonneg zero_le_one (pow_nonneg hB0.le _)
  have hρ : 0 ≤ ρ := by
    have e₁ : 0 ≤ numerator U S.p S.q s/D := by unfold numerator; positivity
    have e₂ : 0 ≤ lam Y s*ε := by unfold lam; positivity
    have e₃ : 0 ≤ gridSamplerError R k := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm0 _)) hq0
    have e₄ : 0 ≤ priceLyapError R k := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm0 _)) (priceGrid_bounds hR k).1
    exact add_nonneg (add_nonneg (add_nonneg e₁ e₂) e₃) e₄
  have hbudget : K*ρ ≤ ζ/16 := grid_noise_budget (S := S) (L := s) hR b.gap hs0 hY
    (hε.trans b.error_le) b.sample b.error_le
  let mag := SamplingMagnitudes.ofGrid S n hn
  have hunit := blockGridError_of_scale hR hgrid
  have hmag := SamplingMagnitudes.ofGrid_accurate S hn hunit
  have hBg := ceilReal_bound (Nat.mul_pos hn hn) (zero_le_one.trans (rate_ge_one hu.one_le hs0))
  have hBer : gridRateCap n U s-rate U s ≤ blockGridError R k := hBg.2.le.trans
    ((div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hn) (by
      exact_mod_cast Nat.le_mul_of_pos_right n hn)).trans hunit)
  have hstart : Inv start := by intro j; exact Or.inl rfl
  have hobs : decoded n start = (0,0) := by
    apply Prod.ext <;> funext j <;> simp [decoded,start,value,raw]
  have hstop (st : FiniteState S) : P.stop st=true ↔ cutoff U  ≤
      (∑ c, |(decoded n st).1 c|) + ∑ j, |(decoded n st).2 j| := by
    simp [P,finiteProcess]
  have hlive (st : FiniteState S) (h : P.stop st=false) :
      (∑ c, |(decoded n st).1 c|)+∑ j, |(decoded n st).2 j| < cutoff U := by
    apply not_le.mp
    intro hh
    rw [(hstop st).2 hh] at h
    contradiction
  have hlocalContract (st : FiniteState S) (hv : Inv st) (hr : S.Dom (decoded n st).1) (hP : P.stop st=false) :=
    finiteStep_contracts a hd hR hu hUB hs hrow hh hhmax hb hmin hmax hε hgrid hgu st hv hr
      (hlive st hP) (resp (decoded n st).1 (decoded n st).2) (hresp _ _ hr)
  refine grid_projected_trial_tail hu hs0 b.gap hzU hρ b.length hbudget P (decoded n) Inv start
    hstart hobs hstop ?_ ?_
  · intro st hv hr hP x
    have hc : Inv (P.step st x) := by
      cases hsel : (SamplingMagnitudes.ofGrid S n hn).system.sel2 (gridRateCap n U s) D
          (decoded n st).1 (decoded n st).2 x with
      | none => simpa only [P,finiteProcess,hsel] using hv
      | some l =>
        simp only [P,finiteProcess,hsel]
        exact finiteStep_canonical a d R k g n U s Bmin Bmax st hv l
    refine ⟨hc,?_⟩
    rw [show decoded n (P.step st x) = _ from finiteProcess_decoded_step a d R k g n D U s Bmin Bmax hn st x]
    exact gridStep_dom hr _ _ _ (fun i => ((hlocalContract st hv hr hP).1 i).1) x
  · intro st hv hr hP
    have hlocal := hlocalContract st hv hr hP
    have h := grid_step_drift a hd (D := D) (L := s) hR hsol hu hrow hs0 he hr (hlive st hP) hYM hq mag hmag hBg.1 hBer hL
      (resp (decoded n st).1 (decoded n st).2)
      (fun i => finiteResponse d n st.1 i (finiteRoot a d R k g n U s Bmin Bmax st i))
      (hresp _ _ hr) hlocal.1 hlocal.2.1
      (fun l => (decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).2) hlocal.2.2
    change ∑ x, ((Law.uniform (Fin D × Fin D)).mass x : ℝ)*
      S.lyap rs vs (decoded n ((finiteProcess a d R k g n D U s Bmin Bmax hn).step st x)).1
        (decoded n ((finiteProcess a d R k g n D U s Bmin Bmax hn).step st x)).2 ≤ _
    simp_rw [finiteProcess_decoded_step]
    exact h

end BlockFlow.Ipm.Driver
