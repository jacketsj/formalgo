import BlockFlow.Ipm.Driver.ScalarGridSettings
import BlockFlow.Rbcd.Scalar.GridResponse

/-! The actual uniform trial caps, coefficient bounds and local-error
scale suffice for the finite word response at the public grid settings.
The represented parameters may have accumulated error up to the
reference accuracy, provided their physical grid is at least as fine. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Impl BlockFlow.Ipm.GridTrim Engine.FixedGrid Engine.FixedGrid.Equation

variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- Produce all rounded-bracket and residual hypotheses of the word
scalar response from the original trial's public numerical bounds. -/
theorem scalarGrid_conditions (hd : d.Rep S) {R U Bmin Bmax epsilon e : ℝ} {s k Sg : Nat}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hh : 1 / dyadicScale R ^ 85 ≤ a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1 / dyadicScale R ^ (k + 10) ≤ Bmin)
    (hmax : Bmax ≤ dyadicScale R ^ 87)
    (hε : 1 / dyadicScale R ^ (33 * k + 1366) ≤ epsilon)
    (hf : ∀ c, |S.F 0 c| ≤ U) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (i : Fin S.q)
    (hRle : S.blockRate r v i ≤ rate U s)
    (hgrid : scalarGridMin R k ≤ Sg) {c : Coeffs}
    (hround : (a.gridParams r v i d).Rounded Sg c e) (he : e ≤ scalarGridError R k) :
    let x := scalarGridInput R k Sg c (ScalarData.upCap (cutoff U))
      (ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax)
    (a.gridParams r v i d).BracketConditions x e (a.h / 2) 100 (2 * a.responseBound (cutoff U)) ∧
      (a.gridParams r v i d).autoError x e (a.h / 2) 100 (2 * a.responseBound (cutoff U)) ≤
        a.rootError (cutoff U) epsilon ∧
      CoeffMagnitude (a.gridParams r v i d) (dyadicScale R ^ (4 * k + 100)) := by
  intro x
  let B := dyadicScale R
  let M := B ^ (4 * k + 100)
  let p := a.gridParams r v i d
  let T := 2 * a.responseBound (cutoff U)
  let alpha := a.h / 2
  let d0 := EquationParams.bracketMargin x
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hM : 1 ≤ M := one_le_pow₀ hB1
  have hupCount := scalar_upCap_log hR hU hUB
  have hdownCount := scalar_downCap_log hR hU hUB hs hmin hmax
  have hup : 2 ^ up x ≤ powerCap x := by
    change 2 ^ ScalarData.upCap (cutoff U) ≤ 2 ^ ((4 * k + 99) * scaleBits R)
    apply Nat.pow_le_pow_right (by decide)
    exact hupCount.trans (Nat.mul_le_mul_right _ (by omega))
  have hdown : 2 ^ down x ≤ powerCap x := by
    change 2 ^ ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax ≤
      2 ^ ((4 * k + 99) * scaleBits R)
    exact Nat.pow_le_pow_right (by decide) hdownCount
  have hdPow : (2 : ℝ) ^ down x ≤ B ^ (4 * k + 99) := by
    have hdPowN : (2 ^ down x : Nat) ≤ scalarGridPower R k := hdown
    have hh : (2 : ℝ) ^ down x ≤ (scalarGridPower R k : ℝ) := by exact_mod_cast hdPowN
    rw [scalarGridPower,gridAt_cast] at hh
    exact hh
  have hdInv : 1 / d0 ≤ M := by
    unfold d0 EquationParams.bracketMargin
    rw [one_div_one_div]
    calc
      _ ≤ B * B ^ (4 * k + 99) := mul_le_mul hB hdPow (by positivity) hB0.le
      _ = M := by unfold M; rw [← pow_succ']
  have hα : 0 < alpha := by unfold alpha; linarith [a.h_pos]
  have hαInv : 1 / alpha ≤ M := by
    unfold alpha
    rw [show 1 / (a.h / 2) = 2 * (1 / a.h) by ring]
    calc
      _ ≤ B * B ^ 85 := mul_le_mul hB (inv_le_power hB0 hh) (by positivity [a.h_pos]) hB0.le
      _ = B ^ 86 := by rw [← pow_succ']
      _ ≤ M := pow_le_pow_right₀ hB1 (by omega)
  have hA : |p.A| ≤ M := by
    change |S.F 0 (d.coord i) + a.B (d.coord i)| ≤ M
    have hF : |S.F 0 (d.coord i)| ≤ B ^ (k + 87) :=
      (hf _).trans (hUB.trans (pow_le_pow_right₀ hB1 (by omega)))
    have hcoef : |a.B (d.coord i)| ≤ B ^ (k + 87) := by
      rw [abs_of_pos (a.B_pos _)]
      exact (hb.upper _).trans (hmax.trans (pow_le_pow_right₀ hB1 (by omega)))
    exact (abs_add_le _ _).trans ((add_le_power_succ hB hF hcoef).trans
      (pow_le_pow_right₀ hB1 (by omega)))
  have hCoef : |p.B| ≤ M := by
    change |a.B (d.coord i)| ≤ M
    rw [abs_of_pos (a.B_pos _)]
    exact (hb.upper _).trans (hmax.trans (pow_le_pow_right₀ hB1 (by omega)))
  have hH : |p.h| ≤ M := by
    change |a.h| ≤ M
    rw [abs_of_pos a.h_pos]
    exact hhmax.trans ((constant_le_power hB (show (15 : ℝ) ≤ 2 ^ 4 by norm_num)).trans
      (pow_le_pow_right₀ hB1 (by omega)))
  have hT0 : 0 ≤ T := by unfold T; linarith [a.responseBound_nonneg (cutoff U)]
  have hT : T ≤ M := calc
    _ ≤ a.priceBound (cutoff U) := by unfold T ScalarData.priceBound; linarith
    _ ≤ B ^ (k + 87) := scalar_priceBound_power a hB hU hUB hdim hh
    _ ≤ _ := pow_le_pow_right₀ hB1 (by omega)
  have hd0 : 0 < d0 := by unfold d0 EquationParams.bracketMargin; positivity
  have pb : p.PrecisionBounds T d0 alpha 100 M :=
    ⟨hM,hT0,hT,hA,hCoef,hH,hd0,by norm_num,hα,hdInv,by norm_num; linarith,hαInv⟩
  have hω := scalar_rootError_lower a hR hU hUB hdim hh hε
  have budget := scalarGrid_budget hR pb hω
  have hSg : 0 < Sg := (gridAt_pos R _).trans_le hgrid
  have hq := scalarGridError_of_scale hR hgrid
  have hprec : p.h * EquationParams.bracketError x.1 e alpha ≤ d0 :=
    p.lower_precision_of_grid x hq he hα a.h_pos.le budget.2.2.1
  have hε0 : 0 < epsilon := (by positivity : 0 < 1 / B ^ (33 * k + 1366)).trans_le hε
  have hrate : 0 ≤ rate U s := by unfold rate; positivity
  have hc := a.grid_bracket_conditions hd hb hrate hε0 hf hreg i hRle hSg hround
    (he.trans budget.2.2.2.1) (he.trans (budget.2.2.2.2.trans (by norm_num)))
    rfl rfl hup hdown hprec
  have hRabs : |p.R| ≤ M := by
    change |S.blockRate r v i| ≤ M
    have hratepos : 0 < S.blockRate r v i := hc.r_pos.trans_le hc.rate
    rw [abs_of_pos hratepos]
    exact hRle.trans ((rate_power hB (by linarith) hUB hs).trans
      (pow_le_pow_right₀ hB1 (by omega)))
  have hρabs : |p.rho| ≤ M := by
    have huN : up x ≤ 2 ^ up x := Nat.lt_two_pow_self.le
    have hucast : (up x : ℝ) ≤ (2 : ℝ) ^ up x := by exact_mod_cast huN
    have hpCast : (2 : ℝ) ^ up x ≤ (scalarGridPower R k : ℝ) := by exact_mod_cast hup
    rw [scalarGridPower,gridAt_cast] at hpCast
    have hρ := hc.up_cap
    exact (show |p.rho| ≤ (up x : ℝ) by linarith).trans
      (hucast.trans (hpCast.trans (pow_le_pow_right₀ hB1 (by omega))))
  exact ⟨hc,EquationParams.autoError_le_of_budget hc hq he budget.1 budget.2.1,
    ⟨hA,hCoef,hRabs,hH,hρabs⟩⟩

/-- The word result under these public numerical settings is an actual
approximate block response with the original scalarPlan tolerance and
magnitude bound. -/
theorem scalarGrid_response (hd : d.Rep S) {R U epsilon e : ℝ} {k Sg : Nat}
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (i : Fin S.q)
    {c : Coeffs} {nd : Nat} {y : Parts}
    (hy : ScalarValid (scalarGridInput R k Sg c (ScalarData.upCap (cutoff U)) nd) y)
    (h : let x := scalarGridInput R k Sg c (ScalarData.upCap (cutoff U)) nd
      (a.gridParams r v i d).BracketConditions x e (a.h / 2) 100 (2 * a.responseBound (cutoff U)) ∧
        (a.gridParams r v i d).autoError x e (a.h / 2) 100 (2 * a.responseBound (cutoff U)) ≤
          a.rootError (cutoff U) epsilon ∧
        CoeffMagnitude (a.gridParams r v i d) (dyadicScale R ^ (4 * k + 100))) :
    let r' := Function.update r (d.coord i) (value Sg y)
    S.IsApproxBlockResponse r v i (a.rootError (cutoff U) epsilon) r' ∧
      ∀ c, |r' c| ≤ a.responseBound (cutoff U) :=
  a.grid_response hd hr hreg i hy h.1 rfl h.2.1

end BlockFlow.Ipm.Driver
