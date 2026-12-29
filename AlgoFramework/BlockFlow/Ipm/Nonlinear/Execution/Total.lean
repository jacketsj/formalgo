import BlockFlow.Ipm.Nonlinear.Execution.Counts
import BlockFlow.Ipm.Nonlinear.Execution.HandlerFee
import BlockFlow.Ipm.Nonlinear.Execution.Validated.Bound
import BlockFlow.Ipm.Nonlinear.Tape.Installed.TotalBound

/-! # Total near-linear scalar allowance

The count computation funds its initial scale search with the
installed tape length. One uniform action allowance covers the
inspected numerical handler, hierarchy sampling, and structural
validation. Stage setup and final checking use their already
proved public fee. Combining the polynomial bounds on all these
terms gives the total logarithmic exponent.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Gen Driver Raw Adaptive Parameters Sparse.Bounds Tape.Installed

variable {I : BlockInstance}

/-- Complete scalar allowance for the installed driver, including
initial scale/count computation and every scheduled action. -/
noncomputable def totalFee (d : Problem I) (a T : Nat) :=
  countFee d a T (installedBudget a d) +
    executeFee d T (inspectFee d +
      (Hierarchy.chargedCombinedFee d a + Validated.validationFee d + handlerFee d a T))

-- Sketch: The two input scans and full cost callback have the
-- explicit setup fee. Only the bounded scale search consumes
-- a multiple of the tape reservation; the public trial ceiling
-- consumes a multiple of the scale logarithm.
theorem countFee_linear (d : Problem I) (a T fuel : Nat) :
    (countFee d a T fuel:ℝ) ≤
      31*(mass I T:ℝ)+88+2*(fuel:ℝ)+
        6*(Nat.clog 2 (hierarchyTrialConstantNat a)+28:ℝ)*scaleBits d.R := by
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hfull : (CostTable.fullFee I.J I.K T:ℝ) ≤ 14*mass I T := by
    exact_mod_cast fullFee_le_mass hm T
  have hmM : (I.m:ℝ) ≤ mass I T := by exact_mod_cast edges_le_mass I T
  unfold countFee Setup.inputFee trialStepsFuel
  push_cast
  nlinarith only [hfull,hmM]

-- Sketch: Fund the initial scale/count computation by the
-- installed tape allowance. Choose one common exponent at
-- least the tape exponent, structural validation exponent, and
-- numerical handler exponent. Each lower-order fee fits the
-- common product MρW E^k. The action count costs two further
-- logarithmic powers, including all failure branches.
theorem totalFee_le (a : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : Nat, ∀ {I : BlockInstance} (d : Problem I) (T : Nat),
      (totalFee d a T:ℝ) ≤
        C * (mass I T:ℝ) * (d.L / Real.sqrt d.ε) *
          ((Tape.blockExponent I:ℝ)+1) * ((scaleBits d.R:ℝ)+1)^p := by
  obtain ⟨CB,hCB,b,hbudget⟩ := installedBudget_nearlinear a
  obtain ⟨CE,e,hextra⟩ := Validated.extraFee_poly a
  let k := max 27 (max b e)
  let F : ℝ := (Nat.clog 2 (hierarchyTrialConstantNat a):ℝ)+28
  let CC := 119+2*CB+6*F
  let CA := 10000+handlerCoefficient a+2*(CE:ℝ)
  let CX := 20000+4000*CA
  have hF : 0 ≤ F := by unfold F; positivity
  have hH := handlerCoefficient_nonneg a
  have hCC : 0 ≤ CC := by unfold CC; positivity
  have hCA : 0 ≤ CA := by unfold CA; positivity
  have hCX : 0 < CX := by unfold CX; positivity
  refine ⟨CC+CX,by positivity,k+2,?_⟩
  intro I d T
  let M : ℝ := mass I T
  let ell : ℝ := scaleBits d.R
  let E := ell+1
  let rho := d.L/Real.sqrt d.ε
  let W : ℝ := (Tape.blockExponent I:ℝ)+1
  let Q := M*rho*W
  let Y := Q*E^k
  let Z := Q*E^(k+2)
  have hM : 1 ≤ M := mass_one (I:=I) T d.edges
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hr : 1 ≤ rho := ratio_one (d:=d)
  have hr0 : 0 ≤ rho := zero_le_one.trans hr
  have he : 1 ≤ ell := ell_one (d:=d)
  have he0 : 0 ≤ ell := zero_le_one.trans he
  have hE : 1 ≤ E := by unfold E; linarith
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hW : 1 ≤ W := by
    unfold W
    linarith [Nat.cast_nonneg (α:=ℝ) (Tape.blockExponent I)]
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hQ : M ≤ Q := calc
    _ ≤ M*rho := le_mul_of_one_le_right hM0 hr
    _ ≤ Q := le_mul_of_one_le_right (mul_nonneg hM0 hr0) hW
  have hQ1 := hM.trans hQ
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have hk27 : 27 ≤ k := le_max_left _ _
  have hkb : b ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hke : e ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hY0 : 0 ≤ Y := mul_nonneg hQ0 (pow_nonneg hE0 _)
  have hZ0 : 0 ≤ Z := mul_nonneg hQ0 (pow_nonneg hE0 _)
  have hYM : M ≤ Y := hQ.trans (le_mul_of_one_le_right hQ0 (one_le_pow₀ hE))
  have hY1 : 1 ≤ Y := hM.trans hYM
  have hYell : ell ≤ Y := calc
    _ ≤ E := by unfold E; linarith
    _ ≤ E^k := by simpa only [pow_one] using pow_le_pow_right₀ hE (show 1 ≤ k by omega)
    _ ≤ Y := le_mul_of_one_le_left (pow_nonneg hE0 _) hQ1
  have hYZ : Y ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE (by omega)) hQ0
  have hbudget' : (installedBudget a d:ℝ) ≤ CB*Y := by
    have hm : (I.m:ℝ)*width I ≤ M := by
      change (I.m:ℝ)*width I ≤ (mass I T:ℝ)
      exact_mod_cast width_le_mass I T
    have hpow : E^b ≤ E^k := pow_le_pow_right₀ hE hkb
    calc
      _ ≤ CB*(I.m:ℝ)*width I*rho*W*E^b := hbudget d
      _ = CB*((I.m:ℝ)*width I*rho*W*E^b) := by ring
      _ ≤ CB*Y := by
        unfold Y Q
        gcongr
  have hCount : (countFee d a T (installedBudget a d):ℝ) ≤ CC*Y := by
    have hc := countFee_linear d a T (installedBudget a d)
    change _ ≤ 31*M+88+2*(installedBudget a d:ℝ)+6*F*ell at hc
    calc
      _ ≤ 31*M+88+2*(installedBudget a d:ℝ)+6*F*ell := hc
      _ ≤ 31*Y+88*Y+2*(CB*Y)+6*F*Y :=
        add_le_add
          (add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left hYM (by norm_num))
              (by linarith : (88:ℝ) ≤ 88*Y))
            (mul_le_mul_of_nonneg_left hbudget' (by norm_num)))
          (mul_le_mul_of_nonneg_left hYell (mul_nonneg (by norm_num) hF))
      _ = _ := by unfold CC; ring
  have hStage : (Stage.publicFee d T:ℝ) ≤ 10000*Y := by
    have hpow : ell^2 ≤ E^k :=
      (pow_le_pow_left₀ he0 (by unfold E; linarith) _).trans
        (pow_le_pow_right₀ hE (by omega))
    unfold Stage.publicFee
    push_cast
    change 10000*M*ell^2 ≤ 10000*Y
    rw [show 10000*M*ell^2=10000*(M*ell^2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hQ hpow (pow_nonneg he0 _) hQ0) (by norm_num)
  have hHandler : (inspectedFee d a T:ℝ) ≤ handlerCoefficient a*Y := by
    have hpow : ell^27 ≤ E^k :=
      (pow_le_pow_left₀ he0 (by unfold E; linarith) _).trans
        (pow_le_pow_right₀ hE hk27)
    calc
      _ ≤ handlerCoefficient a*M*rho*W*ell^27 := inspectedFee_le d a T
      _ = handlerCoefficient a*(Q*ell^27) := by unfold Q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hQ0) hH
  have hExtra : (Validated.extraFee d a:ℝ) ≤ 2*(CE:ℝ)*Y := by
    have hx : (Validated.extraFee d a:ℝ) ≤ (CE:ℝ)*((I.m:ℝ)+1)*E^e := by
      unfold E ell
      exact_mod_cast hextra d
    have hmM : (I.m:ℝ) ≤ M := by
      change (I.m:ℝ) ≤ (mass I T:ℝ)
      exact_mod_cast edges_le_mass I T
    have hm1 : (I.m:ℝ)+1 ≤ 2*M := by linarith
    have hpow : E^e ≤ E^k := pow_le_pow_right₀ hE hke
    calc
      _ ≤ (CE:ℝ)*((I.m:ℝ)+1)*E^e := hx
      _ ≤ (CE:ℝ)*(2*Q)*E^k := by
        gcongr
        exact hm1.trans (mul_le_mul_of_nonneg_left hQ (by norm_num))
      _ = _ := by unfold Y; ring
  have hAction : (actionLimit d.schedule:ℝ) ≤ 4000*E^2 := by
    have h := actionLimit_logSquare (f0:=d.f0) (L:=d.L) d.data.two_le
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he0 (by unfold E;linarith) _) (by norm_num))
  have hTerms : (Stage.publicFee d T:ℝ)+(inspectedFee d a T:ℝ)+Validated.extraFee d a ≤ CA*Y :=
    (add_le_add (add_le_add hStage hHandler) hExtra).trans_eq (by unfold CA;ring)
  have hMult : (actionLimit d.schedule:ℝ)*
      ((Stage.publicFee d T:ℝ)+(inspectedFee d a T:ℝ)+Validated.extraFee d a) ≤ 4000*CA*Z := calc
    _ ≤ (4000*E^2)*(CA*Y) := mul_le_mul hAction hTerms (by positivity) (by positivity)
    _ = _ := by unfold Z Y; rw [pow_add]; ring
  have hExec : (executeFee d T (inspectFee d+
      (Hierarchy.chargedCombinedFee d a+Validated.validationFee d+handlerFee d a T)):ℝ) ≤ CX*Z := by
    have hb : inspectFee d+(Hierarchy.chargedCombinedFee d a+Validated.validationFee d+handlerFee d a T)=
        inspectedFee d a T+Validated.extraFee d a := by
      unfold inspectedFee handlerFee Validated.extraFee
      omega
    rw [hb]
    unfold executeFee
    push_cast
    have hsZ := hStage.trans (mul_le_mul_of_nonneg_left hYZ (by norm_num))
    have heq : ((Stage.publicFee d T:ℝ)+((inspectedFee d a T:ℝ)+Validated.extraFee d a)) =
        (Stage.publicFee d T:ℝ)+(inspectedFee d a T:ℝ)+Validated.extraFee d a := by ring
    rw [heq]
    calc
      _ ≤ 10000*Z+(4000*CA*Z+10000*Z) := add_le_add hsZ (add_le_add hMult hsZ)
      _ = _ := by unfold CX;ring
  unfold totalFee
  push_cast
  calc
    _ ≤ CC*Z+CX*Z := add_le_add
      (hCount.trans (mul_le_mul_of_nonneg_left hYZ hCC)) hExec
    _ = _ := by unfold Z Q M rho W E ell;ring

end BlockFlow.Ipm.Nonlinear.Execution
