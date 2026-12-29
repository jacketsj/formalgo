import BlockFlow.Ipm.Nonlinear.Size.Trial
import BlockFlow.Ipm.Driver.PathWork

/-!
# Leading near-linear count of nonlinear RBCD steps

Paper §§5.2–6. Retain the actual load-block width in the total-rate
bound. Substituting the sparse row overlap, hierarchy quality and
logarithmic number of batches gives a uniform iteration bound for
every live saddle call.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen
open BlockFlow.Rbcd.Budget

/-- Constant depending on the polynomial exponent of the cut oracle. -/
def trialConstant (j : ℕ) : ℝ :=
  20000 * 220000 * 1244 * 8 * ((j : ℝ) + 115)^4 * (30*j+872)

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ} (e : ParameterEnvelope c j)

include e

-- Sketch: U≤1244 size (overlap+1)ell and
-- rate≤220000(overlap+1)k U. Use the chosen conditioning coefficient,
-- contraction batch count and logarithm parameter.
theorem trial_nearlinear (k : ℕ) (hk : 1 ≤ k) :
    ((callPlan c k).K : ℝ) ≤ trialConstant j * (I.n + I.m) * k *
      ((overlap : ℝ) + 1)^2 * (q+1) * (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^5 := by
  let U := initialBound c
  let o : ℝ := overlap
  let b : ℝ := scaleBits d.R
  let size : ℝ := I.n + I.m
  let ell := c.params.ell
  let α := c.params.alpha
  have hU0 : 0 ≤ U := by linarith [initialBound_one c]
  have hsize0 : 0 ≤ size := by unfold size; positivity
  have ho0 : 0 ≤ o := by unfold o; positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hell : 1 ≤ ell := by linarith [e.parameters.ell_lower]
  have hell0 : 0 ≤ ell := by linarith
  have hα0 : 0 ≤ α := c.hyp.α_pos.le
  have hq := c.quality
  have hL : 0 ≤ d.L := by linarith [d.curvature.1]
  have hC : 0 ≤ d.L / Real.sqrt d.ε := by positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hUcoef : 19*o + 1200*ell + 25 ≤ 1244*(o+1)*ell := by
    nlinarith [mul_nonneg ho0 (sub_nonneg.mpr hell)]
  have hU : U ≤ 1244 * size * (o+1) * ell := calc
    _ ≤ (19*o+1200*ell+25)*size := e.U_linear
    _ ≤ 1244*(o+1)*ell*size := mul_le_mul_of_nonneg_right hUcoef hsize0
    _ = _ := by ring
  have hrate : rate U ((2*o+1)*k) ≤ 220000*(o+1)*k*U := by
    unfold rate
    apply mul_le_mul_of_nonneg_right _ hU0
    nlinarith [mul_nonneg ho0 (sub_nonneg.mpr hk')]
  have hrate' : rate U ((2*o+1)*k) ≤ 220000*1244*size*k*(o+1)^2*ell := calc
    _ ≤ _ := hrate
    _ ≤ 220000*(o+1)*k*(1244*size*(o+1)*ell) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by ring
  have hrate0 : 0 ≤ rate U ((2*o+1)*k) := by unfold rate; positivity
  have hK := trial_leading c e k
  push_cast at hK
  have hell4 : ell^4 ≤ (((j : ℝ)+115)*b)^4 := pow_le_pow_left₀ hell0 e.ell_log _
  calc
    ((callPlan c k).K : ℝ) ≤ 20000 * rate U ((2*o+1)*k) * α * ell^3 *
      ((30*(j : ℝ)+872)*b) := hK
    _ ≤ 20000*(220000*1244*size*k*(o+1)^2*ell)*
      (8*(q+1)*(d.L/Real.sqrt d.ε))*ell^3*((30*(j : ℝ)+872)*b) := by
        gcongr
        exact e.alpha_le
    _ = 20000*220000*1244*8*size*k*(o+1)^2*(q+1)*(d.L/Real.sqrt d.ε)*
      ell^4*((30*(j : ℝ)+872)*b) := by ring
    _ ≤ 20000*220000*1244*8*size*k*(o+1)^2*(q+1)*(d.L/Real.sqrt d.ε)*
      (((j : ℝ)+115)*b)^4*((30*(j : ℝ)+872)*b) := by gcongr
    _ = _ := by unfold trialConstant size o b; push_cast; ring

omit e in
/-- Uniform per-trial count for the hierarchy-backed nonlinear driver. -/
def hierarchyTrialConstant (a : ℕ) : ℝ :=
  trialConstant (cutDegree a) * 113^2 * ((qualityFactor a : ℝ) + 1)

omit e in
-- Sketch: Substitute the linear overlap and degree-17 quality bounds.
theorem hierarchy_trial_nearlinear (a k : ℕ) (hk : 1 ≤ k)
    (c : Call d (cutQuality d.R a) (cutOverlap d.R)) :
    ((callPlan c k).K : ℝ) ≤ hierarchyTrialConstant a * (I.n + I.m) * k *
      (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^24 := by
  let b : ℝ := scaleBits d.R
  have hb : 1 ≤ b := by
    change 1 ≤ (scaleBits d.R : ℝ)
    exact_mod_cast (show 1 ≤ scaleBits d.R from scaleBits_pos d.data.two_le)
  have ho0 : (cutOverlap d.R : ℝ) ≤ 112*b := by
    change (cutOverlap d.R : ℝ) ≤ 112 * (scaleBits d.R : ℝ)
    exact_mod_cast cutOverlap_le d.data.two_le
  have ho : (cutOverlap d.R : ℝ)+1 ≤ 113*b := by linarith
  have hq : cutQuality d.R a+1 ≤ ((qualityFactor a : ℝ)+1)*b^17 := by
    have hq0 := cutQuality_le d.data.two_le a
    have hb17 := one_le_pow₀ hb (n := 17)
    nlinarith only [hq0,hb17]
  have hq0 : 0 ≤ cutQuality d.R a := by linarith [cutQuality_one d.R a]
  have hL : 0 ≤ d.L := by linarith [d.curvature.1]
  have hC : 0 ≤ trialConstant (cutDegree a) := by unfold trialConstant; positivity
  calc
    _ ≤ trialConstant (cutDegree a)*(I.n+I.m)*k*((cutOverlap d.R : ℝ)+1)^2*
      (cutQuality d.R a+1)*(d.L/Real.sqrt d.ε)*b^5 :=
      trial_nearlinear c (hierarchy_envelope a c) k hk
    _ ≤ trialConstant (cutDegree a)*(I.n+I.m)*k*(113*b)^2*
      (((qualityFactor a : ℝ)+1)*b^17)*(d.L/Real.sqrt d.ε)*b^5 := by gcongr
    _ = _ := by unfold hierarchyTrialConstant b; ring

omit e in
/-- Total allocated RBCD steps of all retries in the scheduled solve,
allowing every call to use the full retry count. The list may contain
repeated calls, which each incur their own allowance. -/
-- Sketch: The rank bound limits the number of calls. Pointwise
-- bounds on their plan lengths sum without assuming independence.
theorem hierarchy_total_steps (a k : ℕ) (hk : 1 ≤ k)
    (calls : List (Call d (cutQuality d.R a) (cutOverlap d.R)))
    (hcount : calls.length ≤ actionLimit d.schedule) :
    (chosenRetries d.R a : ℝ) * (calls.map (fun c => ((callPlan c k).K : ℝ))).sum ≤
      4000 * (a+15 : ℝ) * hierarchyTrialConstant a * (I.n+I.m) * k *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^27 := by
  let b : ℝ := scaleBits d.R
  let C := hierarchyTrialConstant a * (I.n+I.m) * k * (d.L/Real.sqrt d.ε) * b^24
  have hL : 0 ≤ d.L := by linarith [d.curvature.1]
  have hC : 0 ≤ C := by unfold C hierarchyTrialConstant trialConstant b; positivity
  have hsum : (calls.map (fun c => ((callPlan c k).K : ℝ))).sum ≤ calls.length*C := by
    induction calls with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      have h := hierarchy_trial_nearlinear a k hk c
      linarith [ih (by simp at hcount; omega)]
  have hn : (calls.length : ℝ) ≤ 4000*b^2 := by
    have h := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
    exact (show (calls.length : ℝ) ≤ actionLimit d.schedule by exact_mod_cast hcount).trans h
  have hretry : (chosenRetries d.R a : ℝ) = (a+15)*b := by
    unfold chosenRetries b
    push_cast
    rfl
  calc
    _ ≤ (chosenRetries d.R a : ℝ) * (calls.length*C) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (chosenRetries d.R a : ℝ) * (4000*b^2*C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hC) (by positivity)
    _ = _ := by rw [hretry]; unfold C b; ring

end BlockFlow.Ipm.Nonlinear.Size
