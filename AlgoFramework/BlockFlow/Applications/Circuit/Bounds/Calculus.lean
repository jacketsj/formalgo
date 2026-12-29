import BlockFlow.Applications.Circuit.Bounds.Jet
import BlockFlow.Gen.Curvature

/-! # Realization of jets by actual derivatives

The algebraic bounds apply to triples of real numbers. These
lemmas identify those triples with derivatives of real functions
along a line, using local twice continuous differentiability.
-/
namespace BlockFlow.Applications.Circuit.Bounds

open Filter
open scoped Topology

noncomputable def jet (f : ℝ → ℝ) : Jet :=
  ⟨f 0,deriv f 0,iteratedDeriv 2 f 0⟩

theorem jet_affine (a b : ℝ) : jet (fun t => a+t*b) = ⟨a,b,0⟩ := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
  have he : deriv (fun t : ℝ => a+t*b) 0 = b := by rw [hd.deriv,one_mul]
  unfold jet
  rw [he,Gen.Curvature.iteratedDeriv_two_affine]
  simp

theorem jet_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    jet (fun t => f t+g t) = (jet f).add (jet g) := by
  unfold jet Jet.add
  rw [deriv_fun_add (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    iteratedDeriv_fun_add hf hg]

theorem jet_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    jet (fun t => f t*g t) = (jet f).mul (jet g) := by
  have he : iteratedDeriv 2 (fun t => f t*g t) 0 =
      iteratedDeriv 2 f 0*g 0+2*deriv f 0*deriv g 0+f 0*iteratedDeriv 2 g 0 := by
    rw [iteratedDeriv_fun_mul hf hg]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,Nat.choose]
    ring
  unfold jet Jet.mul
  rw [deriv_fun_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),he]

-- Sketch: The first derivative identity holds throughout a
-- neighborhood by smoothness and nonvanishing. Differentiate that
-- identity using the product and quotient rules at the base point.
theorem jet_inv {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 ≠ 0) :
    jet (fun t => (f t)⁻¹) = (jet f).inv := by
  have hdf := hf.differentiableAt (by norm_num)
  have hddf := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hl : deriv (fun t => (f t)⁻¹) =ᶠ[𝓝 0] (fun t => -deriv f t/(f t)^2) := by
    filter_upwards [hf.eventually (by norm_num),hf.continuousAt.eventually_ne h0] with t ht hn
    exact deriv_fun_inv'' (ht.differentiableAt (by norm_num)) hn
  have hd := (hddf.hasDerivAt.neg).fun_div (hdf.hasDerivAt.pow 2) (pow_ne_zero 2 h0)
  simp only [Pi.neg_apply,Pi.pow_apply] at hd
  have h2 : iteratedDeriv 2 (fun t => (f t)⁻¹) 0 =
      (2*(deriv f 0)^2-f 0*iteratedDeriv 2 f 0)/(f 0)^3 := by
    rw [Gen.Curvature.iteratedDeriv_two_eq,Gen.Curvature.iteratedDeriv_two_eq,hl.deriv_eq,hd.deriv]
    norm_num
    field_simp [h0]
    ring
  unfold jet Jet.inv
  rw [deriv_fun_inv'' hdf h0,h2]

theorem jet_div {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (h0 : g 0 ≠ 0) :
    jet (fun t => f t/g t) = (jet f).mul (jet g).inv := by
  simpa only [div_eq_mul_inv] using
    (jet_mul hf (hg.inv h0)).trans (congrArg ((jet f).mul) (jet_inv hg h0))

end BlockFlow.Applications.Circuit.Bounds
