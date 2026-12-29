import BlockFlow.Gen.Piecewise.FiniteMeanValue
import BlockFlow.Gen.Curvature.Smooth

/-! # Taylor upper bounds with finite breakpoints

A continuously differentiable line has a continuous first
derivative. A uniform upper bound on its second derivative
outside finitely many points bounds the slope increments,
then bounds the first-order Taylor remainder everywhere on
the closed interval.
-/
namespace BlockFlow.Gen.Piecewise

open Set Curvature

-- Sketch: Subtract the linear function M*t from the continuous
-- first derivative. Its derivative is nonpositive on every
-- smooth piece, so the endpoint comparison applies.
theorem derivative_upper {g : ℝ → ℝ} {a b M : ℝ} (bad : Finset ℝ) (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t)
    (h2 : ∀ t ∈ Ioo a b, t ∉ bad →
      ContDiffAt ℝ 2 g t ∧ iteratedDeriv 2 g t ≤ M) :
    deriv g b ≤ deriv g a + M*(b-a) := by
  let f (t : ℝ) := deriv g t-M*t
  let d (t : ℝ) := deriv (deriv g) t-M
  have hc : ContinuousOn f (Icc a b) := by
    intro t ht
    have hd := ((h1 t ht).derivWithin (m := 0) (by norm_num)).continuousAt
    exact (hd.sub (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  have hs (t : ℝ) (ht : t ∈ Ioo a b) (hb : t ∉ bad) : HasDerivAt f (d t) t ∧ d t ≤ 0 := by
    obtain ⟨hDiff,hM⟩ := h2 t ht hb
    have hdd := (hDiff.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hf : HasDerivAt f (deriv (deriv g) t - M*1) t :=
      hdd.hasDerivAt.sub ((hasDerivAt_id' t).const_mul M)
    rw [mul_one] at hf
    rw [iteratedDeriv_two_eq] at hM
    exact ⟨hf,sub_nonpos.mpr hM⟩
  have h := endpoint_le f d bad hab hc hs
  dsimp [f] at h
  linarith

-- Sketch: Apply the first derivative comparison on each prefix
-- of the interval, then subtract the tangent and the upper
-- quadratic from the original function. Its derivative is
-- nonpositive everywhere in the open interval.
theorem taylor_upper {g : ℝ → ℝ} {a b M : ℝ} (bad : Finset ℝ) (hab : a ≤ b)
    (h1 : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 g t)
    (h2 : ∀ t ∈ Ioo a b, t ∉ bad →
      ContDiffAt ℝ 2 g t ∧ iteratedDeriv 2 g t ≤ M) :
    g b ≤ g a + (b-a)*deriv g a + M/2*(b-a)^2 := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : deriv g t ≤ deriv g a+M*(t-a) :=
    derivative_upper bad ht.1
      (fun s hs => h1 s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs hbad => h2 s ⟨hs.1,hs.2.trans_le ht.2⟩ hbad)
  let f (t : ℝ) := g t-g a-(t-a)*deriv g a-M/2*(t-a)^2
  let d (t : ℝ) := deriv g t-deriv g a-M*(t-a)
  have hc : ContinuousOn f (Icc a b) := by
    have hg : ContinuousOn g (Icc a b) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    unfold f
    fun_prop
  have hs (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (d t) t ∧ d t ≤ 0 := by
    have hg := ((h1 t ⟨ht.1.le,ht.2.le⟩).differentiableAt (by norm_num)).hasDerivAt
    have hl := (hasDerivAt_id' t).sub_const a
    have htay := ((hg.sub_const (g a)).sub (hl.mul_const (deriv g a))).sub
      ((hl.pow 2).const_mul (M/2))
    have htay' : HasDerivAt f
        (deriv g t-1*deriv g a-M/2*((2 : ℝ)*(t-a)^(2-1 : ℕ)*1)) t := htay
    have hcoeff : deriv g t-1*deriv g a-M/2*((2 : ℝ)*(t-a)^(2-1 : ℕ)*1) = d t := by
      dsimp [d]
      norm_num
      ring
    exact ⟨hcoeff ▸ htay',by dsimp [d]; linarith [hd t ⟨ht.1.le,ht.2.le⟩]⟩
  have h := endpoint_le f d ∅ hab hc (fun t ht _ => hs t ht)
  have hfa : f a = 0 := by simp [f]
  rw [hfa] at h
  dsimp [f] at h
  linarith

end BlockFlow.Gen.Piecewise
