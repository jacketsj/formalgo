import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Cut

/-! # Spectral growth of the rounded covariance

The rank-one correction in the square of a central stretch is
nonnegative. Bounding the logarithmic dilation by the inverse
square of dimension keeps the entire run's factor exponent
linear in the logarithm of the radius ratio. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: the squared stretch is the perpendicular squared
-- radius times the identity minus a positive semidefinite
-- rank-one correction.
theorem stretch_spectral {d : ℝ} (hd : 2≤d) {u : E} (hu : ‖u‖=1) (x : E) :
    ‖stretch d u x‖≤Real.exp (2/(d+1)^2)*‖x‖ := by
  have hd0 : 0<d^2-1 := by nlinarith
  have hd1 : 0<d+1 := by linarith
  have h : ‖stretch d u x‖^2≤(d^2/(d^2-1))*‖x‖^2 := by
    rw [←real_inner_self_eq_norm_sq,stretch_transpose d u,stretch_square hd hu,
      real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm x u]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_nonneg (show 0≤2/(d+1) by positivity) (sq_nonneg ⟪x,u⟫)
    nlinarith
  have hc : 1/(d^2-1)≤4/(d+1)^2 := by
    apply (div_le_div_iff₀ hd0 (sq_pos_of_pos hd1)).mpr
    nlinarith
  have hq : d^2/(d^2-1)≤Real.exp (4/(d+1)^2) := calc
    _ = 1+1/(d^2-1) := by field_simp; ring
    _ ≤ 1+4/(d+1)^2 := by linarith
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4/(d+1)^2)
  have he : (Real.exp (2/(d+1)^2))^2=Real.exp (4/(d+1)^2) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,he]
  exact h.trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

-- Sketch: the root inflation spends at most 1/(2(d+1)^2)
-- in log radius, uniformly for d≥2.
theorem inflation_spectral {d : ℝ} (hd : 2≤d) :
    inflation d≤Real.exp (1/(2*(d+1)^2)) := by
  have hd0 : 0<d := by linarith
  have hd1 : 0<d+1 := by linarith
  have h : 1/(4*(d+1))/d≤1/(2*(d+1)^2) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  unfold inflation rootMargin
  exact (add_le_add (le_refl 1) h).trans (by
    simpa only [add_comm] using Real.add_one_le_exp (1/(2*(d+1)^2)))

-- Sketch: regridding spends at most 1/(16(d+1)^2) in log radius.
theorem regrid_spectral (n : Nat) :
    1+2*gamma n≤Real.exp (1/(16*((n:ℝ)+1)^2)) := by
  have h : 2*gamma n=1/(16*((n:ℝ)+1)^2) := by
    unfold gamma
    have hp : (n:ℝ)+1≠0 := by positivity
    field_simp
    ring
  rw [h]
  simpa only [add_comm] using Real.add_one_le_exp (1/(16*((n:ℝ)+1)^2))

variable [FiniteDimensional ℝ E]

-- Sketch: the actual rounded cut composes the central stretch
-- with a scalar dilation. Combine their exponential bounds.
theorem rounded_spectral {s : State E} {a : E} {z W : ℝ}
    (hd : 2≤Module.finrank ℝ E) (ha : s.transpose a≠0)
    (hW : 0≤W) (hb : TransposeBound s W) :
    TransposeBound (roundedAdvance s a z)
      (Real.exp ((5:ℝ)/(2*((Module.finrank ℝ E:ℝ)+1)^2))*W) := by
  let d : ℝ := Module.finrank ℝ E
  have hd' : 2≤d := by unfold d; exact_mod_cast hd
  have hi := inflation_upper hd'
  intro v
  change ‖inflation d • stretch d (normal s.transpose a) (s.transpose v)‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hi.1]
  calc
    _ ≤ Real.exp (1/(2*(d+1)^2))*(Real.exp (2/(d+1)^2)*‖s.transpose v‖) :=
      mul_le_mul (inflation_spectral hd') (stretch_spectral hd' (normal_unit s.transpose ha) _)
        (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (1/(2*(d+1)^2))*(Real.exp (2/(d+1)^2)*(W*‖v‖)) := by
      gcongr
      exact hb v
    _ = _ := by
      rw [←mul_assoc (Real.exp (2/(d+1)^2)),←mul_assoc,←mul_assoc,←Real.exp_add]
      congr 2
      apply congrArg Real.exp
      change 1/(2*(d+1)^2)+2/(d+1)^2=5/(2*(d+1)^2)
      have hp : d+1≠0 := by linarith
      field_simp
      ring

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
