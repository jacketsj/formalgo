import BlockFlow.Rbcd.Ellipsoid.Solver.State

/-! # Central cuts with a one-sided approximate root

An upper approximation to the positive cut root shifts the center
less far along the normal. The new factor is enlarged by a fixed
small relative margin, accounting explicitly for that displacement
in the transformed unit ball. No approximation of the rank-one
shape update is needed. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rootMargin (d : ℝ) : ℝ := 1/(4*(d+1))
noncomputable def inflation (d : ℝ) : ℝ := 1+rootMargin d/d

/-- Relative approximation sufficient for the rounded central cut. -/
def RootClose (d t z : ℝ) : Prop := 0<t ∧ Real.sqrt t≤z ∧ z≤(1+rootMargin d)*Real.sqrt t

-- Sketch: The relative upper error bounds the missing fraction
-- of the exact center displacement by the same margin.
theorem root_fraction {d t z : ℝ} (hd : 2≤d) (h : RootClose d t z) :
    0≤1-Real.sqrt t/z ∧ 1-Real.sqrt t/z≤rootMargin d := by
  have hs := Real.sqrt_pos.mpr h.1
  have hz : 0<z := hs.trans_le h.2.1
  have he : 0≤rootMargin d := by unfold rootMargin; positivity
  constructor
  · have : Real.sqrt t/z≤1 := (div_le_one hz).mpr h.2.1
    linarith
  · have hb : z-Real.sqrt t≤rootMargin d*z := by
      nlinarith [mul_le_mul_of_nonneg_left h.2.1 he,h.2.2]
    rw [show 1-Real.sqrt t/z=(z-Real.sqrt t)/z by field_simp]
    exact (div_le_iff₀ hz).mpr hb

-- Sketch: On the unit normal the exact stretch is the parallel
-- radius. This identity converts the center discrepancy to a
-- translated vector in the new unit-ball coordinates.
theorem stretch_normal (d : ℝ) {u : E} (hu : ‖u‖=1) :
    stretch d u u=parallel d • u := by
  rw [stretch_apply,transverse_apply,real_inner_self_eq_norm_sq,hu]
  simp

-- Sketch: Add the displacement in the exact new coordinates,
-- whose parallel component is −(1−lam)/d. Dividing by the inflation
-- makes the witness norm at most one by the triangle inequality.
theorem approximate_contains {d lam : ℝ} (hd : 2≤d) (hlam : 0≤1-lam)
    (he : 1-lam≤rootMargin d) (c : E) (Q : E →ₗ[ℝ] E) {u : E} (hu : ‖u‖=1) :
    ellipsoid (newCenter d c Q u) (newFactor d Q u) ⊆
      ellipsoid (c+Q ((-lam/(d+1)) • u)) (inflation d • newFactor d Q u) := by
  have hd0 : 0<d := by linarith
  have hden : d+1≠0 := by linarith
  have hι : 0 < inflation d := by
    unfold inflation rootMargin
    positivity
  rintro x ⟨y,hy,rfl⟩
  let v : E := (-(1-lam)/d) • u
  refine ⟨(inflation d)⁻¹ • (y+v),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hι)]
    have hv : ‖v‖=(1-lam)/d := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hd0.le),hu,mul_one,neg_div,neg_neg]
    have hn : ‖y+v‖ ≤ inflation d := by
      calc
        _ ≤ ‖y‖+‖v‖ := norm_add_le _ _
        _ ≤ 1+rootMargin d/d := add_le_add hy (hv ▸ div_le_div_of_nonneg_right he hd0.le)
        _ = _ := rfl
    calc
      _ ≤ (inflation d)⁻¹*inflation d := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hι.le)
      _ = 1 := inv_mul_cancel₀ hι.ne'
  · have hv : stretch d u v=(-(1-lam)/(d+1)) • u := by
      unfold v
      rw [map_smul,stretch_normal d hu,smul_smul]
      congr 1
      unfold parallel
      field_simp
    change c+Q (shift d u)+Q (stretch d u y)=
      c+Q ((-lam/(d+1)) • u)+inflation d • (Q (stretch d u ((inflation d)⁻¹ • (y+v))))
    have hshift : shift d u=(-lam/(d+1)) • u+stretch d u v := by
      rw [hv,← add_smul,shift]
      congr 1
      field_simp
      ring
    rw [map_smul (stretch d u),map_smul Q (inflation d)⁻¹,smul_smul,mul_inv_cancel₀ hι.ne',one_smul,hshift]
    simp only [map_add]
    abel

variable [FiniteDimensional ℝ E]

/-- Actual rounded geometric state. The ratio uses the true root
only in this factor witness; the dense representation computes
its center directly from the supplied approximate root. -/
noncomputable def roundedAdvance (s : State E) (a : E) (z : ℝ) : State E :=
  let d : ℝ := Module.finrank ℝ E
  let u := normal s.transpose a
  let lam := Real.sqrt (cutMass s.factor s.transpose a)/z
  ⟨s.center+s.factor ((-lam/(d+1)) • u),
    inflation d • newFactor d s.factor u,
    inflation d • newTranspose d s.transpose u⟩

-- Sketch: The approximate center lies within the allowed shift
-- of the exact updated ellipsoid in its new unit coordinates.
-- The enlarged factor and transpose preserve their duality.
theorem rounded_valid {s : State E} {u a : E} {r z : ℝ} (hr : 0<r)
    (hd : 2≤Module.finrank ℝ E) (hs : s.Valid u r) (ha : a≠0)
    (hc : Metric.closedBall u r ⊆ {x | ⟪a,x-s.center⟫≤0})
    (hz : RootClose (Module.finrank ℝ E) (cutMass s.factor s.transpose a) z) :
    (roundedAdvance s a z).Valid u r := by
  have hn := pullback_ne_zero hr hs ha
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  obtain ⟨hl,he⟩ := root_fraction hd' hz
  constructor
  · intro x y
    change ⟪inflation (Module.finrank ℝ E) • newFactor (Module.finrank ℝ E) s.factor (normal s.transpose a) x,y⟫ =
      ⟪x,inflation (Module.finrank ℝ E) • newTranspose (Module.finrank ℝ E) s.transpose (normal s.transpose a) y⟫
    rw [real_inner_smul_left,real_inner_smul_right,new_transpose _ _ hs.1]
  · exact ((Set.subset_inter hs.2 hc).trans
      (transpose_contains hd' s.center a s.factor s.transpose hs.1 hn)).trans
      (approximate_contains hd' hl he s.center s.factor (normal_unit s.transpose hn))

end BlockFlow.Rbcd.Ellipsoid.Solver
