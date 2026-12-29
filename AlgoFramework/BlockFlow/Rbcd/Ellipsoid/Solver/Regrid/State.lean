import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Coordinates
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Precision
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Containment

/-! # Geometric state represented by the regridded frame

The lower covariance sandwich and center error imply containment
of the original ellipsoid. The upper sandwich compares the regrid
to a slightly scaled ellipsoid, bounding its determinant and
transpose growth. The real factors occur only in the proof. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid Finset
open scoped BigOperators RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat} (b : OrthonormalBasis (Fin n) ℝ E)

-- Sketch: a retained positive ball forces both the factor and its
-- transpose to be invertible in finite dimension.
theorem valid_surjective {s : State E} {u : E} {r : ℝ} (hr : 0<r)
    (hs : s.Valid u r) : Function.Surjective s.factor ∧ Function.Surjective s.transpose := by
  have hd := retained_det hr hs.2
  have hdet : LinearMap.det s.factor≠0 := by
    intro he
    rw [he,abs_zero] at hd
    exact (not_lt_of_ge hd) (pow_pos hr _)
  refine ⟨(s.factor.equivOfDetNeZero hdet).surjective,
    (LinearMap.injective_iff_surjective).mp ?_⟩
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hn
  exact (pullback_ne_zero hr hs hn) hx

-- Sketch: a nonzero scalar dilation keeps the target factor surjective.
private theorem scaled_surjective {Q : E→ₗ[ℝ] E} (hQ : Function.Surjective Q)
    {a : ℝ} (ha : a≠0) : Function.Surjective (a • Q) := by
  intro y
  obtain ⟨x,hx⟩ := hQ (a⁻¹ • y)
  exact ⟨x,by change a • Q x=y; rw [hx,smul_smul,mul_inv_cancel₀ ha,one_smul]⟩

-- Sketch: use the exact coordinates of both centers and the
-- finite-coordinate truncation bound via the orthonormal isometry.
theorem regrid_center {S : Nat} (hS : 0<S) (γ : ℝ) (s t : State E)
    (hf : Dense.frame b t=decode S (frameWords S γ (Dense.frame b s))) :
    ‖t.center-s.center‖≤(n:ℝ)/S := by
  have he : b.repr t.center=WithLp.toLp 2 (fun i=>value S (centerWords S (Dense.frame b s).1 i)) := by
    ext i
    exact congrFun (congrArg Prod.fst hf) i
  have hs : b.repr s.center=WithLp.toLp 2 (Dense.frame b s).1 := rfl
  rw [←b.repr.norm_map,map_sub,he,hs]
  exact center_error_norm hS (Dense.frame b s).1

/-- A single dyadic regrid, preserving the retained ball and
bounding the increase in volume and every directional norm.
The output frame equals the explicit integer word interpretation. -/
theorem regrid_valid {s : State E} {u : E} {r γ : ℝ} {S : Nat}
    (hr : 0<r) (hs : s.Valid u r) (hγ : 0≤γ) (hS : 0<S)
    (hshape : 2*(n:ℝ)/S≤γ*r^2) (hcenter : (n:ℝ)/S≤γ*r) :
    ∃ t : State E, t.Valid u r ∧
      Dense.frame b t=decode S (frameWords S γ (Dense.frame b s)) ∧
      |LinearMap.det t.factor|≤(1+2*γ)^n*|LinearMap.det s.factor| ∧
      ∀ a : E, ‖t.transpose a‖≤(1+2*γ)*‖s.transpose a‖ := by
  let P := (Dense.frame b s).2
  let P' := shapeGrid S γ P
  have hp := frame_lower b s u hr hs
  have hsym := shapeGrid_symmetric S γ P (frame_symmetric b s hs.1)
  have hq (x : Fin n→ℝ) :
      (1+γ)^2*quadratic P x≤quadratic P' x ∧
      quadratic P' x≤(1+2*γ)^2*quadratic P x :=
    shapeGrid_sandwich hS γ r hγ hr P hp hshape x
  have hp' (x : Fin n→ℝ) : r^2*(∑ i,x i^2)≤quadratic P' x := by
    have h0 : 0≤quadratic P x := (by positivity : 0≤r^2*(∑ i,x i^2)).trans (hp x)
    exact (hp x).trans ((le_mul_of_one_le_left h0 (by nlinarith : 1≤(1+γ)^2)).trans (hq x).1)
  obtain ⟨t,ht,hTs,hTts,hframe⟩ := state_of_shape b hr
    (fun i=>value S (centerWords S (Dense.frame b s).1 i)) P' hsym hp'
  have hframe' : Dense.frame b t=decode S (frameWords S γ (Dense.frame b s)) := hframe
  have hP' : (Dense.frame b t).2=P' := congrArg Prod.snd hframe
  have hnorm (a : E) :
      (1+γ)*‖s.transpose a‖≤‖t.transpose a‖ ∧
      ‖t.transpose a‖≤(1+2*γ)*‖s.transpose a‖ := by
    have he := hq (Dense.coordinates b a)
    change (1+γ)^2*quadratic (Dense.frame b s).2 (Dense.coordinates b a)≤
      quadratic P' (Dense.coordinates b a) ∧
      quadratic P' (Dense.coordinates b a)≤(1+2*γ)^2*quadratic (Dense.frame b s).2 (Dense.coordinates b a) at he
    rw [←hP',frame_quadratic b s hs.1,frame_quadratic b t ht,←mul_pow,←mul_pow] at he
    exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp he.1,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he.2⟩
  have hc := (regrid_center b hS γ s t hframe').trans hcenter
  have hsupport (a : E) : ⟪a,s.center⟫+‖s.transpose a‖≤⟪a,t.center⟫+‖t.transpose a‖ := by
    have hdiff : ‖s.center-t.center‖≤γ*r := by rwa [norm_sub_rev]
    have hlow : r*‖a‖≤‖s.transpose a‖ := by
      by_cases ha : a=0
      · simp [ha]
      · exact transpose_lower hr hs ha
    have hshift : ⟪a,s.center-t.center⟫≤γ*‖s.transpose a‖ := calc
      _ ≤ ‖a‖*‖s.center-t.center‖ := real_inner_le_norm _ _
      _ ≤ ‖a‖*(γ*r) := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ = γ*(r*‖a‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hγ
    rw [inner_sub_right] at hshift
    linarith only [hshift,(hnorm a).1]
  have hcontains := ellipsoid_subset_of_support hs.1 ht hTs hTts hsupport
  have htvalid : t.Valid u r := ⟨ht,hs.2.trans hcontains⟩
  let fac : ℝ := 1+2*γ
  have hfac : 0<fac := by unfold fac; positivity
  have ⟨hss,hsts⟩ := valid_surjective hr hs
  have htr : Transpose (fac • s.factor) (fac • s.transpose) := by
    intro x y
    change ⟪fac • s.factor x,y⟫=⟪x,fac • s.transpose y⟫
    rw [real_inner_smul_left,real_inner_smul_right,hs.1]
  have hupper (a : E) : ⟪a,t.center⟫+‖t.transpose a‖≤
      ⟪a,t.center⟫+‖(fac • s.transpose) a‖ := by
    change _≤⟪a,t.center⟫+‖fac • s.transpose a‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hfac]
    exact add_le_add le_rfl (hnorm a).2
  have hsub := ellipsoid_subset_of_support ht htr (scaled_surjective hss hfac.ne')
    (scaled_surjective hsts hfac.ne') hupper
  have hdet := ellipsoid_det_le hsub
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  rw [LinearMap.det_smul,abs_mul,hn,abs_of_nonneg (pow_nonneg hfac.le _)] at hdet
  exact ⟨t,htvalid,hframe',hdet,fun a=>(hnorm a).2⟩

-- Sketch: the single public dyadic grid pays both of the
-- error hypotheses uniformly throughout the retained-ball run.
theorem regrid_valid_grid {s : State E} {u : E} {r : ℝ} (B : Nat)
    (hr : ((2:ℝ)^B)⁻¹≤r) (hs : s.Valid u r) :
    ∃ t : State E, t.Valid u r ∧
      Dense.frame b t=decode (grid n B) (frameWords (grid n B) (gamma n) (Dense.frame b s)) ∧
      |LinearMap.det t.factor|≤(1+2*gamma n)^n*|LinearMap.det s.factor| ∧
      ∀ a : E,‖t.transpose a‖≤(1+2*gamma n)*‖s.transpose a‖ := by
  have ⟨hS,hshape,hcenter⟩ := grid_adequate n B hr
  exact regrid_valid b ((by positivity : 0<((2:ℝ)^B)⁻¹).trans_le hr) hs
    (by unfold gamma; positivity) hS hshape hcenter

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
