import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Quadratic
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Factor
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedRange

/-! # Shape coordinates and proof-only factors

Retain the existing dense matrix representation. A symmetric
matrix is determined by its quadratic form, so the factor supplied
by the positive quadratic bound represents exactly the stored shape
in any orthonormal basis. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Finset
open scoped BigOperators RealInnerProductSpace

variable {n : Nat}

-- Sketch: a pair of single-coordinate vectors selects exactly its
-- addressed matrix entry from the bilinear form.
private theorem bilinear_single (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ a,∑ b,(Pi.single i (1:ℝ) : Fin n→ℝ) a*P a b*(Pi.single j (1:ℝ) : Fin n→ℝ) b)=P i j := by
  simp [Pi.single_apply,ite_mul,mul_ite]

-- Sketch: a singleton direction reads a diagonal entry.
theorem quadratic_single (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadratic P (Pi.single i 1)=P i i := bilinear_single P i i

-- Sketch: expand the sum of two singleton directions and read
-- the four matrix entries.
theorem quadratic_two (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    quadratic P (Pi.single i 1+Pi.single j 1)=P i i+P i j+P j i+P j j := by
  simp only [quadratic,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  rw [bilinear_single,bilinear_single,bilinear_single,bilinear_single]
  ring

-- Sketch: equal quadratic forms give equal diagonals and equal
-- symmetric off-diagonals using the sums of singleton directions.
theorem quadratic_injective (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j,P i j=P j i) (hQ : ∀ i j,Q i j=Q j i)
    (h : ∀ x,quadratic P x=quadratic Q x) : P=Q := by
  have hd (i : Fin n) : P i i=Q i i := by
    simpa only [quadratic_single] using h (Pi.single i 1)
  funext i j
  have he := h (Pi.single i 1+Pi.single j 1)
  rw [quadratic_two,quadratic_two,hd i,hd j,←hP i j,←hQ i j] at he
  linarith only [he]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin n) ℝ E)

-- Sketch: the frame entries are inner products against the
-- represented shape, hence pairwise symmetric by transposition.
theorem frame_symmetric (s : State E) (ht : Transpose s.factor s.transpose) :
    ∀ i j,(Dense.frame b s).2 i j=(Dense.frame b s).2 j i := by
  intro i j
  change Dense.coordinates b (shape s.factor s.transpose (b j)) i =
    Dense.coordinates b (shape s.factor s.transpose (b i)) j
  rw [Dense.coordinate_inner,Dense.coordinate_inner]
  change ⟪b i,s.factor (s.transpose (b j))⟫ = ⟪b j,s.factor (s.transpose (b i))⟫
  calc
    _ = ⟪s.factor (s.transpose (b j)),b i⟫ := real_inner_comm _ _
    _ = ⟪s.transpose (b j),s.transpose (b i)⟫ := ht _ _
    _ = ⟪s.transpose (b i),s.transpose (b j)⟫ := real_inner_comm _ _
    _ = ⟪s.factor (s.transpose (b i)),b j⟫ := (ht _ _).symm
    _ = _ := real_inner_comm _ _

-- Sketch: the existing mass-coordinate identity expresses the
-- quadratic form as the squared pulled-back normal length.
theorem frame_quadratic (s : State E) (ht : Transpose s.factor s.transpose) (x : E) :
    quadratic (Dense.frame b s).2 (Dense.coordinates b x)=‖s.transpose x‖^2 := by
  rw [←cutMass_eq ht,←Dense.mass_coordinates b s x]
  unfold quadratic Dense.matVec
  simp only [mul_sum,mul_assoc]

-- Sketch: orthonormal coordinates carry every Euclidean vector
-- and preserve its squared norm, so transpose_lower bounds the
-- entire matrix quadratic form.
theorem frame_lower (s : State E) (u : E) {r : ℝ} (hr : 0<r) (hs : s.Valid u r)
    (x : Fin n→ℝ) : r^2*(∑ i,x i^2)≤quadratic (Dense.frame b s).2 x := by
  let a := b.repr.symm (WithLp.toLp 2 x)
  have ha : Dense.coordinates b a=x := by
    funext i
    change b.repr (b.repr.symm (WithLp.toLp 2 x)) i=x i
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hnorm : ‖a‖^2=∑ i,x i^2 := by
    unfold a
    rw [LinearIsometryEquiv.norm_map,PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  rw [←hnorm,←ha,frame_quadratic b s hs.1]
  by_cases hz : a=0
  · simp [hz]
  · have he := transpose_lower hr hs hz
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) he _

-- Sketch: transport the finite-coordinate positive factor along
-- the original orthonormal basis. The quadratic relation and
-- symmetry identify the frame exactly by polarization.
theorem state_of_shape {r : ℝ} (hr : 0<r)
    (c : Dense.Vec ℝ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j,P i j=P j i)
    (hp : ∀ x : Fin n→ℝ,r^2*(∑ i,x i^2)≤quadratic P x) :
    ∃ t : State E, Transpose t.factor t.transpose ∧
      Function.Surjective t.factor ∧ Function.Surjective t.transpose ∧
      Dense.frame b t=(c,P) := by
  obtain ⟨Q,Qt,ht,hQ,hQt,hq⟩ := factor hr P hs hp
  let T : E→ₗ[ℝ] E :=
    b.repr.symm.toLinearEquiv.toLinearMap.comp (Q.comp b.repr.toLinearEquiv.toLinearMap)
  let Tt : E→ₗ[ℝ] E :=
    b.repr.symm.toLinearEquiv.toLinearMap.comp (Qt.comp b.repr.toLinearEquiv.toLinearMap)
  have hT : Transpose T Tt := by
    intro x y
    change ⟪b.repr.symm (Q (b.repr x)),y⟫=⟪x,b.repr.symm (Qt (b.repr y))⟫
    rw [←b.repr.inner_map_map,LinearIsometryEquiv.apply_symm_apply]
    rw [←b.repr.inner_map_map x,LinearIsometryEquiv.apply_symm_apply]
    exact ht _ _
  have hTs : Function.Surjective T := by
    intro x
    obtain ⟨y,hy⟩ := hQ (b.repr x)
    refine ⟨b.repr.symm y,?_⟩
    change b.repr.symm (Q (b.repr (b.repr.symm y)))=x
    rw [LinearIsometryEquiv.apply_symm_apply,hy,LinearIsometryEquiv.symm_apply_apply]
  have hTts : Function.Surjective Tt := by
    intro x
    obtain ⟨y,hy⟩ := hQt (b.repr x)
    refine ⟨b.repr.symm y,?_⟩
    change b.repr.symm (Qt (b.repr (b.repr.symm y)))=x
    rw [LinearIsometryEquiv.apply_symm_apply,hy,LinearIsometryEquiv.symm_apply_apply]
  let t : State E := ⟨b.repr.symm (WithLp.toLp 2 c),T,Tt⟩
  refine ⟨t,hT,hTs,hTts,Prod.ext ?_ ?_⟩
  · funext i
    change b.repr (b.repr.symm (WithLp.toLp 2 c)) i=c i
    rw [LinearIsometryEquiv.apply_symm_apply]
  · change (Dense.frame b t).2=P
    apply quadratic_injective _ _ (frame_symmetric b t hT) hs
    intro x
    let a := b.repr.symm (WithLp.toLp 2 x)
    have ha : Dense.coordinates b a=x := by
      funext i
      change b.repr (b.repr.symm (WithLp.toLp 2 x)) i=x i
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [←ha,frame_quadratic b t hT]
    change ‖b.repr.symm (Qt (b.repr a))‖^2=_
    rw [LinearIsometryEquiv.norm_map]
    exact hq (b.repr a)

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
