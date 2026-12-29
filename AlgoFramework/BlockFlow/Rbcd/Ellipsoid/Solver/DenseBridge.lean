import BlockFlow.Rbcd.Ellipsoid.Solver.DenseExact
import BlockFlow.Rbcd.Ellipsoid.Solver.State
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Coordinates of the exact central-cut update

The dense implementation stores the center and shape operator in a
fixed orthonormal basis. The reference state may use any factor
and transpose. The actual opaque matrix update agrees with the
shape of the reference next ellipsoid, so that future cuts need
not materialize or update a square-root factor. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec
open scoped BigOperators RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat}

noncomputable def coordinates (b : OrthonormalBasis (Fin n) ℝ E) (x : E) : Vec ℝ n :=
  fun i=>b.repr x i

noncomputable def frame (b : OrthonormalBasis (Fin n) ℝ E) (s : State E) : Frame ℝ n :=
  (coordinates b s.center,fun i j=>coordinates b (shape s.factor s.transpose (b j)) i)

theorem coordinate_inner (b : OrthonormalBasis (Fin n) ℝ E) (x : E) (i : Fin n) :
    coordinates b x i=⟪b i,x⟫ := b.repr_apply_apply x i

-- Sketch: Orthogonal coordinates preserve the inner product.
theorem dot_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (x y : E) :
    (∑ i,coordinates b x i*coordinates b y i)=⟪x,y⟫ := by
  simp only [coordinate_inner]
  rw [← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (b i)]

-- Sketch: Expand the input in the fixed basis, distribute the
-- shape operator, and observe each coordinate by its inner product.
theorem matVec_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (s : State E) (a : E) :
    matVec (frame b s).2 (coordinates b a)=coordinates b (shape s.factor s.transpose a) := by
  funext i
  symm
  calc
    _ = coordinates b (shape s.factor s.transpose (∑ j,coordinates b a j • b j)) i := by
      rw [show (∑ j,coordinates b a j • b j)=a from b.sum_repr a]
    _ = _ := by
      simp only [map_sum,map_smul,coordinate_inner,inner_sum,real_inner_smul_right]
      unfold matVec frame
      simp only [coordinate_inner]
      apply Finset.sum_congr rfl
      intro j _
      ring

-- Sketch: The coordinate dot product with the matrix-vector
-- result is exactly the old cut mass aᵀPa.
theorem mass_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (s : State E) (a : E) :
    (∑ i,coordinates b a i*matVec (frame b s).2 (coordinates b a) i)=
      cutMass s.factor s.transpose a := by
  rw [matVec_coordinates,dot_coordinates]
  rfl

-- Sketch: In the center formula, coordinate evaluation extracts
-- the appropriate component of Pa. In the shape formula, applying
-- the rank-one operator to a basis vector extracts the second
-- coordinate of Pa as well. Both calculations are exactly the
-- explicit dense cut arithmetic.
theorem cut_coordinates (b : OrthonormalBasis (Fin n) ℝ E) (s : State E) (a : E)
    (ht : Transpose s.factor s.transpose) (ha : s.transpose a≠0) (hd : 2≤n) :
    cut (frame b s) (coordinates b a)=frame b (advance s a) := by
  have hn : Module.finrank ℝ E=n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : (2:ℝ)≤n := by exact_mod_cast hd
  have hc : (advance s a).center=s.center-
      (1/(((n:ℝ)+1)*Real.sqrt (cutMass s.factor s.transpose a))) • shape s.factor s.transpose a := by
    unfold advance
    dsimp only
    rw [hn]
    exact center_formula hd' s.center a ht ha
  have hp (x : E) :
      shape (advance s a).factor (advance s a).transpose x=
        ((n:ℝ)^2/((n:ℝ)^2-1)) • (shape s.factor s.transpose x-
          (2*⟪shape s.factor s.transpose a,x⟫/(((n:ℝ)+1)*cutMass s.factor s.transpose a)) • shape s.factor s.transpose a) := by
    unfold advance
    dsimp only
    rw [hn]
    exact shape_formula hd' a x ht ha
  unfold cut
  dsimp only
  rw [mass_coordinates,matVec_coordinates]
  apply Prod.ext
  · funext i
    change coordinates b s.center i-coordinates b (shape s.factor s.transpose a) i /
      (((n:ℝ)+1)*Real.sqrt (cutMass s.factor s.transpose a))=coordinates b (advance s a).center i
    rw [hc]
    simp only [coordinate_inner,inner_sub_right,real_inner_smul_right]
    ring
  · funext i j
    change ((n:ℝ)^2/((n:ℝ)^2-1))*(coordinates b (shape s.factor s.transpose (b j)) i-
      (2/(((n:ℝ)+1)*cutMass s.factor s.transpose a))*
        (coordinates b (shape s.factor s.transpose a) i*coordinates b (shape s.factor s.transpose a) j))=
      coordinates b (shape (advance s a).factor (advance s a).transpose (b j)) i
    rw [hp (b j)]
    simp only [coordinate_inner,inner_sub_right,real_inner_smul_right,real_inner_comm (b j) (shape s.factor s.transpose a)]
    ring

-- Sketch: Compose the exact scalar evaluation with the factor
-- update characterization at a represented state. This theorem
-- leaves only the separately identified root call to implement.
theorem cutM_rep (root : ℝ → Method (OpRet ℝ) ℝ) (b : OrthonormalBasis (Fin n) ℝ E)
    (s : State E) (a : E) (ht : Transpose s.factor s.transpose) (ha : s.transpose a≠0)
    (hd : 2≤n) (hr : ∀ x,evalExact (root x)=Real.sqrt x) :
    evalExact (cutM root (frame b s) (coordinates b a))=frame b (advance s a) := by
  rw [cutM_eval _ _ _ hr,cut_coordinates b s a ht ha hd]

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
