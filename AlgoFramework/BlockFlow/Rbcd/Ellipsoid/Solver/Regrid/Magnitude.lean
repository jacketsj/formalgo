import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.State
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Projection

/-! # Magnitude of the stored dyadic ellipsoid

The retained ball bounds the displacement of the center from its
witness, and the directional factor bound controls every shape
entry. This yields a linear bit bound for both signed grid arrays. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine Engine.FixedGrid
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : Nat}

-- Sketch: use the pullback of the image point itself to estimate
-- its norm, via the transpose's operator bound.
theorem factor_norm {s : State E} {W : ℝ} (hW : 0≤W)
    (ht : Transpose s.factor s.transpose) (hs : TransposeBound s W) (x : E) :
    ‖s.factor x‖≤W*‖x‖ := by
  by_cases he : s.factor x=0
  · rw [he,norm_zero]; positivity
  have hp : 0<‖s.factor x‖ := norm_pos_iff.mpr he
  have h : ‖s.factor x‖^2≤‖x‖*(W*‖s.factor x‖) := by
    rw [←real_inner_self_eq_norm_sq,ht]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _))
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [h]


-- Sketch: the retained center has a preimage in the unit ball.
theorem center_norm {s : State E} {u : E} {r W : ℝ} (hr : 0≤r) (hW : 0≤W)
    (hs : s.Valid u r) (hb : TransposeBound s W) :
    ‖s.center‖≤‖u‖+W := by
  have hu : u∈Metric.closedBall u r := by simpa using hr
  obtain ⟨x,hx,he⟩ := hs.2 hu
  have hc : s.center=u-s.factor x := by rw [he]; abel
  rw [hc]
  exact (norm_sub_le _ _).trans (add_le_add_right
    ((factor_norm hW hs.1 hb x).trans (by simpa using mul_le_mul_of_nonneg_left hx hW)) _)

-- Sketch: apply Cauchy-Schwarz for the center coordinates and the
-- inner product of two transpose images for shape coordinates.
theorem frame_magnitude (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u : E} {r W : ℝ} (hr : 0≤r) (hW : 0≤W)
    (hs : s.Valid u r) (hb : TransposeBound s W) :
    (∀ i,|(Dense.frame b s).1 i|≤‖u‖+W) ∧
      ∀ i j,|(Dense.frame b s).2 i j|≤W^2 := by
  have hbi (i : Fin n) : ‖b i‖=1 := b.orthonormal.norm_eq_one i
  constructor
  · intro i
    change |Dense.coordinates b s.center i|≤_
    rw [Dense.coordinate_inner]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [hbi,one_mul]; exact center_norm hr hW hs hb)
  · intro i j
    change |Dense.coordinates b (shape s.factor s.transpose (b j)) i|≤_
    rw [Dense.coordinate_inner,real_inner_comm]
    change |⟪s.factor (s.transpose (b j)),b i⟫|≤_
    rw [hs.1]
    have hh (k : Fin n) : ‖s.transpose (b k)‖≤W := by simpa [hbi] using hb (b k)
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [pow_two]
      exact mul_le_mul (hh j) (hh i) (norm_nonneg _) hW)

-- Sketch: canonical signed parts have magnitude equal to the
-- absolute value of their signed difference.
theorem magnitude_of_value {S M : Nat} (hS : 0<S) (p : Parts)
    (hc : canonical p) (h : |value S p|≤M) : magnitude p≤S*M := by
  have hS' : (0:ℝ)<S := by exact_mod_cast hS
  rw [value,abs_div,abs_of_pos hS',←magnitude_eq_abs p hc,
    div_le_iff₀ hS'] at h
  exact_mod_cast (by simpa [mul_comm] using h : (magnitude p:ℝ)≤(S:ℝ)*M)

-- Sketch: the public directional bound for a reached regrid
-- controls all of the actual stored numerators, independently
-- of the size of any transient rational representation.
theorem wordFrame_magnitude (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u : E} {r : ℝ} {S U W : Nat}
    (hr : 0≤r) (hS : 0<S) (hu : ‖u‖≤U) (hs : s.Valid u r)
    (hb : TransposeBound s W) (w : WordFrame n)
    (hc : (∀ i,canonical (w.1 i)) ∧ ∀ i j,canonical (w.2 i j))
    (hf : Dense.frame b s=decode S w) :
    (∀ i,magnitude (w.1 i)≤S*(U+W)) ∧
      ∀ i j,magnitude (w.2 i j)≤S*W^2 := by
  obtain ⟨h1,h2⟩ := frame_magnitude b hr (Nat.cast_nonneg W) hs hb
  rw [hf] at h1 h2
  constructor
  · intro i
    apply magnitude_of_value hS _ (hc.1 i)
    push_cast
    exact (h1 i).trans (add_le_add_left hu _)
  · intro i j
    apply magnitude_of_value hS _ (hc.2 i j)
    push_cast
    exact h2 i j

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
