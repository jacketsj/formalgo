import SdpBounds.Proofs.PolygonalInteriorCharts
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Combination

/-!
# Complex coordinates on open polygonal cells

The strict interiors of the Euclidean square and rectangle cells are
literally open subsets of the complex plane.  This file records the
homeomorphisms and open embeddings explicitly, so the later surface atlas
does not hide any coordinate convention.
-/

namespace SdpBounds
namespace PolygonalPlanarCoordinates

open PolygonalSurfaceInteriors
open PolygonalInteriorCharts

variable {G : Multigraph}

/-- The ordinary open unit square in the real coordinate plane. -/
abbrev OpenUnitSquarePlane :=
  {p : ℝ × ℝ // 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

theorem isOpen_openUnitSquarePlane :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧
      0 < p.2 ∧ p.2 < 1} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ | p.1 < (1 : ℝ)} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₄ : IsOpen {p : ℝ × ℝ | p.2 < (1 : ℝ)} :=
    isOpen_lt continuous_snd continuous_const
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter h₄))

/-- Forgetting the two nested subtypes identifies the open square cell with
the ordinary open square in `ℝ²`. -/
def openUnitSquareHomeomorph :
    OpenUnitSquareCell ≃ₜ OpenUnitSquarePlane where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p :=
    ⟨⟨p.1, ⟨p.2.1.le, p.2.2.1.le,
      p.2.2.2.1.le, p.2.2.2.2.le⟩⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Standard complex coordinate `x + iy` on an open vertex square. -/
noncomputable def openUnitSquareCoord :
    OpenUnitSquareCell → ℂ :=
  fun p => Complex.equivRealProdCLM.symm p.1.1

theorem openUnitSquareCoord_isOpenEmbedding :
    Topology.IsOpenEmbedding openUnitSquareCoord := by
  have hsub :
      Topology.IsOpenEmbedding
        (Subtype.val : OpenUnitSquarePlane → ℝ × ℝ) :=
    isOpen_openUnitSquarePlane.isOpenEmbedding_subtypeVal
  have hreal :
      Topology.IsOpenEmbedding
        (fun p : OpenUnitSquareCell => p.1.1) :=
    hsub.comp openUnitSquareHomeomorph.isOpenEmbedding
  exact
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp hreal

/-- The ordinary open normalized band rectangle. -/
abbrev OpenBandPlane (B : RibbonBlueprint G) (e : G.Edge) :=
  {p : ℝ × ℝ // 0 < p.1 ∧ p.1 < 1 ∧
    0 < p.2 ∧ p.2 < B.width e}

theorem isOpen_openBandPlane
    (B : RibbonBlueprint G) (e : G.Edge) :
    IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧
      0 < p.2 ∧ p.2 < B.width e} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ | p.1 < (1 : ℝ)} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₄ : IsOpen {p : ℝ × ℝ | p.2 < B.width e} :=
    isOpen_lt continuous_snd continuous_const
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter h₄))

/-- Forgetting subtypes identifies a strict band interior with its open
rectangle in `ℝ²`. -/
def openBandHomeomorph
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenBandRectangleCell B e ≃ₜ OpenBandPlane B e where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p :=
    ⟨⟨p.1, ⟨p.2.1.le, p.2.2.1.le,
      p.2.2.2.1.le, p.2.2.2.2.le⟩⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Standard complex coordinate on an open edge band. -/
noncomputable def openBandCoord
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenBandRectangleCell B e → ℂ :=
  fun p => Complex.equivRealProdCLM.symm p.1.1

theorem openBandCoord_isOpenEmbedding
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (openBandCoord B e) := by
  have hsub :
      Topology.IsOpenEmbedding
        (Subtype.val : OpenBandPlane B e → ℝ × ℝ) :=
    (isOpen_openBandPlane B e).isOpenEmbedding_subtypeVal
  have hreal :
      Topology.IsOpenEmbedding
        (fun p : OpenBandRectangleCell B e => p.1.1) :=
    hsub.comp (openBandHomeomorph B e).isOpenEmbedding
  exact
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp hreal

/-! ## Cap-triangle interiors -/

/-- The three weak affine inequalities cutting out one closed cap triangle
in its ambient Euclidean plane. -/
noncomputable def InClosedFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : IsoscelesCapTriangle.EuclideanPlane) : Prop :=
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  0 ≤ p 1 ∧
    0 ≤ H * (p 0 + s / 2) - (s / 2) * p 1 ∧
    0 ≤ H * (s / 2 - p 0) - (s / 2) * p 1

/-- The three strict affine inequalities cutting out the interior of one
cap triangle in its ambient Euclidean plane. -/
noncomputable def InOpenFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : IsoscelesCapTriangle.EuclideanPlane) : Prop :=
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  0 < p 1 ∧
    0 < H * (p 0 + s / 2) - (s / 2) * p 1 ∧
    0 < H * (s / 2 - p 0) - (s / 2) * p 1

/-- The ordinary open triangle in its Euclidean coordinate plane. -/
abbrev OpenFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :=
  {p : IsoscelesCapTriangle.EuclideanPlane //
    InOpenFacePlane B f d p}

theorem isOpen_openFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    IsOpen
      {p : IsoscelesCapTriangle.EuclideanPlane |
        InOpenFacePlane B f d p} := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  have h₀ : Continuous
      (fun p : IsoscelesCapTriangle.EuclideanPlane => p 1) := by
    fun_prop
  have h₁ : Continuous
      (fun p : IsoscelesCapTriangle.EuclideanPlane =>
        H * (p 0 + s / 2) - (s / 2) * p 1) := by
    fun_prop
  have h₂ : Continuous
      (fun p : IsoscelesCapTriangle.EuclideanPlane =>
        H * (s / 2 - p 0) - (s / 2) * p 1) := by
    fun_prop
  have ho₀ :
      IsOpen
        {p : IsoscelesCapTriangle.EuclideanPlane |
          (0 : ℝ) < p 1} :=
    isOpen_lt continuous_const h₀
  have ho₁ :
      IsOpen
        {p : IsoscelesCapTriangle.EuclideanPlane |
          (0 : ℝ) <
            H * (p 0 + s / 2) - (s / 2) * p 1} :=
    isOpen_lt continuous_const h₁
  have ho₂ :
      IsOpen
        {p : IsoscelesCapTriangle.EuclideanPlane |
          (0 : ℝ) <
            H * (s / 2 - p 0) - (s / 2) * p 1} :=
    isOpen_lt continuous_const h₂
  simpa only [InOpenFacePlane, s, H, Set.setOf_and] using
    ho₀.inter (ho₁.inter ho₂)

/-- The weak affine inequalities imply membership in the closed isosceles
triangle.  The proof displays all three barycentric coordinates. -/
theorem closedFacePlane_mem_triangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : IsoscelesCapTriangle.EuclideanPlane)
    (hp : InClosedFacePlane B f d p) :
    p ∈ convexHull ℝ
      (CapMetricGluing.vertexSet
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B d)) := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let R := RibbonBoundaryGeometry.capRadius B f
  let H := IsoscelesCapTriangle.height R s
  let x : ℝ := p 0
  let y : ℝ := p 1
  have hs : 0 < s :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR : 0 < R :=
    RibbonBoundaryGeometry.capRadius_pos B f
  have htri : s < 2 * R :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  have hy : 0 ≤ y := by
    simpa only [InClosedFacePlane, s, R, H, x, y] using hp.1
  have hleft :
      0 ≤ H * (x + s / 2) - (s / 2) * y := by
    simpa only [InClosedFacePlane, s, R, H, x, y] using hp.2.1
  have hright :
      0 ≤ H * (s / 2 - x) - (s / 2) * y := by
    simpa only [InClosedFacePlane, s, R, H, x, y] using hp.2.2
  let w : Fin 3 → ℝ :=
    ![
      (H * (s / 2 - x) - (s / 2) * y) / (H * s),
      (H * (x + s / 2) - (s / 2) * y) / (H * s),
      y / H]
  let z : Fin 3 → IsoscelesCapTriangle.EuclideanPlane :=
    ![
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.leftBase s),
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.rightBase s),
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.apex R s)]
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    fin_cases i
    · exact div_nonneg hright (mul_nonneg hH.le hs.le)
    · exact div_nonneg hleft (mul_nonneg hH.le hs.le)
    · exact div_nonneg hy hH.le
  · norm_num [w, Fin.sum_univ_succ]
    field_simp [ne_of_gt hH, ne_of_gt hs]
    ring
  · intro i
    change z i ∈ CapMetricGluing.vertexSet R s
    fin_cases i <;> simp [z, CapMetricGluing.vertexSet]
  · ext i
    fin_cases i <;>
      norm_num [w, z, Fin.sum_univ_succ,
        PiLp.smul_apply, IsoscelesCapTriangle.toEuclidean_apply_zero,
        IsoscelesCapTriangle.toEuclidean_apply_one,
        IsoscelesCapTriangle.leftBase,
        IsoscelesCapTriangle.rightBase,
        IsoscelesCapTriangle.apex, x, y] <;>
      field_simp [ne_of_gt hH, ne_of_gt hs] <;>
      ring

/-- The strict affine inequalities imply membership in the closed
isosceles triangle.  The proof gives the three barycentric coordinates
explicitly. -/
theorem openFacePlane_mem_triangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : IsoscelesCapTriangle.EuclideanPlane)
    (hp : InOpenFacePlane B f d p) :
    p ∈ convexHull ℝ
      (CapMetricGluing.vertexSet
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B d)) := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let R := RibbonBoundaryGeometry.capRadius B f
  let H := IsoscelesCapTriangle.height R s
  let x : ℝ := p 0
  let y : ℝ := p 1
  have hs : 0 < s :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR : 0 < R :=
    RibbonBoundaryGeometry.capRadius_pos B f
  have htri : s < 2 * R :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  have hy : 0 < y := by
    simpa only [InOpenFacePlane, s, R, H, x, y] using hp.1
  have hleft :
      0 < H * (x + s / 2) - (s / 2) * y := by
    simpa only [InOpenFacePlane, s, R, H, x, y] using hp.2.1
  have hright :
      0 < H * (s / 2 - x) - (s / 2) * y := by
    simpa only [InOpenFacePlane, s, R, H, x, y] using hp.2.2
  let w : Fin 3 → ℝ :=
    ![
      (H * (s / 2 - x) - (s / 2) * y) / (H * s),
      (H * (x + s / 2) - (s / 2) * y) / (H * s),
      y / H]
  let z : Fin 3 → IsoscelesCapTriangle.EuclideanPlane :=
    ![
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.leftBase s),
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.rightBase s),
      IsoscelesCapTriangle.toEuclidean
        (IsoscelesCapTriangle.apex R s)]
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    fin_cases i
    · exact div_nonneg hright.le (mul_nonneg hH.le hs.le)
    · exact div_nonneg hleft.le (mul_nonneg hH.le hs.le)
    · exact div_nonneg hy.le hH.le
  · norm_num [w, Fin.sum_univ_succ]
    field_simp [ne_of_gt hH, ne_of_gt hs]
    ring
  · intro i
    change z i ∈ CapMetricGluing.vertexSet R s
    fin_cases i <;> simp [z, CapMetricGluing.vertexSet]
  · ext i
    fin_cases i <;>
      norm_num [w, z, Fin.sum_univ_succ,
        PiLp.smul_apply, IsoscelesCapTriangle.toEuclidean_apply_zero,
        IsoscelesCapTriangle.toEuclidean_apply_one,
        IsoscelesCapTriangle.leftBase,
        IsoscelesCapTriangle.rightBase,
        IsoscelesCapTriangle.apex, x, y] <;>
      field_simp [ne_of_gt hH, ne_of_gt hs] <;>
      ring

/-! ### Normal coordinates along the cap base -/

/-- Euclidean normal coordinates along the full cap base.  The arclength
coordinate `u` starts at the left base vertex and `y` is inward normal
depth. -/
noncomputable def baseNormalPoint
    (B : RibbonBlueprint G)
    (d : G.Dart) (u y : ℝ) :
    IsoscelesCapTriangle.EuclideanPlane :=
  !₂[-RibbonBoundaryGeometry.faceStepLength B d / 2 + u, y]

@[simp] theorem baseNormalPoint_apply_zero
    (B : RibbonBlueprint G) (d : G.Dart) (u y : ℝ) :
    baseNormalPoint B d u y 0 =
      -RibbonBoundaryGeometry.faceStepLength B d / 2 + u := rfl

@[simp] theorem baseNormalPoint_apply_one
    (B : RibbonBlueprint G) (d : G.Dart) (u y : ℝ) :
    baseNormalPoint B d u y 1 = y := rfl

/-- Weak normal-coordinate inequalities place a point in the closed cap
triangle. -/
theorem baseNormalPoint_mem_triangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (u y : ℝ)
    (hy : 0 ≤ y)
    (hleft :
      0 ≤
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) * u -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * y)
    (hright :
      0 ≤
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (RibbonBoundaryGeometry.faceStepLength B d - u) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * y) :
    baseNormalPoint B d u y ∈ convexHull ℝ
      (CapMetricGluing.vertexSet
        (RibbonBoundaryGeometry.capRadius B f)
        (RibbonBoundaryGeometry.faceStepLength B d)) := by
  apply closedFacePlane_mem_triangle B f d
  unfold InClosedFacePlane
  simp only [baseNormalPoint_apply_zero,
    baseNormalPoint_apply_one]
  refine ⟨hy, ?_, ?_⟩
  · convert hleft using 1 <;> ring
  · convert hright using 1 <;> ring

/-- Strict normal-coordinate inequalities are exactly the three open-face
inequalities needed by the planar cap chart. -/
theorem baseNormalPoint_inOpenFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (u y : ℝ)
    (hy : 0 < y)
    (hleft :
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) * u -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * y)
    (hright :
      0 <
        IsoscelesCapTriangle.height
            (RibbonBoundaryGeometry.capRadius B f)
            (RibbonBoundaryGeometry.faceStepLength B d) *
              (RibbonBoundaryGeometry.faceStepLength B d - u) -
          (RibbonBoundaryGeometry.faceStepLength B d / 2) * y) :
    InOpenFacePlane B f d (baseNormalPoint B d u y) := by
  unfold InOpenFacePlane
  simp only [baseNormalPoint_apply_zero,
    baseNormalPoint_apply_one]
  refine ⟨hy, ?_, ?_⟩
  · convert hleft using 1 <;> ring
  · convert hright using 1 <;> ring

/-- Every point of a closed cap triangle has nonnegative inward normal
coordinate. -/
theorem faceTriangle_apply_one_nonneg
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) :
    0 ≤ p.1 1 := by
  apply
    (convexHull_min
      (𝕜 := ℝ)
      (t := {q : IsoscelesCapTriangle.EuclideanPlane |
        0 ≤ q 1}) ?_ ?_)
      p.2
  · intro q hq
    simp only [CapMetricGluing.vertexSet,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with hq | hq | hq
    · rw [hq]
      simp [IsoscelesCapTriangle.toEuclidean,
        IsoscelesCapTriangle.leftBase]
    · rw [hq]
      simp [IsoscelesCapTriangle.toEuclidean,
        IsoscelesCapTriangle.rightBase]
    · rw [hq]
      exact
        (IsoscelesCapTriangle.height_pos
          (RibbonBoundaryGeometry.capRadius_pos B f)
          (RibbonBoundaryGeometry.faceStepLength_pos B d).le
          (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius
            B f d)).le
  · exact convex_halfSpace_ge
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap.isLinear) 0

/-- Membership in the convex-hull definition of a closed cap triangle
implies all three displayed weak affine inequalities.  Together with
`closedFacePlane_mem_triangle`, this identifies the literal convex hull
with the elementary half-space description used by the charts. -/
theorem faceTriangle_inClosedFacePlane
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) :
    InClosedFacePlane B f d p.1 := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let R := RibbonBoundaryGeometry.capRadius B f
  let H := IsoscelesCapTriangle.height R s
  have hs : 0 < s :=
    RibbonBoundaryGeometry.faceStepLength_pos B d
  have hR : 0 < R :=
    RibbonBoundaryGeometry.capRadius_pos B f
  have htri : s < 2 * R :=
    RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
  have hH : 0 < H :=
    IsoscelesCapTriangle.height_pos hR hs.le htri
  refine ⟨faceTriangle_apply_one_nonneg B f d p, ?_, ?_⟩
  · let L : IsoscelesCapTriangle.EuclideanPlane →ₗ[ℝ] ℝ :=
      H • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap -
        (s / 2) • (PiLp.proj 2
          (fun _ : Fin 2 => ℝ) 1).toLinearMap
    have hpL : -H * (s / 2) ≤ L p.1 := by
      apply
        (convexHull_min
          (𝕜 := ℝ)
          (t := {q : IsoscelesCapTriangle.EuclideanPlane |
            -H * (s / 2) ≤ L q}) ?_
          (convex_halfSpace_ge L.isLinear (-H * (s / 2))))
        p.2
      intro q hq
      simp only [CapMetricGluing.vertexSet,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq
      all_goals
        subst q
        simp [L, IsoscelesCapTriangle.leftBase,
          IsoscelesCapTriangle.rightBase,
          IsoscelesCapTriangle.apex,
          IsoscelesCapTriangle.toEuclidean]
      all_goals nlinarith
    change 0 ≤ H * (p.1 0 + s / 2) - (s / 2) * p.1 1
    change -H * (s / 2) ≤ L p.1 at hpL
    simp [L] at hpL
    nlinarith
  · let L : IsoscelesCapTriangle.EuclideanPlane →ₗ[ℝ] ℝ :=
      (-H) • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap -
        (s / 2) • (PiLp.proj 2
          (fun _ : Fin 2 => ℝ) 1).toLinearMap
    have hpL : -H * (s / 2) ≤ L p.1 := by
      apply
        (convexHull_min
          (𝕜 := ℝ)
          (t := {q : IsoscelesCapTriangle.EuclideanPlane |
            -H * (s / 2) ≤ L q}) ?_
          (convex_halfSpace_ge L.isLinear (-H * (s / 2))))
        p.2
      intro q hq
      simp only [CapMetricGluing.vertexSet,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with hq | hq | hq
      all_goals
        subst q
        simp [L, IsoscelesCapTriangle.leftBase,
          IsoscelesCapTriangle.rightBase,
          IsoscelesCapTriangle.apex,
          IsoscelesCapTriangle.toEuclidean]
      all_goals nlinarith
    change 0 ≤ H * (s / 2 - p.1 0) - (s / 2) * p.1 1
    change -H * (s / 2) ≤ L p.1 at hpL
    simp [L] at hpL
    nlinarith

/-- Forgetting nested subtypes identifies the strict cap-triangle interior
with the corresponding ordinary open triangle in the Euclidean plane. -/
noncomputable def openFaceHomeomorph
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenFaceTriangle B f d ≃ₜ OpenFacePlane B f d where
  toFun p := ⟨p.1.1, by
    simpa only [InOpenFacePlane, InOpenFaceTriangle] using p.2⟩
  invFun p :=
    ⟨⟨p.1, openFacePlane_mem_triangle B f d p.1 p.2⟩, by
      simpa only [InOpenFacePlane, InOpenFaceTriangle] using p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Standard complex coordinate on a strict cap-triangle interior. -/
noncomputable def openFaceCoord
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenFaceTriangle B f d → ℂ :=
  fun p => Complex.orthonormalBasisOneI.repr.symm p.1.1

theorem openFaceCoord_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (openFaceCoord B f d) := by
  have hsub :
      Topology.IsOpenEmbedding
        (Subtype.val : OpenFacePlane B f d →
          IsoscelesCapTriangle.EuclideanPlane) :=
    (isOpen_openFacePlane B f d).isOpenEmbedding_subtypeVal
  have hreal :
      Topology.IsOpenEmbedding
        (fun p : OpenFaceTriangle B f d => p.1.1) :=
    hsub.comp (openFaceHomeomorph B f d).isOpenEmbedding
  exact
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
      |>.toHomeomorph.isOpenEmbedding.comp hreal

end PolygonalPlanarCoordinates
end SdpBounds
