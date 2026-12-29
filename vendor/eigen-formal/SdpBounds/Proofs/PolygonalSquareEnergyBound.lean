import SdpBounds.Proofs.PolygonalSquarePullbacks

/-!
# Exact energy of the literal vertex-square pullbacks

This file identifies the ordinary real-coordinate Dirichlet energy used by
the square estimate with the `ENNReal` chart energy charged by the
meromorphic degree--area theorem.  Boundary derivatives are zero and the
four boundary edges are null, so the identity is exact.
-/

open scoped ENNReal Manifold ContDiff Topology unitInterval
  RealInnerProductSpace BigOperators

namespace SdpBounds
namespace PolygonalSquareEnergyBound

open Jacobians Jacobians.Dolbeault MeasureTheory Set
open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- On one component square, the `ENNReal` coercion of the two ordinary
coordinate energies is exactly its centered chart-energy lintegral. -/
theorem ofReal_globalSquareEnergy_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (T : ComponentVertex B c → ℂ → ℂ)
    (hT :
      ∀ v, DifferentiableOn ℂ (T v)
        (PolygonalDegreeEnergy.squareDomain B c v))
    (hEq :
      ∀ v, Set.EqOn
        (PolygonalSquarePullbacks.ambientMap B c q a v)
        (PlanarCenteredEnergy.centeredAffineMap a (T v))
        (PolygonalDegreeEnergy.squareDomain B c v))
    (hfinite :
      ∀ v,
        (∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
          PlanarPullbackEnergy.chartEnergy a (T v) z) <
            (∞ : ℝ≥0∞))
    (v : ComponentVertex B c) :
    ENNReal.ofReal
        ((∫ p : unitInterval × unitInterval,
            normSq
              (PolygonalSquarePullbacks.globalDx
                B c q a v.1 (p.1, p.2))
              ∂SquareEstimate.squareMeasure) +
          ∫ p : unitInterval × unitInterval,
            normSq
              (PolygonalSquarePullbacks.globalDy
                B c q a v.1 (p.1, p.2))
              ∂SquareEstimate.squareMeasure) =
      ∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
        PlanarPullbackEnergy.chartEnergy a (T v) z := by
  have hDxOpen :
      IntegrableOn
        (fun z => normSq
          (PlanarPullbackEnergy.Dx
            (PolygonalSquarePullbacks.ambientMap B c q a v) z))
        PlanarCellMeasure.openUnitSquare := by
    rw [← PolygonalSquarePullbacks.squareDomain_eq_openUnitSquare B c v]
    exact
      PlanarPullbackEnergy.integrableOn_normSq_Dx
        (PolygonalDegreeEnergy.isOpen_squareDomain B c v)
        (hT v) ha (hEq v) (hfinite v)
  have hDyOpen :
      IntegrableOn
        (fun z => normSq
          (PlanarPullbackEnergy.Dy
            (PolygonalSquarePullbacks.ambientMap B c q a v) z))
        PlanarCellMeasure.openUnitSquare := by
    rw [← PolygonalSquarePullbacks.squareDomain_eq_openUnitSquare B c v]
    exact
      PlanarPullbackEnergy.integrableOn_normSq_Dy
        (PolygonalDegreeEnergy.isOpen_squareDomain B c v)
        (hT v) ha (hEq v) (hfinite v)
  have hDx :
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq
            (PolygonalSquarePullbacks.globalDx
              B c q a v.1 (p.1, p.2)))
        SquareEstimate.squareMeasure := by
    rw [PolygonalSquarePullbacks.normSq_globalDx_restrict_eq
      B c q a v.1 v.2]
    exact PlanarCellMeasure.integrable_interiorRestriction _ hDxOpen
  have hDy :
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq
            (PolygonalSquarePullbacks.globalDy
              B c q a v.1 (p.1, p.2)))
        SquareEstimate.squareMeasure := by
    rw [PolygonalSquarePullbacks.normSq_globalDy_restrict_eq
      B c q a v.1 v.2]
    exact PlanarCellMeasure.integrable_interiorRestriction _ hDyOpen
  rw [ENNReal.ofReal_add
    (p := ∫ p : unitInterval × unitInterval,
      normSq
        (PolygonalSquarePullbacks.globalDx
          B c q a v.1 (p.1, p.2))
        ∂SquareEstimate.squareMeasure)
    (q := ∫ p : unitInterval × unitInterval,
      normSq
        (PolygonalSquarePullbacks.globalDy
          B c q a v.1 (p.1, p.2))
        ∂SquareEstimate.squareMeasure)
    (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)]
  rw [ofReal_integral_eq_lintegral_ofReal hDx
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  rw [ofReal_integral_eq_lintegral_ofReal hDy
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hDxENN :
      (fun p : unitInterval × unitInterval =>
        ENNReal.ofReal
          (normSq (PolygonalSquarePullbacks.globalDx
            B c q a v.1 (p.1, p.2)))) =
        PlanarCellMeasure.interiorRestriction
          (fun z => ENNReal.ofReal
            (normSq (PlanarPullbackEnergy.Dx
              (PolygonalSquarePullbacks.ambientMap B c q a v) z))) := by
    calc
      _ = fun p => ENNReal.ofReal
          ((PlanarCellMeasure.interiorRestriction
            (fun z => normSq (PlanarPullbackEnergy.Dx
              (PolygonalSquarePullbacks.ambientMap B c q a v) z))) p) :=
        congrArg (fun f => fun p => ENNReal.ofReal (f p))
          (PolygonalSquarePullbacks.normSq_globalDx_restrict_eq
            B c q a v.1 v.2)
      _ = _ := funext
        (PlanarCellMeasure.ofReal_interiorRestriction _)
  have hDyENN :
      (fun p : unitInterval × unitInterval =>
        ENNReal.ofReal
          (normSq (PolygonalSquarePullbacks.globalDy
            B c q a v.1 (p.1, p.2)))) =
        PlanarCellMeasure.interiorRestriction
          (fun z => ENNReal.ofReal
            (normSq (PlanarPullbackEnergy.Dy
              (PolygonalSquarePullbacks.ambientMap B c q a v) z))) := by
    calc
      _ = fun p => ENNReal.ofReal
          ((PlanarCellMeasure.interiorRestriction
            (fun z => normSq (PlanarPullbackEnergy.Dy
              (PolygonalSquarePullbacks.ambientMap B c q a v) z))) p) :=
        congrArg (fun f => fun p => ENNReal.ofReal (f p))
          (PolygonalSquarePullbacks.normSq_globalDy_restrict_eq
            B c q a v.1 v.2)
      _ = _ := funext
        (PlanarCellMeasure.ofReal_interiorRestriction _)
  rw [hDxENN, hDyENN]
  rw [PlanarCellMeasure.lintegral_interiorRestriction,
    PlanarCellMeasure.lintegral_interiorRestriction]
  rw [← PolygonalSquarePullbacks.squareDomain_eq_openUnitSquare B c v]
  rw [← lintegral_add_left
    (PlanarPullbackEnergy.measurable_normSq_Dx
      (PolygonalSquarePullbacks.ambientMap B c q a v)
      |>.ennreal_ofReal)
    (fun z => ENNReal.ofReal
      (normSq
        (PlanarPullbackEnergy.Dy
          (PolygonalSquarePullbacks.ambientMap B c q a v) z)))]
  apply setLIntegral_congr_fun
    (PolygonalDegreeEnergy.isOpen_squareDomain B c v).measurableSet
  intro z hz
  change
    ENNReal.ofReal
        (normSq (PlanarPullbackEnergy.Dx
          (PolygonalSquarePullbacks.ambientMap B c q a v) z)) +
      ENNReal.ofReal
        (normSq (PlanarPullbackEnergy.Dy
          (PolygonalSquarePullbacks.ambientMap B c q a v) z)) =
      PlanarPullbackEnergy.chartEnergy a (T v) z
  rw [← ENNReal.ofReal_add
    (p := normSq (PlanarPullbackEnergy.Dx
      (PolygonalSquarePullbacks.ambientMap B c q a v) z))
    (q := normSq (PlanarPullbackEnergy.Dy
      (PolygonalSquarePullbacks.ambientMap B c q a v) z))
    (sq_nonneg ‖PlanarPullbackEnergy.Dx
      (PolygonalSquarePullbacks.ambientMap B c q a v) z‖)
    (sq_nonneg ‖PlanarPullbackEnergy.Dy
      (PolygonalSquarePullbacks.ambientMap B c q a v) z‖)]
  rw [PlanarPullbackEnergy.coordinateEnergy_eq
    (PolygonalDegreeEnergy.isOpen_squareDomain B c v)
    (hT v) ha (hEq v) hz]
  exact ENNReal.ofReal_mul
    (Complex.normSq_nonneg (deriv (T v) z))

/-- Ordinary coordinate energy of one global vertex square. -/
noncomputable def globalSquareEnergy
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) : ℝ :=
  (∫ p : unitInterval × unitInterval,
      normSq
        (PolygonalSquarePullbacks.globalDx
          B c q a v (p.1, p.2))
        ∂SquareEstimate.squareMeasure) +
    ∫ p : unitInterval × unitInterval,
      normSq
        (PolygonalSquarePullbacks.globalDy
          B c q a v (p.1, p.2))
        ∂SquareEstimate.squareMeasure

theorem globalSquareEnergy_nonneg
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) :
    0 ≤ globalSquareEnergy B c q a v := by
  unfold globalSquareEnergy
  exact add_nonneg
    (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)

theorem globalSquareEnergy_eq_zero
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v ≠ c) :
    globalSquareEnergy B c q a v = 0 := by
  unfold globalSquareEnergy
  simp only [PolygonalSquarePullbacks.globalDx,
    PolygonalSquarePullbacks.globalDy, dif_neg hv, normSq]
  simp

/-- Summing the literal square energies over all graph vertices consumes
at most the single component degree budget. -/
theorem sum_globalSquareEnergy_le_degree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1) :
    (∑ v : G.Vertex, globalSquareEnergy B c q a v) ≤
      8 * Real.pi * d := by
  let T : ComponentVertex B c → ℂ → ℂ :=
    PolygonalFiniteRepresentations.squareRepresentation B c q
  have hT :
      ∀ v, DifferentiableOn ℂ (T v)
        (PolygonalDegreeEnergy.squareDomain B c v) :=
    PolygonalFiniteRepresentations.squareRepresentation_differentiableOn
      B c hchart P hP q hq
  have hEq :
      ∀ v, Set.EqOn
        (PolygonalSquarePullbacks.ambientMap B c q a v)
        (PlanarCenteredEnergy.centeredAffineMap a (T v))
        (PolygonalDegreeEnergy.squareDomain B c v) :=
    fun v =>
      PolygonalSquarePullbacks.ambientMap_eq_centeredAffineMap
        B c P hP q hq a v
  have hfinite :
      ∀ v,
        (∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
          PlanarPullbackEnergy.chartEnergy a (T v) z) <
            (∞ : ℝ≥0∞) :=
    fun v =>
      PolygonalSquarePullbacks.squareEnergy_lintegral_finite
        B c hchart P hP q hq hnc d hpoles a ha v
  let L : ComponentVertex B c → ℝ≥0∞ :=
    fun v =>
      ∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
        PlanarPullbackEnergy.chartEnergy a (T v) z
  have hpoint (v : G.Vertex) :
      ENNReal.ofReal (globalSquareEnergy B c q a v) =
        if hv : B.rotationSystem.componentOf v = c then
          L ⟨v, hv⟩
        else 0 := by
    classical
    split
    next hv =>
      exact ofReal_globalSquareEnergy_eq
        B c q a ha T hT hEq hfinite ⟨v, hv⟩
    next hv =>
      rw [globalSquareEnergy_eq_zero B c q a v hv]
      simp
  have hsum :
      (∑ v : G.Vertex,
        ENNReal.ofReal (globalSquareEnergy B c q a v)) =
        ∑ v : ComponentVertex B c, L v := by
    classical
    calc
      _ = ∑ v : G.Vertex,
          if hv : B.rotationSystem.componentOf v = c then
            L ⟨v, hv⟩
          else 0 :=
        Fintype.sum_congr _ _ hpoint
      _ = ∑ v : ComponentVertex B c, L v := by
        let f : G.Vertex → ℝ≥0∞ :=
          fun v =>
            if hv : B.rotationSystem.componentOf v = c then
              L ⟨v, hv⟩
            else 0
        calc
          (∑ v : G.Vertex, f v) =
              ∑ v ∈ (Finset.univ.filter
                (fun v : G.Vertex =>
                  B.rotationSystem.componentOf v = c)), f v := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro v _
            simp only [f]
            split <;> simp_all
          _ = ∑ v : ComponentVertex B c, f v.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter
                (fun v : G.Vertex =>
                  B.rotationSystem.componentOf v = c))
              (fun v => by simp) f
          _ = ∑ v : ComponentVertex B c, L v := by
            apply Fintype.sum_congr
            intro v
            simp only [f, dif_pos v.2]
  have hdegree :
      (∑ v : ComponentVertex B c, L v) ≤
        d * ENNReal.ofReal (8 * Real.pi) := by
    have h :=
      PolygonalFiniteRepresentations.square_lintegral_le_degree
        B c hchart P hP q hq hnc d hpoles a ha
    simpa only [T, L, PlanarPullbackEnergy.chartEnergy,
      tsum_fintype] using h
  have hENN :
      ENNReal.ofReal
          (∑ v : G.Vertex, globalSquareEnergy B c q a v) ≤
        ENNReal.ofReal (8 * Real.pi * d) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun v _ => globalSquareEnergy_nonneg B c q a v)]
    rw [hsum]
    calc
      _ ≤ d * ENNReal.ofReal (8 * Real.pi) := hdegree
      _ = ENNReal.ofReal (8 * Real.pi * d) := by
        rw [mul_comm (d : ℝ≥0∞)]
        rw [← ENNReal.ofReal_natCast d]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * Real.pi)]
  exact
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg)
        (Nat.cast_nonneg d))).mp hENN

/-- Fully constructed interior-Sobolev square data, with finiteness
discharged by the degree theorem. -/
noncomputable def squareDataOfDegree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1) :
    InteriorCellAssembly.SquareData
      G StandardSphere.Sphere3 :=
  PolygonalSquarePullbacks.squareData
    B c hchart P hP q hq a ha
      (fun v =>
        PolygonalSquarePullbacks.squareEnergy_lintegral_finite
          B c hchart P hP q hq hnc d hpoles a ha v)

/-- The actual vertex-square package consumed by the Poincaré and collar
estimates. -/
noncomputable def vertexSquareDataOfDegree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1) :
    VertexSquareAssembly.Data G StandardSphere.Sphere3 :=
  (squareDataOfDegree B c hchart P hP q hq
    hnc d hpoles a ha).toVertexSquareData

theorem vertexSquareData_squareEnergy_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (v : G.Vertex) :
    VertexSquareAssembly.Data.squareEnergy
        (vertexSquareDataOfDegree B c hchart P hP q hq
          hnc d hpoles a ha) v =
      globalSquareEnergy B c q a v := by
  rfl

theorem vertexSquareData_sum_energy_le_degree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1) :
    (∑ v : G.Vertex,
      VertexSquareAssembly.Data.squareEnergy
        (vertexSquareDataOfDegree B c hchart P hP q hq
          hnc d hpoles a ha) v) ≤
      8 * Real.pi * d := by
  simpa only [vertexSquareData_squareEnergy_eq] using
    sum_globalSquareEnergy_le_degree
      B c hchart P hP q hq hnc d hpoles a ha

end PolygonalSquareEnergyBound
end SdpBounds
