import SdpBounds.Proofs.PolygonalCellularPrimitivePotential
import SdpBounds.Proofs.PolygonalGlueClosed
import SdpBounds.Proofs.PathPrimitiveLinearity

/-!
# The descended cellular potential is a global holomorphic primitive

The potential constructed on the raw polygonal cells descends through the
closed gluing relation.  Around any point, closedness of that relation lets
us shrink the quotient neighborhood so that every raw representative lies
in a small ball in one raw cell around a representative of the centre.
Affine segments in those balls stay inside a chart-local primitive
neighborhood.  The endpoint formula for the cell potential then shows that
the descended function differs locally from the ordinary holomorphic
primitive by one constant.
-/

noncomputable section

open scoped Manifold ContDiff Topology unitInterval

namespace SdpBounds
namespace PolygonalCellularPrimitiveLocal

open Jacobians
open CellIntegralAlgebra
open ClosedRelationQuotient
open Multigraph
open PathPrimitiveAlgebra
open PolygonalCapBoundaryPeriod
open PolygonalCellPaths
open PolygonalCellularEdgePaths
open PolygonalCellularFacePeriod
open PolygonalCellularPrimitivePotential
open PolygonalGlueClosed
open PolygonalSurfaceComponents
open PolygonalSurfaceQuotient
open RibbonCellComplex

variable {G : Multigraph}
variable
    {B : RibbonBlueprint G}
    {c : B.rotationSystem.Component}
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]

/-! ## Open balls in one labelled raw cell -/

/-- An open ball around a raw point, restricted to its one labelled raw
cell and then included in the finite coproduct. -/
noncomputable def rawBall
    (B : RibbonBlueprint G) :
    RawCell B → ℝ → Set (RawCell B)
  | Sum.inl ⟨v, p⟩, r =>
      rawSquare B v '' Metric.ball p r
  | Sum.inr (Sum.inl ⟨e, p⟩), r =>
      rawBand B e '' Metric.ball p r
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, p⟩)), r =>
      rawCapTriangle B f d '' Metric.ball p r
  | Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), r =>
      rawIsolatedCap B v '' Metric.ball p r

private theorem isOpenEmbedding_rawSquare
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Topology.IsOpenEmbedding (rawSquare B v) :=
  Topology.IsOpenEmbedding.inl.comp
    Topology.IsOpenEmbedding.sigmaMk

private theorem isOpenEmbedding_rawBand
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (rawBand B e) :=
  Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inl.comp
      Topology.IsOpenEmbedding.sigmaMk)

private theorem isOpenEmbedding_rawCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (rawCapTriangle B f d) :=
  Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inl.comp
        (Topology.IsOpenEmbedding.sigmaMk.comp
          Topology.IsOpenEmbedding.sigmaMk)))

private theorem isOpenEmbedding_rawIsolatedCap
    (B : RibbonBlueprint G) (v : IsolatedVertex G) :
    Topology.IsOpenEmbedding (rawIsolatedCap B v) :=
  Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inr.comp
        Topology.IsOpenEmbedding.sigmaMk))

theorem isOpen_rawBall
    (B : RibbonBlueprint G) (x : RawCell B) (r : ℝ) :
    IsOpen (rawBall B x r) := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩
  · exact (isOpenEmbedding_rawSquare B v).isOpenMap
      (Metric.ball p r) Metric.isOpen_ball
  · exact (isOpenEmbedding_rawBand B e).isOpenMap
      (Metric.ball p r) Metric.isOpen_ball
  · exact (isOpenEmbedding_rawCapTriangle B f d).isOpenMap
      (Metric.ball p r) Metric.isOpen_ball
  · exact (isOpenEmbedding_rawIsolatedCap B v).isOpenMap
      (Metric.ball p r) Metric.isOpen_ball

theorem mem_rawBall_self
    (B : RibbonBlueprint G) (x : RawCell B)
    {r : ℝ} (hr : 0 < r) :
    x ∈ rawBall B x r := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩
  all_goals
    exact ⟨p, Metric.mem_ball_self hr, rfl⟩

/-- Radii whose whole raw-cell ball maps into a prescribed open set of the
quotient. -/
abbrev AdmissibleRadius
    (B : RibbonBlueprint G)
    (U : Set (PolygonalSurface B))
    (x : RawCell B) :=
  {r : ℝ // 0 < r ∧ rawBall B x r ⊆ quotientMap B ⁻¹' U}

/-- Union of every admissible raw-cell ball around every representative of
one quotient point. -/
noncomputable def rawLocalStar
    (B : RibbonBlueprint G)
    (z : PolygonalSurface B)
    (U : Set (PolygonalSurface B)) :
    Set (RawCell B) :=
  ⋃ x : {x : RawCell B // quotientMap B x = z},
    ⋃ r : AdmissibleRadius B U x.1,
      rawBall B x.1 r.1

theorem isOpen_rawLocalStar
    (B : RibbonBlueprint G)
    (z : PolygonalSurface B)
    (U : Set (PolygonalSurface B)) :
    IsOpen (rawLocalStar B z U) := by
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro r
  exact isOpen_rawBall B x.1 r.1

/-- Every representative of `z` has an admissible cell ball whenever `U`
is an open neighborhood of `z`. -/
theorem fiber_subset_rawLocalStar
    (B : RibbonBlueprint G)
    (z : PolygonalSurface B)
    (U : Set (PolygonalSurface B))
    (hU : IsOpen U) (hzU : z ∈ U)
    (x : RawCell B) (hx : quotientMap B x = z) :
    x ∈ rawLocalStar B z U := by
  have hxU : quotientMap B x ∈ U := by simpa [hx] using hzU
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩
  · have hopen :
        IsOpen ((squareMap B v) ⁻¹' U) :=
      hU.preimage (continuous_squareMap B v)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hopen p hxU
    let ar : AdmissibleRadius B U (rawSquare B v p) :=
      ⟨r, hr, by
        rintro y ⟨q, hq, rfl⟩
        exact hball hq⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨rawSquare B v p, hx⟩,
        Set.mem_iUnion.mpr
          ⟨ar, mem_rawBall_self B _ hr⟩⟩
  · have hopen :
        IsOpen ((bandMap B e) ⁻¹' U) :=
      hU.preimage (continuous_bandMap B e)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hopen p hxU
    let ar : AdmissibleRadius B U (rawBand B e p) :=
      ⟨r, hr, by
        rintro y ⟨q, hq, rfl⟩
        exact hball hq⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨rawBand B e p, hx⟩,
        Set.mem_iUnion.mpr
          ⟨ar, mem_rawBall_self B _ hr⟩⟩
  · have hopen :
        IsOpen ((capTriangleMap B f d) ⁻¹' U) :=
      hU.preimage (continuous_capTriangleMap B f d)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hopen p hxU
    let ar : AdmissibleRadius B U
        (rawCapTriangle B f d p) :=
      ⟨r, hr, by
        rintro y ⟨q, hq, rfl⟩
        exact hball hq⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨rawCapTriangle B f d p, hx⟩,
        Set.mem_iUnion.mpr
          ⟨ar, mem_rawBall_self B _ hr⟩⟩
  · have hopen :
        IsOpen ((isolatedCapMap B v) ⁻¹' U) :=
      hU.preimage (continuous_isolatedCapMap B v)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hopen p hxU
    let ar : AdmissibleRadius B U
        (rawIsolatedCap B v p) :=
      ⟨r, hr, by
        rintro y ⟨q, hq, rfl⟩
        exact hball hq⟩
    exact Set.mem_iUnion.mpr
      ⟨⟨rawIsolatedCap B v p, hx⟩,
        Set.mem_iUnion.mpr
          ⟨ar, mem_rawBall_self B _ hr⟩⟩

/-- A quotient neighborhood whose entire raw preimage lies in admissible
small balls around representatives of its centre. -/
theorem exists_open_localStar
    (B : RibbonBlueprint G)
    (z : PolygonalSurface B)
    (U : Set (PolygonalSurface B))
    (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ V : Set (PolygonalSurface B),
      IsOpen V ∧ z ∈ V ∧
        quotientMap B ⁻¹' V ⊆ rawLocalStar B z U := by
  exact
    exists_open_quotient_nhds_preimage_subset
      (SurfaceSetoid B)
      (PolygonalGlueBounded.isClosed_surfaceSetoidGraph B)
      z
      (isOpen_rawLocalStar B z U)
      (fun x hx =>
        fiber_subset_rawLocalStar B z U hU hzU x hx)

/-! ## Endpoint formula inside one admissible ball -/

/-- A path contained in a local primitive set has the expected primitive
increment. -/
theorem cellIntegral_eq_localPrimitive_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s)
    (η : HolomorphicOneForms (ComponentSurface B c))
    (F : s → ComponentSurface B c) (hF : Continuous F)
    (U : Set (ComponentSurface B c)) (H : ComponentSurface B c → ℂ)
    (hU : IsOpen U) (hH : IsLocalPrimitiveOn η H U)
    (p q : s)
    (hpath : ∀ t : Set.Icc (0 : ℝ) 1,
      F (convexPath hs p q t) ∈ U) :
    cellIntegral η hs F hF p q =
      H (F q) - H (F p) := by
  let a := (convexPath hs p q).map hF
  have hblock :=
    pathPrimValue_trans_primitive_block η
      (Path.refl (F p)) hU hH a hpath
  rw [pathPrimValue_trans, pathPrimValue_refl] at hblock
  change
    pathPrimValue η a.extend
        a.continuous_extend.continuousOn =
      H (F q) - H (F p)
  linear_combination hblock

/-- The canonical affine path from the centre of a subtype ball to any
point of that ball remains in the same ball. -/
theorem convexPath_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s)
    (p q : s) {r : ℝ} (hr : 0 < r)
    (hq : q ∈ Metric.ball p r)
    (t : Set.Icc (0 : ℝ) 1) :
    convexPath hs p q t ∈ Metric.ball p r := by
  have hq' : q.1 ∈ Metric.ball p.1 r := hq
  have ht :=
    (convex_ball p.1 r).lineMap_mem
      (Metric.mem_ball_self hr) hq' t.2
  change
    dist (AffineMap.lineMap p.1 q.1 (t : ℝ)) p.1 < r
  exact ht

/-- On an admissible ball in a square, the descended potential differs
from a chart-local primitive by the value of that constant at the centre
of the ball. -/
theorem componentPotential_square_eq_localPrimitive
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c)
    (p q : RibbonBandGluing.UnitSquareCell)
    (U : Set (ComponentSurface B c))
    (H : ComponentSurface B c → ℂ)
    (hU : IsOpen U) (hH : IsLocalPrimitiveOn η H U)
    (hpath :
      ∀ t : Set.Icc (0 : ℝ) 1,
        componentSquarePoint B c v hv
            (convexPath convex_unitSquare p q t) ∈ U) :
    componentPotential η φ hedge hnonisolated
          (componentSquarePoint B c v hv q) =
        H (componentSquarePoint B c v hv q) +
          (componentPotential η φ hedge hnonisolated
              (componentSquarePoint B c v hv p) -
            H (componentSquarePoint B c v hv p)) := by
  have hint :=
    cellIntegral_eq_localPrimitive_sub
      convex_unitSquare η
      (componentSquarePoint B c v hv)
      (continuous_componentSquareMap B c v hv)
      U H hU hH p q hpath
  have hpot :
      componentPotential η φ hedge hnonisolated
            (componentSquarePoint B c v hv q) -
          componentPotential η φ hedge hnonisolated
            (componentSquarePoint B c v hv p) =
        squareCellIntegral η v hv p q := by
    change
      rawPotential η φ (rawSquare B v q) -
          rawPotential η φ (rawSquare B v p) =
        squareCellIntegral η v hv p q
    rw [rawPotential_square_of_component η φ v hv q,
      rawPotential_square_of_component η φ v hv p]
    exact squarePotential_sub η φ v hv p q
  change
    squareCellIntegral η v hv p q =
      H (componentSquarePoint B c v hv q) -
        H (componentSquarePoint B c v hv p) at hint
  linear_combination hpot + hint

/-- The analogous local-constant formula in an edge band. -/
theorem componentPotential_band_eq_localPrimitive
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (p q : RibbonBandGluing.BandRectangleCell B e)
    (U : Set (ComponentSurface B c))
    (H : ComponentSurface B c → ℂ)
    (hU : IsOpen U) (hH : IsLocalPrimitiveOn η H U)
    (hpath :
      ∀ t : Set.Icc (0 : ℝ) 1,
        componentBandPoint B c e he
            (convexPath (convex_bandRectangle B e) p q t) ∈ U) :
    componentPotential η φ hedge hnonisolated
          (componentBandPoint B c e he q) =
        H (componentBandPoint B c e he q) +
          (componentPotential η φ hedge hnonisolated
              (componentBandPoint B c e he p) -
            H (componentBandPoint B c e he p)) := by
  have hint :=
    cellIntegral_eq_localPrimitive_sub
      (convex_bandRectangle B e) η
      (componentBandPoint B c e he)
      (continuous_componentBandMap B c e he)
      U H hU hH p q hpath
  have hpot :
      componentPotential η φ hedge hnonisolated
            (componentBandPoint B c e he q) -
          componentPotential η φ hedge hnonisolated
            (componentBandPoint B c e he p) =
        bandCellIntegral η e he p q := by
    change
      rawPotential η φ (rawBand B e q) -
          rawPotential η φ (rawBand B e p) =
        bandCellIntegral η e he p q
    rw [rawPotential_band_of_component η φ e he q,
      rawPotential_band_of_component η φ e he p]
    exact bandPotential_sub η φ e he p q
  change
    bandCellIntegral η e he p q =
      H (componentBandPoint B c e he q) -
        H (componentBandPoint B c e he p) at hint
  linear_combination hpot + hint

/-- The analogous local-constant formula in a face cap triangle. -/
theorem componentPotential_cap_eq_localPrimitive
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (hd : B.rotationSystem.componentOf (G.dartVertex d) = c)
    (p q : CapMetricGluing.FaceTriangle B f d)
    (U : Set (ComponentSurface B c))
    (H : ComponentSurface B c → ℂ)
    (hU : IsOpen U) (hH : IsLocalPrimitiveOn η H U)
    (hpath :
      ∀ t : Set.Icc (0 : ℝ) 1,
        componentCapPoint B c f d hd
            (convexPath (convex_faceTriangle B f d) p q t) ∈ U) :
    componentPotential η φ hedge hnonisolated
          (componentCapPoint B c f d hd q) =
        H (componentCapPoint B c f d hd q) +
          (componentPotential η φ hedge hnonisolated
              (componentCapPoint B c f d hd p) -
            H (componentCapPoint B c f d hd p)) := by
  have hint :=
    cellIntegral_eq_localPrimitive_sub
      (convex_faceTriangle B f d) η
      (componentCapPoint B c f d hd)
      (continuous_componentCapMap B c f d hd)
      U H hU hH p q hpath
  have hpot :
      componentPotential η φ hedge hnonisolated
            (componentCapPoint B c f d hd q) -
          componentPotential η φ hedge hnonisolated
            (componentCapPoint B c f d hd p) =
        cellIntegral η (convex_faceTriangle B f d)
          (componentCapPoint B c f d hd)
          (continuous_componentCapMap B c f d hd) p q := by
    change
      rawPotential η φ (rawCapTriangle B f d q) -
          rawPotential η φ (rawCapTriangle B f d p) =
        cellIntegral η (convex_faceTriangle B f d)
          (componentCapPoint B c f d hd)
          (continuous_componentCapMap B c f d hd) p q
    rw [rawPotential_cap_of_component η φ f d hd q,
      rawPotential_cap_of_component η φ f d hd p]
    exact capPotential_sub η φ f d hd p q
  change
    cellIntegral η (convex_faceTriangle B f d)
        (componentCapPoint B c f d hd)
        (continuous_componentCapMap B c f d hd) p q =
      H (componentCapPoint B c f d hd q) -
        H (componentCapPoint B c f d hd p) at hint
  linear_combination hpot + hint

/-! ## Local equality after descent -/

/-- If a raw representative of `y` lies in the local star around `z`,
the descended potential and a chart-local primitive differ at `y` by
their difference at `z`.  The proof may use whichever raw cell contains
that representative; compatibility of the descended potential makes the
answer independent of this choice. -/
theorem componentPotential_eq_localPrimitive_of_mem_rawLocalStar
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (z y : ComponentSurface B c)
    (U₀ : Set (PolygonalSurface B))
    (U : Set (ComponentSurface B c))
    (H : ComponentSurface B c → ℂ)
    (hU : IsOpen U) (hH : IsLocalPrimitiveOn η H U)
    (hrestrict :
      ∀ a : ComponentSurface B c, a.1 ∈ U₀ → a ∈ U)
    (w : RawCell B)
    (hwy : quotientMap B w = y.1)
    (hwstar : w ∈ rawLocalStar B z.1 U₀) :
    componentPotential η φ hedge hnonisolated y =
      H y +
        (componentPotential η φ hedge hnonisolated z - H z) := by
  rw [rawLocalStar] at hwstar
  rcases Set.mem_iUnion.mp hwstar with ⟨x, hwstar⟩
  rcases Set.mem_iUnion.mp hwstar with ⟨r, hwball⟩
  rcases x with ⟨x, hxz⟩
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ |
      ⟨f, d, p⟩ | ⟨v, p⟩
  · rcases hwball with ⟨q, hq, rfl⟩
    have hv : B.rotationSystem.componentOf v = c := by
      calc
        B.rotationSystem.componentOf v =
            componentMap B
              (quotientMap B (rawSquare B v p)) := rfl
        _ = componentMap B z.1 := congrArg (componentMap B) hxz
        _ = c := z.2
    have hz :
        z = componentSquarePoint B c v hv p := by
      apply Subtype.ext
      exact hxz.symm
    have hy :
        y = componentSquarePoint B c v hv q := by
      apply Subtype.ext
      exact hwy.symm
    have hpath :
        ∀ t : Set.Icc (0 : ℝ) 1,
          componentSquarePoint B c v hv
              (convexPath convex_unitSquare p q t) ∈ U := by
      intro t
      apply hrestrict
      apply r.2.2
      exact
        ⟨convexPath convex_unitSquare p q t,
          convexPath_mem_ball convex_unitSquare p q
            r.2.1 hq t, rfl⟩
    have h :=
      componentPotential_square_eq_localPrimitive
        η φ hedge hnonisolated v hv p q
        U H hU hH hpath
    simpa [hz, hy] using h
  · rcases hwball with ⟨q, hq, rfl⟩
    have he :
        B.rotationSystem.componentOf (G.source e) = c := by
      calc
        B.rotationSystem.componentOf (G.source e) =
            componentMap B
              (quotientMap B (rawBand B e p)) := rfl
        _ = componentMap B z.1 := congrArg (componentMap B) hxz
        _ = c := z.2
    have hz :
        z = componentBandPoint B c e he p := by
      apply Subtype.ext
      exact hxz.symm
    have hy :
        y = componentBandPoint B c e he q := by
      apply Subtype.ext
      exact hwy.symm
    have hpath :
        ∀ t : Set.Icc (0 : ℝ) 1,
          componentBandPoint B c e he
              (convexPath (convex_bandRectangle B e) p q t) ∈ U := by
      intro t
      apply hrestrict
      apply r.2.2
      exact
        ⟨convexPath (convex_bandRectangle B e) p q t,
          convexPath_mem_ball (convex_bandRectangle B e) p q
            r.2.1 hq t, rfl⟩
    have h :=
      componentPotential_band_eq_localPrimitive
        η φ hedge hnonisolated e he p q
        U H hU hH hpath
    simpa [hz, hy] using h
  · rcases hwball with ⟨q, hq, rfl⟩
    have hd :
        B.rotationSystem.componentOf (G.dartVertex d) = c := by
      calc
        B.rotationSystem.componentOf (G.dartVertex d) =
            componentMap B
              (quotientMap B (rawCapTriangle B f d p)) := rfl
        _ = componentMap B z.1 := congrArg (componentMap B) hxz
        _ = c := z.2
    have hz :
        z = componentCapPoint B c f d hd p := by
      apply Subtype.ext
      exact hxz.symm
    have hy :
        y = componentCapPoint B c f d hd q := by
      apply Subtype.ext
      exact hwy.symm
    have hpath :
        ∀ t : Set.Icc (0 : ℝ) 1,
          componentCapPoint B c f d hd
              (convexPath (convex_faceTriangle B f d) p q t) ∈ U := by
      intro t
      apply hrestrict
      apply r.2.2
      exact
        ⟨convexPath (convex_faceTriangle B f d) p q t,
          convexPath_mem_ball (convex_faceTriangle B f d) p q
            r.2.1 hq t, rfl⟩
    have h :=
      componentPotential_cap_eq_localPrimitive
        η φ hedge hnonisolated f d hd p q
        U H hU hH hpath
    simpa [hz, hy] using h
  · have hv : B.rotationSystem.componentOf (v : G.Vertex) = c := by
      calc
        B.rotationSystem.componentOf (v : G.Vertex) =
            componentMap B
              (quotientMap B (rawIsolatedCap B v p)) := rfl
        _ = componentMap B z.1 := congrArg (componentMap B) hxz
        _ = c := z.2
    exact (hnonisolated v hv).elim

/-- The descended cellular potential is a holomorphic primitive of `η`
on the whole selected component. -/
theorem componentPotential_isLocalPrimitiveOn_univ
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    IsLocalPrimitiveOn η
      (componentPotential η φ hedge hnonisolated) Set.univ := by
  intro z _hz
  obtain ⟨U, H, hU, hzU, _hUpc, hH⟩ :=
    exists_isLocalPrimitiveOn η z
  rw [isOpen_induced_iff] at hU
  obtain ⟨U₀, hU₀, hUeq⟩ := hU
  have hzU₀ : z.1 ∈ U₀ := by
    change z ∈ Subtype.val ⁻¹' U₀
    rw [hUeq]
    exact hzU
  obtain ⟨V, hV, hzV, hVstar⟩ :=
    exists_open_localStar B z.1 U₀ hU₀ hzU₀
  let W : Set (ComponentSurface B c) :=
    Subtype.val ⁻¹' V
  have hW : IsOpen W :=
    hV.preimage continuous_subtype_val
  have hzW : z ∈ W := hzV
  have hrestrict :
      ∀ a : ComponentSurface B c, a.1 ∈ U₀ → a ∈ U := by
    intro a ha
    rw [← hUeq]
    exact ha
  have hkey :
      ∀ y ∈ W,
        componentPotential η φ hedge hnonisolated y =
          H y +
            (componentPotential η φ hedge hnonisolated z - H z) := by
    intro y hy
    obtain ⟨w, hwy⟩ :=
      quotientMap_surjective B y.1
    have hwstar :
        w ∈ rawLocalStar B z.1 U₀ := by
      apply hVstar
      change y.1 ∈ V at hy
      change quotientMap B w ∈ V
      rw [hwy]
      exact hy
    exact
      componentPotential_eq_localPrimitive_of_mem_rawLocalStar
        η φ hedge hnonisolated z y U₀ U H
        (by
          rw [← hUeq]
          exact hU₀.preimage continuous_subtype_val)
        hH hrestrict w hwy hwstar
  have hloc :
      componentPotential η φ hedge hnonisolated =ᶠ[𝓝 z]
        (H + fun _ =>
          componentPotential η φ hedge hnonisolated z - H z) := by
    filter_upwards [hW.mem_nhds hzW] with y hy
    exact hkey y hy
  constructor
  · exact MDifferentiableAt.congr_of_eventuallyEq
      ((hH z hzU).1.add mdifferentiableAt_const) hloc
  · intro v
    have hmf :
        mfderiv 𝓘(ℂ) 𝓘(ℂ)
            (componentPotential η φ hedge hnonisolated) z =
          mfderiv 𝓘(ℂ) 𝓘(ℂ)
            (H + fun _ =>
              componentPotential η φ hedge hnonisolated z - H z) z :=
      hloc.mfderiv_eq
    have hmfH :
        mfderiv 𝓘(ℂ) 𝓘(ℂ)
            (H + fun _ =>
              componentPotential η φ hedge hnonisolated z - H z) z =
          mfderiv 𝓘(ℂ) 𝓘(ℂ) H z := by
      rw [mfderiv_add (hH z hzU).1 mdifferentiableAt_const,
        mfderiv_const]
      exact add_zero _
    rw [hmf, hmfH]
    exact (hH z hzU).2 v

/-- A holomorphic one-form whose cellular edge periods are a vertex
coboundary is identically zero on every non-isolated polygonal
component. -/
theorem holomorphicOneForm_eq_zero_of_edge_coboundary
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c) :
    η = 0 := by
  let F :=
    componentPotential η φ hedge hnonisolated
  have hF :
      IsLocalPrimitiveOn η F Set.univ :=
    componentPotential_isLocalPrimitiveOn_univ
      η φ hedge hnonisolated
  exact
    Jacobians.holomorphicOneForm_eq_zero_of_hasPrimitive
      η F
      (fun z => (hF z (Set.mem_univ z)).1)
      (fun z v => (hF z (Set.mem_univ z)).2 v)

/-- Consequently all based loop periods vanish.  This is the second
analytic field of the cellular period presentation. -/
theorem loops_zero_of_edge_coboundary
    (η : HolomorphicOneForms (ComponentSurface B c))
    (φ : G.Vertex → ℂ)
    (hedge :
      ∀ e,
        pathPrimValue η
            (PolygonalCellularVertexPaths.edgePath B c e).extend
            (PolygonalCellularVertexPaths.edgePath B c e).continuous_extend.continuousOn =
          φ (G.target e) - φ (G.source e))
    (hnonisolated :
      ∀ v : IsolatedVertex G,
        B.rotationSystem.componentOf v ≠ c)
    (x : ComponentSurface B c)
    (q : Path x x) :
    pathPrimValue η q.extend
      q.continuous_extend.continuousOn = 0 := by
  have hη :=
    holomorphicOneForm_eq_zero_of_edge_coboundary
      η φ hedge hnonisolated
  subst η
  exact PathPrimitiveLinearity.pathPrimValue_zero
    q.continuous_extend.continuousOn

end PolygonalCellularPrimitiveLocal
end SdpBounds
