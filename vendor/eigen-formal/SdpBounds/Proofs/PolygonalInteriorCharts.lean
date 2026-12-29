import SdpBounds.Proofs.PolygonalSurfaceInteriors

/-!
# Genuine charts on polygon interiors

The quotient topology is coinduced by the raw-cell quotient map.  Since a
strict cell interior is disjoint from every generating gluing, every open
subset of that interior is saturated.  Its image in the quotient is
therefore open.  Combining this with the previously proved singleton-class
property gives literal open embeddings for square and band interiors.
-/

namespace SdpBounds
namespace PolygonalInteriorCharts

open PolygonalSurfaceQuotient
open PolygonalSurfaceInteriors

variable {G : Multigraph}

abbrev OpenUnitSquareCell :=
  {p : RibbonBandGluing.UnitSquareCell // InOpenUnitSquare p}

abbrev OpenBandRectangleCell
    (B : RibbonBlueprint G) (e : G.Edge) :=
  {p : RibbonBandGluing.BandRectangleCell B e //
    InOpenBandRectangle B e p}

abbrev OpenFaceTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :=
  {p : CapMetricGluing.FaceTriangle B f d //
    InOpenFaceTriangle B f d p}

def rawOpenSquare
    (B : RibbonBlueprint G) (v : G.Vertex) :
    OpenUnitSquareCell → RawCell B :=
  fun p => rawSquare B v p.1

def openSquareMap
    (B : RibbonBlueprint G) (v : G.Vertex) :
    OpenUnitSquareCell → PolygonalSurface B :=
  fun p => squareMap B v p.1

def rawOpenBand
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenBandRectangleCell B e → RawCell B :=
  fun p => rawBand B e p.1

def openBandMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    OpenBandRectangleCell B e → PolygonalSurface B :=
  fun p => bandMap B e p.1

def rawOpenCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenFaceTriangle B f d → RawCell B :=
  fun p => rawCapTriangle B f d p.1

def openCapTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenFaceTriangle B f d → PolygonalSurface B :=
  fun p => capTriangleMap B f d p.1

def rawOpenIsolatedCap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    OpenUnitSquareCell → RawCell B :=
  fun p => rawIsolatedCap B v p.1

def openIsolatedCapMap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    OpenUnitSquareCell → PolygonalSurface B :=
  fun p => isolatedCapMap B v p.1

private theorem isOpen_openUnitSquare :
    IsOpen {p : RibbonBandGluing.UnitSquareCell |
      InOpenUnitSquare p} := by
  have h₁ : IsOpen
      {p : RibbonBandGluing.UnitSquareCell |
        (0 : ℝ) < p.1.1} :=
    isOpen_lt continuous_const
      (continuous_fst.comp continuous_subtype_val)
  have h₂ : IsOpen
      {p : RibbonBandGluing.UnitSquareCell |
        p.1.1 < (1 : ℝ)} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val)
      continuous_const
  have h₃ : IsOpen
      {p : RibbonBandGluing.UnitSquareCell |
        (0 : ℝ) < p.1.2} :=
    isOpen_lt continuous_const
      (continuous_snd.comp continuous_subtype_val)
  have h₄ : IsOpen
      {p : RibbonBandGluing.UnitSquareCell |
        p.1.2 < (1 : ℝ)} :=
    isOpen_lt (continuous_snd.comp continuous_subtype_val)
      continuous_const
  simpa only [InOpenUnitSquare, Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter h₄))

private theorem isOpen_openBandRectangle
    (B : RibbonBlueprint G) (e : G.Edge) :
    IsOpen {p : RibbonBandGluing.BandRectangleCell B e |
      InOpenBandRectangle B e p} := by
  have h₁ : IsOpen
      {p : RibbonBandGluing.BandRectangleCell B e |
        (0 : ℝ) < p.1.1} :=
    isOpen_lt continuous_const
      (continuous_fst.comp continuous_subtype_val)
  have h₂ : IsOpen
      {p : RibbonBandGluing.BandRectangleCell B e |
        p.1.1 < (1 : ℝ)} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val)
      continuous_const
  have h₃ : IsOpen
      {p : RibbonBandGluing.BandRectangleCell B e |
        (0 : ℝ) < p.1.2} :=
    isOpen_lt continuous_const
      (continuous_snd.comp continuous_subtype_val)
  have h₄ : IsOpen
      {p : RibbonBandGluing.BandRectangleCell B e |
        p.1.2 < B.width e} :=
    isOpen_lt (continuous_snd.comp continuous_subtype_val)
      continuous_const
  simpa only [InOpenBandRectangle, Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter h₄))

private theorem isOpen_openFaceTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    IsOpen {p : CapMetricGluing.FaceTriangle B f d |
      InOpenFaceTriangle B f d p} := by
  let s := RibbonBoundaryGeometry.faceStepLength B d
  let H := IsoscelesCapTriangle.height
    (RibbonBoundaryGeometry.capRadius B f) s
  have hc₀ : Continuous
      (fun p : CapMetricGluing.FaceTriangle B f d =>
        p.1 1) := by fun_prop
  have hc₁ : Continuous
      (fun p : CapMetricGluing.FaceTriangle B f d =>
        H * (p.1 0 + s / 2) - (s / 2) * p.1 1) := by
    fun_prop
  have hc₂ : Continuous
      (fun p : CapMetricGluing.FaceTriangle B f d =>
        H * (s / 2 - p.1 0) - (s / 2) * p.1 1) := by
    fun_prop
  have h₀ : IsOpen
      {p : CapMetricGluing.FaceTriangle B f d |
        (0 : ℝ) < p.1 1} :=
    isOpen_lt continuous_const hc₀
  have h₁ : IsOpen
      {p : CapMetricGluing.FaceTriangle B f d |
        (0 : ℝ) <
          H * (p.1 0 + s / 2) - (s / 2) * p.1 1} :=
    isOpen_lt continuous_const hc₁
  have h₂ : IsOpen
      {p : CapMetricGluing.FaceTriangle B f d |
        (0 : ℝ) <
          H * (s / 2 - p.1 0) - (s / 2) * p.1 1} :=
    isOpen_lt continuous_const hc₂
  simpa only [InOpenFaceTriangle, s, H, Set.setOf_and] using
    h₀.inter (h₁.inter h₂)

theorem rawOpenSquare_isOpenEmbedding
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Topology.IsOpenEmbedding (rawOpenSquare B v) := by
  exact
    Topology.IsOpenEmbedding.inl.comp
      (Topology.IsOpenEmbedding.sigmaMk.comp
        (isOpen_openUnitSquare.isOpenEmbedding_subtypeVal))

theorem rawOpenBand_isOpenEmbedding
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (rawOpenBand B e) := by
  exact
    Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inl.comp
        (Topology.IsOpenEmbedding.sigmaMk.comp
          ((isOpen_openBandRectangle B e).isOpenEmbedding_subtypeVal)))

theorem rawOpenCapTriangle_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (rawOpenCapTriangle B f d) := by
  exact
    Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inr.comp
        (Topology.IsOpenEmbedding.inl.comp
          (Topology.IsOpenEmbedding.sigmaMk.comp
            (Topology.IsOpenEmbedding.sigmaMk.comp
              ((isOpen_openFaceTriangle B f d
                ).isOpenEmbedding_subtypeVal)))))

theorem rawOpenIsolatedCap_isOpenEmbedding
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    Topology.IsOpenEmbedding (rawOpenIsolatedCap B v) := by
  exact
    Topology.IsOpenEmbedding.inr.comp
      (Topology.IsOpenEmbedding.inr.comp
        (Topology.IsOpenEmbedding.inr.comp
          (Topology.IsOpenEmbedding.sigmaMk.comp
            isOpen_openUnitSquare.isOpenEmbedding_subtypeVal)))

/-- Any subset of an open square remains saturated after taking its image
under the quotient map. -/
theorem quotient_preimage_image_rawOpenSquare
    (B : RibbonBlueprint G) (v : G.Vertex)
    (s : Set OpenUnitSquareCell) :
    quotientMap B ⁻¹'
        (quotientMap B '' (rawOpenSquare B v '' s)) =
      rawOpenSquare B v '' s := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawSquare B v p.1) x :=
      Quotient.exact hq
    have hx :=
      eq_of_eqvGen_openSquare B v p.1 p.2 heqv
    exact ⟨p, hp, hx.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rawSquare B v p.1, ⟨p, hp, rfl⟩, rfl⟩

/-- Any subset of an open band remains saturated after taking its image
under the quotient map. -/
theorem quotient_preimage_image_rawOpenBand
    (B : RibbonBlueprint G) (e : G.Edge)
    (s : Set (OpenBandRectangleCell B e)) :
    quotientMap B ⁻¹'
        (quotientMap B '' (rawOpenBand B e '' s)) =
      rawOpenBand B e '' s := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawBand B e p.1) x :=
      Quotient.exact hq
    have hx :=
      eq_of_eqvGen_openBand B e p.1 p.2 heqv
    exact ⟨p, hp, hx.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rawBand B e p.1, ⟨p, hp, rfl⟩, rfl⟩

theorem quotient_preimage_image_rawOpenCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (s : Set (OpenFaceTriangle B f d)) :
    quotientMap B ⁻¹'
        (quotientMap B ''
          (rawOpenCapTriangle B f d '' s)) =
      rawOpenCapTriangle B f d '' s := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawCapTriangle B f d p.1) x :=
      Quotient.exact hq
    have hx :=
      eq_of_eqvGen_openCapTriangle B f d p.1 p.2 heqv
    exact ⟨p, hp, hx.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rawCapTriangle B f d p.1,
      ⟨p, hp, rfl⟩, rfl⟩

theorem quotient_preimage_image_rawOpenIsolatedCap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (s : Set OpenUnitSquareCell) :
    quotientMap B ⁻¹'
        (quotientMap B ''
          (rawOpenIsolatedCap B v '' s)) =
      rawOpenIsolatedCap B v '' s := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    have heqv :
        Relation.EqvGen (ElementaryGlue B)
          (rawIsolatedCap B v p.1) x :=
      Quotient.exact hq
    have hx :=
      eq_of_eqvGen_openIsolatedCap B v p.1 p.2 heqv
    exact ⟨p, hp, hx.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rawIsolatedCap B v p.1,
      ⟨p, hp, rfl⟩, rfl⟩

theorem openSquareMap_continuous
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Continuous (openSquareMap B v) :=
  (continuous_squareMap B v).comp continuous_subtype_val

theorem openBandMap_continuous
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (openBandMap B e) :=
  (continuous_bandMap B e).comp continuous_subtype_val

theorem openCapTriangleMap_continuous
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Continuous (openCapTriangleMap B f d) :=
  (continuous_capTriangleMap B f d).comp
    continuous_subtype_val

theorem openIsolatedCapMap_continuous
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    Continuous (openIsolatedCapMap B v) :=
  (continuous_isolatedCapMap B v).comp
    continuous_subtype_val

theorem openSquareMap_injective
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Function.Injective (openSquareMap B v) := by
  intro p q h
  apply Subtype.ext
  exact squareMap_injective_on_open B v p.2 q.2 h

theorem openBandMap_injective
    (B : RibbonBlueprint G) (e : G.Edge) :
    Function.Injective (openBandMap B e) := by
  intro p q h
  apply Subtype.ext
  exact bandMap_injective_on_open B e p.2 h

theorem openCapTriangleMap_injective
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Function.Injective (openCapTriangleMap B f d) := by
  intro p q h
  apply Subtype.ext
  exact capTriangleMap_injective_on_open B f d p.2 h

theorem openIsolatedCapMap_injective
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    Function.Injective (openIsolatedCapMap B v) := by
  intro p q h
  apply Subtype.ext
  exact isolatedCapMap_injective_on_open B v p.2 h

theorem openSquareMap_isOpenMap
    (B : RibbonBlueprint G) (v : G.Vertex) :
    IsOpenMap (openSquareMap B v) := by
  intro s hs
  have hraw :
      IsOpen (rawOpenSquare B v '' s) :=
    (rawOpenSquare_isOpenEmbedding B v).isOpenMap s hs
  have hpre :
      quotientMap B ⁻¹' (openSquareMap B v '' s) =
        rawOpenSquare B v '' s := by
    rw [show openSquareMap B v '' s =
        quotientMap B '' (rawOpenSquare B v '' s) by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨rawOpenSquare B v p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩]
    exact quotient_preimage_image_rawOpenSquare B v s
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹' (openSquareMap B v '' s))
  rw [hpre]
  exact hraw

theorem openBandMap_isOpenMap
    (B : RibbonBlueprint G) (e : G.Edge) :
    IsOpenMap (openBandMap B e) := by
  intro s hs
  have hraw :
      IsOpen (rawOpenBand B e '' s) :=
    (rawOpenBand_isOpenEmbedding B e).isOpenMap s hs
  have hpre :
      quotientMap B ⁻¹' (openBandMap B e '' s) =
        rawOpenBand B e '' s := by
    rw [show openBandMap B e '' s =
        quotientMap B '' (rawOpenBand B e '' s) by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨rawOpenBand B e p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩]
    exact quotient_preimage_image_rawOpenBand B e s
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹' (openBandMap B e '' s))
  rw [hpre]
  exact hraw

theorem openCapTriangleMap_isOpenMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    IsOpenMap (openCapTriangleMap B f d) := by
  intro s hs
  have hraw :
      IsOpen (rawOpenCapTriangle B f d '' s) :=
    (rawOpenCapTriangle_isOpenEmbedding B f d
      ).isOpenMap s hs
  have hpre :
      quotientMap B ⁻¹'
          (openCapTriangleMap B f d '' s) =
        rawOpenCapTriangle B f d '' s := by
    rw [show openCapTriangleMap B f d '' s =
        quotientMap B ''
          (rawOpenCapTriangle B f d '' s) by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨rawOpenCapTriangle B f d p,
          ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩]
    exact
      quotient_preimage_image_rawOpenCapTriangle
        B f d s
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹'
      (openCapTriangleMap B f d '' s))
  rw [hpre]
  exact hraw

theorem openIsolatedCapMap_isOpenMap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    IsOpenMap (openIsolatedCapMap B v) := by
  intro s hs
  have hraw :
      IsOpen (rawOpenIsolatedCap B v '' s) :=
    (rawOpenIsolatedCap_isOpenEmbedding B v).isOpenMap s hs
  have hpre :
      quotientMap B ⁻¹'
          (openIsolatedCapMap B v '' s) =
        rawOpenIsolatedCap B v '' s := by
    rw [show openIsolatedCapMap B v '' s =
        quotientMap B ''
          (rawOpenIsolatedCap B v '' s) by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨rawOpenIsolatedCap B v p,
          ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩]
    exact
      quotient_preimage_image_rawOpenIsolatedCap
        B v s
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹'
      (openIsolatedCapMap B v '' s))
  rw [hpre]
  exact hraw

/-- Strict vertex-square interiors are genuine open subspaces of the
polygonal quotient. -/
theorem openSquareMap_isOpenEmbedding
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Topology.IsOpenEmbedding (openSquareMap B v) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (openSquareMap_continuous B v)
    (openSquareMap_injective B v)
    (openSquareMap_isOpenMap B v)

/-- Strict edge-band interiors are genuine open subspaces of the polygonal
quotient. -/
theorem openBandMap_isOpenEmbedding
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (openBandMap B e) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (openBandMap_continuous B e)
    (openBandMap_injective B e)
    (openBandMap_isOpenMap B e)

/-- Strict cap-triangle interiors are genuine open subspaces of the
polygonal quotient. -/
theorem openCapTriangleMap_isOpenEmbedding
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Topology.IsOpenEmbedding (openCapTriangleMap B f d) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (openCapTriangleMap_continuous B f d)
    (openCapTriangleMap_injective B f d)
    (openCapTriangleMap_isOpenMap B f d)

/-- Strict isolated-cap interiors are genuine open subspaces of the
polygonal quotient. -/
theorem openIsolatedCapMap_isOpenEmbedding
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G) :
    Topology.IsOpenEmbedding (openIsolatedCapMap B v) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (openIsolatedCapMap_continuous B v)
    (openIsolatedCapMap_injective B v)
    (openIsolatedCapMap_isOpenMap B v)

end PolygonalInteriorCharts
end SdpBounds
