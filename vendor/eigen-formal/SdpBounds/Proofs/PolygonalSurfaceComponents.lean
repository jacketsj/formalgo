import SdpBounds.Proofs.PolygonalGlueBounded

/-!
# Component bookkeeping for the polygonal ribbon quotient

The capped ribbon construction is performed componentwise.  This file
proves, from the generating gluing equations rather than by an informal
picture, that no boundary identification crosses a component of the
rotation system.  Consequently the finite component label descends to the
whole polygonal quotient.
-/

namespace SdpBounds
namespace PolygonalSurfaceComponents

open Multigraph
open RibbonCellComplex
open PolygonalSurfaceQuotient

variable {G : Multigraph}

theorem componentOf_dartVertex_eq_source
    (R : G.RotationSystem) (d : G.Dart) :
    R.componentOf (G.dartVertex d) =
      R.componentOf (G.source d.1) := by
  rcases d with ⟨e, b⟩
  cases b
  · rfl
  · exact (R.component_sound e).symm

theorem componentOf_otherDartVertex_eq_source
    (R : G.RotationSystem) (d : G.Dart) :
    R.componentOf (otherDartVertex G d) =
      R.componentOf (G.source d.1) := by
  rcases d with ⟨e, b⟩
  cases b
  · exact (R.component_sound e).symm
  · rfl

theorem componentOf_facePerm
    (R : G.RotationSystem) (d : G.Dart) :
    R.componentOf
        (G.dartVertex (FaceCycles.facePerm R d)) =
      R.componentOf (G.dartVertex d) := by
  rw [RibbonCellComplex.dartVertex_facePerm]
  exact (componentOf_otherDartVertex_eq_source R d).trans
    (componentOf_dartVertex_eq_source R d).symm

/-- Component label of a point before taking the gluing quotient. -/
def rawComponent
    (B : RibbonBlueprint G) :
    RawCell B → B.rotationSystem.Component
  | Sum.inl s =>
      B.rotationSystem.componentOf s.1
  | Sum.inr (Sum.inl b) =>
      B.rotationSystem.componentOf (G.source b.1)
  | Sum.inr (Sum.inr (Sum.inl t)) =>
      B.rotationSystem.componentOf
        (G.dartVertex (t.2.1 : G.Dart))
  | Sum.inr (Sum.inr (Sum.inr c)) =>
      B.rotationSystem.componentOf c.1.1

/-- Every literal generating gluing preserves the rotation-system
component label. -/
theorem rawComponent_eq_of_elementary
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : ElementaryGlue B x y) :
    rawComponent B x = rawComponent B y := by
  cases h with
  | square_band d t =>
      exact componentOf_dartVertex_eq_source
        B.rotationSystem d
  | band_cap f d t =>
      exact (componentOf_dartVertex_eq_source
        B.rotationSystem d).symm
  | square_cap f d i hi hpos t =>
      exact componentOf_facePerm B.rotationSystem d
  | cap_seam f d t =>
      exact (componentOf_facePerm
        B.rotationSystem d).symm
  | isolated_cap v i t =>
      rfl

/-- The same invariant is preserved by the complete equivalence closure,
including reversed and concatenated gluing paths. -/
theorem rawComponent_eq_of_eqvGen
    (B : RibbonBlueprint G) {x y : RawCell B}
    (h : Relation.EqvGen (ElementaryGlue B) x y) :
    rawComponent B x = rawComponent B y := by
  induction h with
  | rel x y hxy =>
      exact rawComponent_eq_of_elementary B hxy
  | refl =>
      rfl
  | symm x y hxy ih =>
      exact ih.symm
  | trans x y z hxy hyz ihxy ihyz =>
      exact ihxy.trans ihyz

/-- The component label on the polygonal quotient. -/
def componentMap
    (B : RibbonBlueprint G) :
    PolygonalSurface B → B.rotationSystem.Component :=
  Quotient.lift (rawComponent B) fun _ _ h =>
    rawComponent_eq_of_eqvGen B h

@[simp] theorem componentMap_quotientMap
    (B : RibbonBlueprint G) (x : RawCell B) :
    componentMap B (quotientMap B x) = rawComponent B x :=
  rfl

@[simp] theorem componentMap_squareMap
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell) :
    componentMap B (squareMap B v p) =
      B.rotationSystem.componentOf v :=
  rfl

@[simp] theorem componentMap_bandMap
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e) :
    componentMap B (bandMap B e p) =
      B.rotationSystem.componentOf (G.source e) :=
  rfl

@[simp] theorem componentMap_capTriangleMap
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) :
    componentMap B (capTriangleMap B f d p) =
      B.rotationSystem.componentOf (G.dartVertex d) :=
  rfl

@[simp] theorem componentMap_isolatedCapMap
    (B : RibbonBlueprint G) (v : IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell) :
    componentMap B (isolatedCapMap B v p) =
      B.rotationSystem.componentOf v :=
  rfl

/-- A fixed interior point used only to exhibit a point in each component
fiber. -/
noncomputable def squareCenter :
    RibbonBandGluing.UnitSquareCell :=
  ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), by
    norm_num [RibbonBandGluing.InUnitSquare]⟩

/-- Every finite component label occurs on the quotient. -/
theorem componentMap_surjective
    (B : RibbonBlueprint G) :
    Function.Surjective (componentMap B) := by
  intro c
  obtain ⟨v, hv⟩ :=
    B.rotationSystem.component_surjective c
  exact ⟨squareMap B v squareCenter, by simpa using hv⟩

/-- The raw component label is continuous when the finite label type carries
its discrete topology.  The proof is literal on the four coproduct families
of polygonal cells. -/
private theorem continuous_rawComponent
    (B : RibbonBlueprint G) :
    letI : TopologicalSpace B.rotationSystem.Component := ⊥
    Continuous (rawComponent B) := by
  letI : TopologicalSpace B.rotationSystem.Component := ⊥
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_sigma
    intro v
    simpa [Function.comp_def, rawComponent] using
      (continuous_const :
        Continuous (fun _ : RibbonBandGluing.UnitSquareCell =>
          B.rotationSystem.componentOf v))
  · apply continuous_sum_dom.mpr
    constructor
    · apply continuous_sigma
      intro e
      simpa [Function.comp_def, rawComponent] using
        (continuous_const :
          Continuous (fun _ : RibbonBandGluing.BandRectangleCell B e =>
            B.rotationSystem.componentOf (G.source e)))
    · apply continuous_sum_dom.mpr
      constructor
      · apply continuous_sigma
        intro f
        apply continuous_sigma
        intro d
        simpa [Function.comp_def, rawComponent] using
          (continuous_const :
            Continuous
              (fun _ : CapMetricGluing.FaceTriangle B f d =>
                B.rotationSystem.componentOf
                  (G.dartVertex (d : G.Dart))))
      · apply continuous_sigma
        intro v
        simpa [Function.comp_def, rawComponent] using
          (continuous_const :
            Continuous (fun _ : RibbonBandGluing.UnitSquareCell =>
              B.rotationSystem.componentOf v))

/-- A rotation-system component as an actual subspace of the polygonal
quotient. -/
abbrev ComponentSurface
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  {x : PolygonalSurface B // componentMap B x = c}

/-- Each component fiber is simultaneously open and closed in the literal
polygonal quotient. -/
theorem isClopen_componentFiber
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    IsClopen {x : PolygonalSurface B | componentMap B x = c} := by
  letI : TopologicalSpace B.rotationSystem.Component := ⊥
  letI : DiscreteTopology B.rotationSystem.Component := ⟨rfl⟩
  have hraw :
      IsClopen {x : RawCell B | rawComponent B x = c} := by
    have hc : IsClopen ({c} : Set B.rotationSystem.Component) :=
      isClopen_discrete _
    have hp := hc.preimage (continuous_rawComponent B)
    simpa only [Set.preimage, Set.mem_singleton_iff] using hp
  constructor
  · apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
    exact hraw.isClosed
  · apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    exact hraw.isOpen

noncomputable instance componentSurfaceCompactSpace
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    CompactSpace (ComponentSurface B c) :=
  (isClopen_componentFiber B c).isClosed
    |>.isClosedEmbedding_subtypeVal.compactSpace

noncomputable instance componentSurfaceT2Space
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    T2Space (ComponentSurface B c) :=
  inferInstance

end PolygonalSurfaceComponents
end SdpBounds
