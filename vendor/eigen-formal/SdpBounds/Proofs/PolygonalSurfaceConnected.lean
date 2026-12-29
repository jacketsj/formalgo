import SdpBounds.Proofs.PolygonalSurfaceComponents
import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness of a polygonal ribbon component

Connectedness is proved directly from the quotient generators.  A clopen
subset is constant on each connected closed polygonal cell.  The
square--band gluings then propagate that value along graph reachability,
and the band--cap and isolated-cap gluings propagate it to every remaining
cell.
-/

namespace SdpBounds
namespace PolygonalSurfaceConnected

open Multigraph
open PolygonalSurfaceQuotient
open RibbonBoundarySegments

variable {G : Multigraph}

private theorem cell_mem_iff
    {X Y : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f)
    (U : Set Y) (hU : IsClopen U) (p q : X) :
    f p ∈ U ↔ f q ∈ U := by
  have hpre : IsClopen (f ⁻¹' U) := hU.preimage hf
  constructor
  · intro hp
    have hall : f ⁻¹' U = Set.univ :=
      hpre.eq_univ ⟨p, hp⟩
    have hq : q ∈ f ⁻¹' U := by
      rw [hall]
      exact Set.mem_univ q
    exact hq
  · intro hq
    have hall : f ⁻¹' U = Set.univ :=
      hpre.eq_univ ⟨q, hq⟩
    have hp : p ∈ f ⁻¹' U := by
      rw [hall]
      exact Set.mem_univ p
    exact hp

private theorem square_mem_iff
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) (v : G.Vertex)
    (p q : RibbonBandGluing.UnitSquareCell) :
    squareMap B v p ∈ U ↔ squareMap B v q ∈ U :=
  cell_mem_iff (squareMap B v) (continuous_squareMap B v)
    U hU p q

private theorem band_mem_iff
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) (e : G.Edge)
    (p q : RibbonBandGluing.BandRectangleCell B e) :
    bandMap B e p ∈ U ↔ bandMap B e q ∈ U :=
  cell_mem_iff (bandMap B e) (continuous_bandMap B e)
    U hU p q

private theorem cap_mem_iff
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p q : CapMetricGluing.FaceTriangle B f d) :
    capTriangleMap B f d p ∈ U ↔
      capTriangleMap B f d q ∈ U :=
  cell_mem_iff (capTriangleMap B f d)
    (continuous_capTriangleMap B f d) U hU p q

private theorem isolatedCap_mem_iff
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p q : RibbonBandGluing.UnitSquareCell) :
    isolatedCapMap B v p ∈ U ↔
      isolatedCapMap B v q ∈ U :=
  cell_mem_iff (isolatedCapMap B v)
    (continuous_isolatedCapMap B v) U hU p q

noncomputable def attachmentZero
    (B : RibbonBlueprint G) (d : G.Dart) :
    RibbonBandGluing.AttachmentParam B d :=
  ⟨0, le_rfl, (B.width_pos d.1).le⟩

noncomputable def segmentZero
    (B : RibbonBlueprint G)
    (d : G.Dart) (i : Fin 6) :
    SegmentParam B d i :=
  ⟨0, le_rfl, segmentLength_nonneg B d i⟩

private theorem band_mem_of_squareCenter_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) (d : G.Dart)
    (hcenter :
      squareMap B (G.dartVertex d)
        PolygonalSurfaceComponents.squareCenter ∈ U)
    (p : RibbonBandGluing.BandRectangleCell B d.1) :
    bandMap B d.1 p ∈ U := by
  let t := attachmentZero B d
  have hs :
      squareMap B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t) ∈ U :=
    (square_mem_iff B U hU (G.dartVertex d)
      PolygonalSurfaceComponents.squareCenter
      (RibbonBandGluing.squareAttach B d t)).mp hcenter
  have hb :
      bandMap B d.1
        (RibbonBandGluing.bandAttach B d t) ∈ U := by
    have heq :
        squareMap B (G.dartVertex d)
            (RibbonBandGluing.squareAttach B d t) =
          bandMap B d.1
            (RibbonBandGluing.bandAttach B d t) := by
      exact square_band_eq B d t
    rw [← heq]
    exact hs
  exact
    (band_mem_iff B U hU d.1
      (RibbonBandGluing.bandAttach B d t) p).mp hb

private theorem squareCenter_mem_of_band_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) (d : G.Dart)
    (p : RibbonBandGluing.BandRectangleCell B d.1)
    (hp : bandMap B d.1 p ∈ U) :
    squareMap B (G.dartVertex d)
      PolygonalSurfaceComponents.squareCenter ∈ U := by
  let t := attachmentZero B d
  have hb :
      bandMap B d.1
        (RibbonBandGluing.bandAttach B d t) ∈ U :=
    (band_mem_iff B U hU d.1 p
      (RibbonBandGluing.bandAttach B d t)).mp hp
  have hs :
      squareMap B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t) ∈ U := by
    have heq :
        squareMap B (G.dartVertex d)
            (RibbonBandGluing.squareAttach B d t) =
          bandMap B d.1
            (RibbonBandGluing.bandAttach B d t) := by
      exact square_band_eq B d t
    rw [heq]
    exact hb
  exact
    (square_mem_iff B U hU (G.dartVertex d)
      (RibbonBandGluing.squareAttach B d t)
      PolygonalSurfaceComponents.squareCenter).mp hs

private theorem squareCenter_mem_of_adjacent
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) {u v : G.Vertex}
    (hu :
      squareMap B u
        PolygonalSurfaceComponents.squareCenter ∈ U)
    (huv : G.Adjacent u v) :
    squareMap B v
      PolygonalSurfaceComponents.squareCenter ∈ U := by
  obtain ⟨e, h | h⟩ := huv
  · rcases h with ⟨hsource, htarget⟩
    let d₀ : G.Dart := (e, false)
    let d₁ : G.Dart := (e, true)
    have hu' :
        squareMap B (G.dartVertex d₀)
          PolygonalSurfaceComponents.squareCenter ∈ U := by
      change squareMap B (G.source e)
        PolygonalSurfaceComponents.squareCenter ∈ U
      rw [hsource]
      exact hu
    have hb :=
      band_mem_of_squareCenter_mem B U hU d₀ hu'
        (RibbonBandGluing.bandAttach B d₁
          (attachmentZero B d₁))
    have hv' :=
      squareCenter_mem_of_band_mem B U hU d₁
        (RibbonBandGluing.bandAttach B d₁
          (attachmentZero B d₁)) hb
    change squareMap B (G.target e)
      PolygonalSurfaceComponents.squareCenter ∈ U at hv'
    rw [htarget] at hv'
    exact hv'
  · rcases h with ⟨hsource, htarget⟩
    let d₀ : G.Dart := (e, true)
    let d₁ : G.Dart := (e, false)
    have hu' :
        squareMap B (G.dartVertex d₀)
          PolygonalSurfaceComponents.squareCenter ∈ U := by
      change squareMap B (G.target e)
        PolygonalSurfaceComponents.squareCenter ∈ U
      rw [htarget]
      exact hu
    have hb :=
      band_mem_of_squareCenter_mem B U hU d₀ hu'
        (RibbonBandGluing.bandAttach B d₁
          (attachmentZero B d₁))
    have hv' :=
      squareCenter_mem_of_band_mem B U hU d₁
        (RibbonBandGluing.bandAttach B d₁
          (attachmentZero B d₁)) hb
    change squareMap B (G.source e)
      PolygonalSurfaceComponents.squareCenter ∈ U at hv'
    rw [hsource] at hv'
    exact hv'

private theorem squareCenter_mem_of_reachable
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) {u v : G.Vertex}
    (hu :
      squareMap B u
        PolygonalSurfaceComponents.squareCenter ∈ U)
    (huv : G.Reachable u v) :
    squareMap B v
      PolygonalSurfaceComponents.squareCenter ∈ U := by
  induction huv with
  | refl => exact hu
  | tail _ hadj ih =>
      exact squareCenter_mem_of_adjacent B U hU ih hadj

private theorem cap_mem_of_squareCenter_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (hcenter :
      squareMap B (G.dartVertex (d : G.Dart))
        PolygonalSurfaceComponents.squareCenter ∈ U)
    (p : CapMetricGluing.FaceTriangle B f d) :
    capTriangleMap B f d p ∈ U := by
  let t := segmentZero B (d : G.Dart) 0
  have hb :=
    band_mem_of_squareCenter_mem B U hU (d : G.Dart)
      hcenter (bandLongBoundary B d t)
  have hc :
      capTriangleMap B f d (capBaseSegment B f d 0 t) ∈ U := by
    have heq :
        bandMap B (d : G.Dart).1
            (bandLongBoundary B d t) =
          capTriangleMap B f d
            (capBaseSegment B f d 0 t) := by
      exact band_cap_eq B f d t
    rw [← heq]
    exact hb
  exact
    (cap_mem_iff B U hU f d
      (capBaseSegment B f d 0 t) p).mp hc

private theorem squareCenter_mem_of_cap_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d)
    (hp : capTriangleMap B f d p ∈ U) :
    squareMap B (G.dartVertex (d : G.Dart))
      PolygonalSurfaceComponents.squareCenter ∈ U := by
  let t := segmentZero B (d : G.Dart) 0
  have hc :
      capTriangleMap B f d (capBaseSegment B f d 0 t) ∈ U :=
    (cap_mem_iff B U hU f d p
      (capBaseSegment B f d 0 t)).mp hp
  have hb :
      bandMap B (d : G.Dart).1
        (bandLongBoundary B d t) ∈ U := by
    have heq :
        bandMap B (d : G.Dart).1
            (bandLongBoundary B d t) =
          capTriangleMap B f d
            (capBaseSegment B f d 0 t) := by
      exact band_cap_eq B f d t
    rw [heq]
    exact hc
  exact
    squareCenter_mem_of_band_mem B U hU (d : G.Dart)
      (bandLongBoundary B d t) hb

private theorem isolatedCap_mem_of_squareCenter_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (v : RibbonCellComplex.IsolatedVertex G)
    (hcenter :
      squareMap B v
        PolygonalSurfaceComponents.squareCenter ∈ U)
    (p : RibbonBandGluing.UnitSquareCell) :
    isolatedCapMap B v p ∈ U := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hs :
      squareMap B v (squareSide 0 t) ∈ U :=
    (square_mem_iff B U hU v
      PolygonalSurfaceComponents.squareCenter
      (squareSide 0 t)).mp hcenter
  have hc :
      isolatedCapMap B v (oppositeSquareSide 0 t) ∈ U := by
    have heq :
        squareMap B v (squareSide 0 t) =
          isolatedCapMap B v
            (oppositeSquareSide 0 t) := by
      exact isolated_cap_eq B v 0 t
    rw [← heq]
    exact hs
  exact
    (isolatedCap_mem_iff B U hU v
      (oppositeSquareSide 0 t) p).mp hc

private theorem squareCenter_mem_of_isolatedCap_mem
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell)
    (hp : isolatedCapMap B v p ∈ U) :
    squareMap B v
      PolygonalSurfaceComponents.squareCenter ∈ U := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hc :
      isolatedCapMap B v (oppositeSquareSide 0 t) ∈ U :=
    (isolatedCap_mem_iff B U hU v p
      (oppositeSquareSide 0 t)).mp hp
  have hs : squareMap B v (squareSide 0 t) ∈ U := by
    have heq :
        squareMap B v (squareSide 0 t) =
          isolatedCapMap B v
            (oppositeSquareSide 0 t) := by
      exact isolated_cap_eq B v 0 t
    rw [heq]
    exact hc
  exact
    (square_mem_iff B U hU v (squareSide 0 t)
      PolygonalSurfaceComponents.squareCenter).mp hs

/-- If every pair of vertices is graph-reachable, the literal capped
polygonal quotient is connected. -/
theorem connectedSpace_of_reachable
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (hreachable : ∀ u v : G.Vertex, G.Reachable u v) :
    ConnectedSpace (PolygonalSurface B) := by
  rw [connectedSpace_iff_clopen]
  constructor
  · exact ⟨squareMap B (Classical.choice inferInstance)
      PolygonalSurfaceComponents.squareCenter⟩
  · intro U hU
    by_cases hUempty : U = ∅
    · exact Or.inl hUempty
    · right
      apply Set.eq_univ_of_forall
      have hUne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hUempty
      obtain ⟨x, hxU⟩ := hUne
      obtain hx | hx | hx | hx := exists_cell_preimage B x
      · obtain ⟨u, p, rfl⟩ := hx
        have hu :
            squareMap B u
              PolygonalSurfaceComponents.squareCenter ∈ U :=
          (square_mem_iff B U hU u p
            PolygonalSurfaceComponents.squareCenter).mp hxU
        intro y
        obtain hy | hy | hy | hy := exists_cell_preimage B y
        · obtain ⟨v, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable u v)
          exact
            (square_mem_iff B U hU v
              PolygonalSurfaceComponents.squareCenter q).mp hv
        · obtain ⟨e, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable u (G.source e))
          exact
            band_mem_of_squareCenter_mem B U hU
              (e, false) (by exact hv) q
        · obtain ⟨f, d, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable u (G.dartVertex (d : G.Dart)))
          exact cap_mem_of_squareCenter_mem B U hU f d hv q
        · obtain ⟨v, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable u v)
          exact isolatedCap_mem_of_squareCenter_mem B U hU v hv q
      · obtain ⟨e, p, rfl⟩ := hx
        have hu :=
          squareCenter_mem_of_band_mem B U hU (e, false) p hxU
        intro y
        obtain hy | hy | hy | hy := exists_cell_preimage B y
        · obtain ⟨v, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable (G.source e) v)
          exact
            (square_mem_iff B U hU v
              PolygonalSurfaceComponents.squareCenter q).mp hv
        · obtain ⟨e', q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable (G.source e) (G.source e'))
          exact band_mem_of_squareCenter_mem B U hU
            (e', false) (by exact hv) q
        · obtain ⟨f, d, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable (G.source e)
                (G.dartVertex (d : G.Dart)))
          exact cap_mem_of_squareCenter_mem B U hU f d hv q
        · obtain ⟨v, q, rfl⟩ := hy
          have hv :=
            squareCenter_mem_of_reachable B U hU hu
              (hreachable (G.source e) v)
          exact isolatedCap_mem_of_squareCenter_mem B U hU v hv q
      · obtain ⟨f, d, p, rfl⟩ := hx
        have hu :=
          squareCenter_mem_of_cap_mem B U hU f d p hxU
        intro y
        obtain hy | hy | hy | hy := exists_cell_preimage B y
        · obtain ⟨v, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable (G.dartVertex (d : G.Dart)) v)
          exact (square_mem_iff B U hU v
            PolygonalSurfaceComponents.squareCenter q).mp hv
        · obtain ⟨e, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable (G.dartVertex (d : G.Dart)) (G.source e))
          exact band_mem_of_squareCenter_mem B U hU
            (e, false) (by exact hv) q
        · obtain ⟨f', d', q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable (G.dartVertex (d : G.Dart))
              (G.dartVertex (d' : G.Dart)))
          exact cap_mem_of_squareCenter_mem B U hU f' d' hv q
        · obtain ⟨v, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable (G.dartVertex (d : G.Dart)) v)
          exact isolatedCap_mem_of_squareCenter_mem B U hU v hv q
      · obtain ⟨u, p, rfl⟩ := hx
        have hu :=
          squareCenter_mem_of_isolatedCap_mem B U hU u p hxU
        intro y
        obtain hy | hy | hy | hy := exists_cell_preimage B y
        · obtain ⟨v, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable u v)
          exact (square_mem_iff B U hU v
            PolygonalSurfaceComponents.squareCenter q).mp hv
        · obtain ⟨e, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable u (G.source e))
          exact band_mem_of_squareCenter_mem B U hU
            (e, false) (by exact hv) q
        · obtain ⟨f, d, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable u (G.dartVertex (d : G.Dart)))
          exact cap_mem_of_squareCenter_mem B U hU f d hv q
        · obtain ⟨v, q, rfl⟩ := hy
          have hv := squareCenter_mem_of_reachable B U hU hu
            (hreachable u v)
          exact isolatedCap_mem_of_squareCenter_mem B U hU v hv q

/-- Every quotient point is clopen-equivalent to the center of a vertex
square carrying the same rotation-system component label. -/
private theorem exists_squareCenter_anchor
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) (x : PolygonalSurface B) :
    ∃ v : G.Vertex,
      PolygonalSurfaceComponents.componentMap B x =
        B.rotationSystem.componentOf v ∧
      (x ∈ U ↔
        squareMap B v
          PolygonalSurfaceComponents.squareCenter ∈ U) := by
  obtain hx | hx | hx | hx := exists_cell_preimage B x
  · obtain ⟨v, p, rfl⟩ := hx
    exact ⟨v, rfl,
      square_mem_iff B U hU v p
        PolygonalSurfaceComponents.squareCenter⟩
  · obtain ⟨e, p, rfl⟩ := hx
    refine ⟨G.source e, rfl, ?_⟩
    constructor
    · exact squareCenter_mem_of_band_mem B U hU (e, false) p
    · intro h
      exact band_mem_of_squareCenter_mem B U hU
        (e, false) h p
  · obtain ⟨f, d, p, rfl⟩ := hx
    refine ⟨G.dartVertex (d : G.Dart), rfl, ?_⟩
    constructor
    · exact squareCenter_mem_of_cap_mem B U hU f d p
    · intro h
      exact cap_mem_of_squareCenter_mem B U hU f d h p
  · obtain ⟨v, p, rfl⟩ := hx
    refine ⟨v, rfl, ?_⟩
    constructor
    · exact squareCenter_mem_of_isolatedCap_mem B U hU v p
    · intro h
      exact isolatedCap_mem_of_squareCenter_mem B U hU v h p

/-- A clopen set is constant on each fiber of the finite component map. -/
theorem clopen_mem_iff_of_component_eq
    (B : RibbonBlueprint G) (U : Set (PolygonalSurface B))
    (hU : IsClopen U) {x y : PolygonalSurface B}
    (hxy :
      PolygonalSurfaceComponents.componentMap B x =
        PolygonalSurfaceComponents.componentMap B y) :
    x ∈ U ↔ y ∈ U := by
  obtain ⟨u, huComponent, hu⟩ :=
    exists_squareCenter_anchor B U hU x
  obtain ⟨v, hvComponent, hv⟩ :=
    exists_squareCenter_anchor B U hU y
  have huvComponent :
      B.rotationSystem.componentOf u =
        B.rotationSystem.componentOf v :=
    huComponent.symm.trans (hxy.trans hvComponent)
  have huv : G.Reachable u v :=
    B.rotationSystem.component_complete u v huvComponent
  have hvu : G.Reachable v u :=
    B.rotationSystem.component_complete v u huvComponent.symm
  have hcenters :
      squareMap B u PolygonalSurfaceComponents.squareCenter ∈ U ↔
        squareMap B v PolygonalSurfaceComponents.squareCenter ∈ U := by
    constructor
    · intro h
      exact squareCenter_mem_of_reachable B U hU h huv
    · intro h
      exact squareCenter_mem_of_reachable B U hU h hvu
  exact hu.trans (hcenters.trans hv.symm)

/-- Each finite component fiber is connected, even when the full graph is
disconnected. -/
theorem connectedSpace_componentSurface
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ConnectedSpace
      (PolygonalSurfaceComponents.ComponentSurface B c) := by
  rw [connectedSpace_iff_clopen]
  constructor
  · obtain ⟨x, hx⟩ :=
      PolygonalSurfaceComponents.componentMap_surjective B c
    exact ⟨⟨x, hx⟩⟩
  · intro U hU
    by_cases hUempty : U = ∅
    · exact Or.inl hUempty
    · right
      apply Set.eq_univ_of_forall
      obtain ⟨a, ha⟩ : U.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hUempty
      let V : Set (PolygonalSurface B) :=
        Subtype.val '' U
      have hFiber :=
        PolygonalSurfaceComponents.isClopen_componentFiber B c
      have hopen :
          Topology.IsOpenEmbedding
            (Subtype.val :
              PolygonalSurfaceComponents.ComponentSurface B c →
                PolygonalSurface B) :=
        hFiber.isOpen.isOpenEmbedding_subtypeVal
      have hclosed :
          Topology.IsClosedEmbedding
            (Subtype.val :
              PolygonalSurfaceComponents.ComponentSurface B c →
                PolygonalSurface B) :=
        hFiber.isClosed.isClosedEmbedding_subtypeVal
      have hV : IsClopen V := by
        constructor
        · exact hclosed.isClosedMap U hU.isClosed
        · exact hopen.isOpenMap U hU.isOpen
      intro b
      have hab :
          PolygonalSurfaceComponents.componentMap B a.1 =
            PolygonalSurfaceComponents.componentMap B b.1 :=
        a.2.trans b.2.symm
      have haV : a.1 ∈ V := ⟨a, ha, rfl⟩
      have hbV :=
        (clopen_mem_iff_of_component_eq B V hV hab).mp haV
      obtain ⟨b', hb'U, hb'eq⟩ := hbV
      have hbb' : b = b' := Subtype.ext hb'eq.symm
      simpa only [hbb'] using hb'U

noncomputable instance componentSurfaceConnectedSpace
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ConnectedSpace
      (PolygonalSurfaceComponents.ComponentSurface B c) :=
  connectedSpace_componentSurface B c

end PolygonalSurfaceConnected
end SdpBounds
