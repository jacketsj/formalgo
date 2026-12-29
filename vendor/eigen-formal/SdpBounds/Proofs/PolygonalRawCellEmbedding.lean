import SdpBounds.Proofs.PolygonalRawConvexity
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Euclidean embedding of one labelled raw polygon

Restricting the ordinary coordinate to one labelled closed polygon is a
closed embedding.  Consequently every raw-open neighborhood of a point
contains all same-cell points in a sufficiently small Euclidean coordinate
ball.
-/

namespace SdpBounds
namespace PolygonalRawCellEmbedding

open scoped Topology

open PolygonalEndpointGeometry
open PolygonalEndpointSectorSupport
open PolygonalSurfaceQuotient
open Topology

variable {G : Multigraph}

abbrev SameCellPoint
    (B : RibbonBlueprint G) (x : RawCell B) :=
  {y : RawCell B // y ∈ sameRawCell B x}

noncomputable instance sameCellPointCompactSpace
    (B : RibbonBlueprint G) (x : RawCell B) :
    CompactSpace (SameCellPoint B x) :=
  isCompact_iff_compactSpace.mp
    (isClosed_sameRawCell B x).isCompact

noncomputable def sameCellCoord
    (B : RibbonBlueprint G) (x : RawCell B) :
    SameCellPoint B x → ℂ :=
  fun y => rawCoord B y.1

theorem continuous_sameCellCoord
    (B : RibbonBlueprint G) (x : RawCell B) :
    Continuous (sameCellCoord B x) :=
  (continuous_rawCoord B).comp continuous_subtype_val

theorem injective_sameCellCoord
    (B : RibbonBlueprint G) (x : RawCell B) :
    Function.Injective (sameCellCoord B x) := by
  intro y z hyz
  apply Subtype.ext
  apply rawCoord_injective_of_rawCellIndex_eq B
  · exact y.property.trans z.property.symm
  · exact hyz

theorem isClosedEmbedding_sameCellCoord
    (B : RibbonBlueprint G) (x : RawCell B) :
    IsClosedEmbedding (sameCellCoord B x) :=
  (continuous_sameCellCoord B x).isClosedEmbedding
    (injective_sameCellCoord B x)

/-- A raw-open neighborhood contains a small coordinate ball relative to
the same labelled polygon. -/
theorem exists_coordBall_subset
    (B : RibbonBlueprint G)
    (x : RawCell B) (O : Set (RawCell B))
    (hO : IsOpen O) (hx : x ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y : RawCell B,
        rawCellIndex B y = rawCellIndex B x →
        dist (rawCoord B y) (rawCoord B x) < ε →
        y ∈ O := by
  let e :=
    (isClosedEmbedding_sameCellCoord B x).toIsEmbedding
  let xS : SameCellPoint B x := ⟨x, rfl⟩
  let U : Set (SameCellPoint B x) :=
    Subtype.val ⁻¹' O
  have hUopen : IsOpen U :=
    hO.preimage continuous_subtype_val
  have hxU : xS ∈ U := hx
  have hUnhds : U ∈ 𝓝 xS :=
    hUopen.mem_nhds hxU
  have hevent :
      e.toHomeomorph.symm ⁻¹' U ∈
        𝓝 (e.toHomeomorph xS) :=
    e.toHomeomorph.symm.continuous.continuousAt.eventually
      (by simpa using hUnhds)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp hevent
  refine ⟨ε, hε, ?_⟩
  intro y hycell hydist
  let yS : SameCellPoint B x := ⟨y, hycell⟩
  let yr : Set.range (sameCellCoord B x) :=
    ⟨sameCellCoord B x yS, ⟨yS, rfl⟩⟩
  have hyr :
      yr ∈ Metric.ball (e.toHomeomorph xS) ε := by
    change
      dist (rawCoord B y) (rawCoord B x) < ε
    exact hydist
  have hpre := hball hyr
  change e.toHomeomorph.symm yr ∈ U at hpre
  rw [show yr = e.toHomeomorph yS by rfl,
    e.toHomeomorph.symm_apply_apply] at hpre
  exact hpre

end PolygonalRawCellEmbedding
end SdpBounds
