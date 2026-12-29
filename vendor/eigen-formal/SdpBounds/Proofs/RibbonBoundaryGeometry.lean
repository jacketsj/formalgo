import SdpBounds.Proofs.RibbonPlacement
import SdpBounds.Proofs.RibbonCellComplex
import SdpBounds.Proofs.IsoscelesCapTriangle

/-!
# Metric boundary data for the capped ribbon

The boundary successor of a dart is
`rotation⁻¹ (reverseDart d)`. After the unit-long side of its edge band, the
boundary reaches the start of the reversed-dart interval. It then follows
the terminal vertex-square perimeter clockwise to the end of the successor
interval. This file records the corresponding nonnegative length and
chooses an explicit radius for every polygonal cap.

Using the whole face perimeter plus one as the common leg length is
deliberately wasteful, but makes every isosceles-triangle inequality strict
without a maximum construction or a hidden choice.
-/

open scoped BigOperators

namespace SdpBounds
namespace RibbonBoundaryGeometry

open Multigraph
open FaceCycles
open RibbonPlacement

variable {G : Multigraph}

/-- Start of the interval reached after crossing the edge of `d`. -/
noncomputable def incomingStart
    (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  intervalStart B (G.reverseDart d)

/-- End of the next interval in the oriented boundary traversal. -/
noncomputable def successorEnd
    (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  intervalStart B (facePerm B.rotationSystem d) +
    B.dartWidth (facePerm B.rotationSystem d)

/-- Length of the clockwise square-boundary arc. If the successor end lies
to the left of the incoming start, this is the direct bottom-side gap.
Otherwise the path wraps clockwise around the other three sides of the
unit square; the square perimeter is four. -/
noncomputable def squareArcLength
    (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  if successorEnd B d ≤ incomingStart B d then
    incomingStart B d - successorEnd B d
  else
    4 - successorEnd B d + incomingStart B d

/-- One face-boundary step consists of a long side of a unit-length band
and the following square-boundary arc. -/
noncomputable def faceStepLength
    (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  1 + squareArcLength B d

theorem incomingStart_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) :
    0 ≤ incomingStart B d :=
  intervalStart_nonneg B (G.reverseDart d)

theorem incomingStart_le_one
    (B : RibbonBlueprint G) (d : G.Dart) :
    incomingStart B d ≤ 1 := by
  have hend := interval_end_le_one B (G.reverseDart d)
  have hw := B.width_pos (G.reverseDart d).1
  unfold incomingStart
  unfold RibbonBlueprint.dartWidth at hend
  linarith

theorem successorEnd_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) :
    0 ≤ successorEnd B d := by
  exact add_nonneg
    (intervalStart_nonneg B (facePerm B.rotationSystem d))
    (B.width_pos (facePerm B.rotationSystem d).1).le

theorem successorEnd_le_one
    (B : RibbonBlueprint G) (d : G.Dart) :
    successorEnd B d ≤ 1 :=
  interval_end_le_one B (facePerm B.rotationSystem d)

/-- Boundary-arc lengths are nonnegative, including at the cyclic wrap. -/
theorem squareArcLength_nonneg
    (B : RibbonBlueprint G) (d : G.Dart) :
    0 ≤ squareArcLength B d := by
  unfold squareArcLength
  split_ifs with h
  · linarith
  · have hend := successorEnd_le_one B d
    have hstart := incomingStart_nonneg B d
    linarith

/-- Every cap side has positive length because it contains a unit band
side. -/
theorem faceStepLength_pos
    (B : RibbonBlueprint G) (d : G.Dart) :
    0 < faceStepLength B d := by
  unfold faceStepLength
  linarith [squareArcLength_nonneg B d]

/-- Total length of the polygonal boundary belonging to a face orbit. -/
noncomputable def facePerimeter
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face) : ℝ :=
  ∑ d : RibbonCellComplex.FaceDart B.rotationSystem f,
    faceStepLength B d

theorem facePerimeter_nonneg
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face) :
    0 ≤ facePerimeter B f := by
  unfold facePerimeter
  exact Finset.sum_nonneg fun d _ =>
    (faceStepLength_pos B d).le

/-- A completely explicit common leg length for the isosceles triangles
forming the cap. -/
noncomputable def capRadius
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face) : ℝ :=
  facePerimeter B f + 1

theorem capRadius_pos
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face) :
    0 < capRadius B f := by
  unfold capRadius
  linarith [facePerimeter_nonneg B f]

theorem faceStepLength_le_facePerimeter
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    faceStepLength B d ≤ facePerimeter B f := by
  classical
  unfold facePerimeter
  exact Finset.single_le_sum
    (f := fun x : RibbonCellComplex.FaceDart
      B.rotationSystem f => faceStepLength B x)
    (fun x _ => (faceStepLength_pos B x).le)
    (Finset.mem_univ d)

/-- The strict nondegenerate triangle inequality used for the cap triangle
with sides `(R,R,s)`. -/
theorem faceStepLength_lt_two_capRadius
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    faceStepLength B d < 2 * capRadius B f := by
  have hside := faceStepLength_le_facePerimeter B f d
  have hper := facePerimeter_nonneg B f
  unfold capRadius
  linarith

/-- All three strict triangle inequalities for the cap triangle, stated in
the form consumed by Euclidean triangle constructors. -/
theorem capTriangle_inequalities
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    faceStepLength B d < capRadius B f + capRadius B f ∧
      capRadius B f < capRadius B f + faceStepLength B d ∧
      capRadius B f < faceStepLength B d + capRadius B f := by
  refine ⟨by
    simpa [two_mul] using faceStepLength_lt_two_capRadius B f d,
    ?_, ?_⟩
  · linarith [faceStepLength_pos B d]
  · linarith [faceStepLength_pos B d]

/-- The explicit coordinate triangle attached to a face step has precisely
the requested base and common-leg squared lengths, and is nondegenerate. -/
theorem capTriangle_metric_spec
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    let s := faceStepLength B d
    let R := capRadius B f
    IsoscelesCapTriangle.sqLength
          (IsoscelesCapTriangle.leftBase s)
          (IsoscelesCapTriangle.rightBase s) = s ^ 2 ∧
      IsoscelesCapTriangle.sqLength
          (IsoscelesCapTriangle.leftBase s)
          (IsoscelesCapTriangle.apex R s) = R ^ 2 ∧
      IsoscelesCapTriangle.sqLength
          (IsoscelesCapTriangle.rightBase s)
          (IsoscelesCapTriangle.apex R s) = R ^ 2 ∧
      IsoscelesCapTriangle.leftBase s ≠
          IsoscelesCapTriangle.rightBase s ∧
      IsoscelesCapTriangle.leftBase s ≠
          IsoscelesCapTriangle.apex R s ∧
      IsoscelesCapTriangle.rightBase s ≠
          IsoscelesCapTriangle.apex R s := by
  dsimp only
  have hR := capRadius_pos B f
  have hs := faceStepLength_pos B d
  have htri := faceStepLength_lt_two_capRadius B f d
  refine ⟨IsoscelesCapTriangle.sqLength_base _, ?_, ?_, ?_⟩
  · exact IsoscelesCapTriangle.sqLength_left_apex hR hs.le htri
  · exact IsoscelesCapTriangle.sqLength_right_apex hR hs.le htri
  · exact IsoscelesCapTriangle.pairwise_ne hR hs htri

end RibbonBoundaryGeometry
end SdpBounds
