import SdpBounds.Proofs.PolygonalEndpointCapRays
import SdpBounds.Proofs.PolygonalEndpointIsolatedRays

/-!
# The two endpoint rays of a non-isolated vertex square

The dart intervals on the bottom edge of a vertex square are consecutive.
Consequently every non-wrapping face step has zero square-boundary length,
whereas the unique wrapping face step runs around the unoccupied part of
the square boundary.  This file makes that endpoint bookkeeping explicit
and proves that every corner in a non-isolated vertex square has precisely
two incident side flags.
-/

namespace SdpBounds
namespace PolygonalEndpointSquareRays

open Multigraph
open PolygonalSurfaceQuotient
open PolygonalGlueClosed
open PolygonalEndpointCombinatorics
open PolygonalEndpointLink
open RibbonBoundarySegments
open RibbonBoundaryGeometry
open RibbonCellComplex

variable {G : Multigraph}

private def rawCellKind (B : RibbonBlueprint G) :
    RawCell B → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

private def rawSquareVertex (B : RibbonBlueprint G) :
    RawCell B → Option G.Vertex
  | Sum.inl p => some p.1
  | _ => none

private noncomputable def rawSquareCoordX
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inl p => p.2.1.1
  | _ => 0

private noncomputable def rawSquareCoordY
    (B : RibbonBlueprint G) :
    RawCell B → ℝ
  | Sum.inl p => p.2.1.2
  | _ => 0

/-- The square-side occurrence of a band attachment endpoint. -/
def squareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inl d, false, terminal)

@[simp]
theorem rawPoint_squareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rawPoint B (squareAttachFlag B d terminal) =
      rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d
          (glueEndpointParam B (Sum.inl d) terminal)) :=
  rfl

/-- The square-side occurrence of a positive cap-boundary segment. -/
def squareCapFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    EndpointFlag B :=
  (Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), false, terminal)

@[simp]
theorem rawPoint_squareCapFlag
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    rawPoint B (squareCapFlag B f d i terminal) =
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i
          (PolygonalEndpointIncidence.segmentEndpointParam
            B d i terminal)) := by
  rfl

/-! ## Consecutiveness of the bottom intervals -/

/-- In the non-wrapping case the nominal bottom gap has length zero,
because the two darts are consecutive in the chosen cyclic list. -/
theorem segmentLength_one_eq_zero_of_nonwrap
    (B : RibbonBlueprint G) (d : G.Dart)
    (h :
      successorEnd B d ≤ incomingStart B d) :
    segmentLength B d 1 = 0 := by
  let q := G.reverseDart d
  let s := FaceCycles.facePerm B.rotationSystem d
  let v := G.dartVertex q
  have hidx :=
    PolygonalGlueIncidence.squareArc_nonwrap_index B d h
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 ∧
      _ at hidx
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v := by
    exact RibbonCellComplex.dartVertex_facePerm
      B.rotationSystem d
  have hconsecutive :=
    RibbonPlacement.interval_end_eq_start_of_idxOf_succ B
      hsv hqv hidx.1
  change
    RibbonPlacement.intervalStart B s + B.dartWidth s =
      RibbonPlacement.intervalStart B q at hconsecutive
  simp only [segmentLength, show (1 : Fin 6) ≠ 0 by decide,
    if_false, h, if_pos]
  change incomingStart B d - successorEnd B d = 0
  exact sub_eq_zero.mpr hconsecutive.symm

/-- At the unique cyclic wrap, the incoming interval starts at coordinate
zero, so the first nominal square piece again has length zero. -/
theorem incomingStart_eq_zero_of_wrap
    (B : RibbonBlueprint G) (d : G.Dart)
    (h :
      ¬ successorEnd B d ≤ incomingStart B d) :
    incomingStart B d = 0 := by
  let q := G.reverseDart d
  let v := G.dartVertex q
  have hidx :=
    PolygonalGlueIncidence.squareArc_wrap_index B d h
  change
    (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 ∧
      _ at hidx
  exact
    RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
      B (d := q) rfl hidx.1

/-- Segment `1` is never a positive square-cap gluing interval. -/
theorem segmentLength_one_not_pos
    (B : RibbonBlueprint G) (d : G.Dart) :
    ¬ 0 < segmentLength B d 1 := by
  intro hpos
  by_cases h :
      successorEnd B d ≤ incomingStart B d
  · rw [segmentLength_one_eq_zero_of_nonwrap B d h] at hpos
    linarith
  · have hzero := incomingStart_eq_zero_of_wrap B d h
    have h' : ¬ successorEnd B d ≤ 0 := by
      simpa [hzero] using h
    simp [segmentLength, hzero, h'] at hpos

/-- A positive square segment is one of the four actual outer-boundary
pieces `2,3,4,5`. -/
theorem positiveSquareSegment_cases
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    (i : PositiveSquareSegment B f d) :
    (i : Fin 6) = 2 ∨ (i : Fin 6) = 3 ∨
      (i : Fin 6) = 4 ∨ (i : Fin 6) = 5 := by
  rcases i with ⟨i, hi, hpos⟩
  fin_cases i
  · exact False.elim (hi rfl)
  · exact False.elim (segmentLength_one_not_pos B d hpos)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Every positive square segment belongs to the cyclic wrapping face
step. -/
theorem positiveSquareSegment_wrap
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    {d : FaceDart B.rotationSystem f}
    (i : PositiveSquareSegment B f d) :
    ¬ successorEnd B d ≤ incomingStart B d := by
  intro h
  rcases i with ⟨i, hi, hpos⟩
  fin_cases i
  · exact hi rfl
  · exact segmentLength_one_not_pos B d hpos
  all_goals simp [segmentLength, h, Fin.ext_iff] at hpos

/-- Two wrapping face steps whose square arcs lie on the same vertex
square are the same dart. -/
theorem dart_eq_of_wrap_of_same_square
    (B : RibbonBlueprint G)
    {d k : G.Dart}
    (hd : ¬ successorEnd B d ≤ incomingStart B d)
    (hk : ¬ successorEnd B k ≤ incomingStart B k)
    (hv :
      G.dartVertex (FaceCycles.facePerm B.rotationSystem d) =
        G.dartVertex (FaceCycles.facePerm B.rotationSystem k)) :
    d = k := by
  let q := G.reverseDart d
  let r := G.reverseDart k
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hrv : G.dartVertex r = v := by
    calc
      G.dartVertex r =
          G.dartVertex
            (FaceCycles.facePerm B.rotationSystem k) :=
        RibbonCellComplex.dartVertex_facePerm
          B.rotationSystem k |>.symm
      _ = G.dartVertex
            (FaceCycles.facePerm B.rotationSystem d) := hv.symm
      _ = G.dartVertex q :=
        RibbonCellComplex.dartVertex_facePerm B.rotationSystem d
      _ = v := rfl
  have hdidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 := by
    simpa [q, v] using
      (PolygonalGlueIncidence.squareArc_wrap_index B d hd).1
  have hkidx0 :
      (RotationCycles.cyclicDarts B.rotationSystem
        (G.dartVertex r)).idxOf r = 0 := by
    simpa [r] using
      (PolygonalGlueIncidence.squareArc_wrap_index B k hk).1
  have hkidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf r = 0 := by
    rw [← hrv]
    exact hkidx0
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q =
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf r := by
    omega
  have hqr : q = r := (List.idxOf_inj hqmem).mp hidx
  apply G.reverseDart.injective
  exact hqr

/-! ## The explicit outer-boundary chain -/

/-- The left side is positive on a wrapping square step. -/
def segmentTwo
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    PositiveSquareSegment B f d :=
  ⟨2, by decide, by simp [segmentLength, hwrap]⟩

/-- The top side is positive on a wrapping square step. -/
def segmentThree
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    PositiveSquareSegment B f d :=
  ⟨3, by decide, by simp [segmentLength, hwrap]⟩

/-- The right side is positive on a wrapping square step. -/
def segmentFour
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    PositiveSquareSegment B f d :=
  ⟨4, by decide, by simp [segmentLength, hwrap]⟩

/-- The first endpoint of the left outer side is the first attachment
endpoint on the bottom edge. -/
theorem rawPoint_segmentTwo_start
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    rawPoint B
        (squareAttachFlag B (G.reverseDart (d : G.Dart)) false) =
    rawPoint B
        (squareCapFlag B f d (segmentTwo B d hwrap) false) := by
  have hzero := incomingStart_eq_zero_of_wrap B d hwrap
  rw [rawPoint_squareAttachFlag, rawPoint_squareCapFlag]
  rw [RibbonCellComplex.dartVertex_facePerm]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext
  · simp [RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, squareBoundary,
      squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      glueEndpointParam, glueLength,
      segmentTwo, segmentLength, hwrap]
    exact hzero
  · simp [squareAttachFlag, squareCapFlag, rawPoint, glueSide,
      glueLeft, glueEndpointParam, glueLength,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      squareBoundary, squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentTwo, segmentLength, hwrap, hzero,
      RibbonBoundaryGeometry.incomingStart]

/-- Consecutive positive outer sides share their displayed endpoints. -/
theorem rawPoint_segmentTwo_end_eq_three_start
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    rawPoint B
        (squareCapFlag B f d (segmentTwo B d hwrap) true) =
    rawPoint B
        (squareCapFlag B f d (segmentThree B d hwrap) false) := by
  rw [rawPoint_squareCapFlag, rawPoint_squareCapFlag]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareCapFlag, rawPoint, glueSide, glueLeft,
      glueEndpointParam, glueLength, squareBoundary,
      squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentTwo, segmentThree, segmentLength, hwrap]

/-- Consecutive positive outer sides share their displayed endpoints. -/
theorem rawPoint_segmentThree_end_eq_four_start
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d) :
    rawPoint B
        (squareCapFlag B f d (segmentThree B d hwrap) true) =
    rawPoint B
        (squareCapFlag B f d (segmentFour B d hwrap) false) := by
  rw [rawPoint_squareCapFlag, rawPoint_squareCapFlag]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareCapFlag, rawPoint, glueSide, glueLeft,
      glueEndpointParam, glueLength, squareBoundary,
      squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentThree, segmentFour, segmentLength, hwrap]

/-- If the final bottom-side segment is positive, it starts where the
right outer side ends. -/
theorem rawPoint_segmentFour_end_eq_five_start
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d)
    (hfive : 0 < segmentLength B d 5) :
    rawPoint B
        (squareCapFlag B f d (segmentFour B d hwrap) true) =
      rawPoint B
        (squareCapFlag B f d
          ⟨5, by decide, hfive⟩ false) := by
  rw [rawPoint_squareCapFlag, rawPoint_squareCapFlag]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareCapFlag, rawPoint, glueSide, glueLeft,
      glueEndpointParam, glueLength, squareBoundary,
      squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentFour, segmentLength, hwrap]

/-- The final positive bottom-side piece ends at the terminal endpoint of
the last attachment interval. -/
theorem rawPoint_segmentFive_end
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d)
    (hfive : 0 < segmentLength B d 5) :
    rawPoint B
        (squareCapFlag B f d
          ⟨5, by decide, hfive⟩ true) =
    rawPoint B
        (squareAttachFlag B
          (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true) := by
  have hlen :
      segmentLength B d 5 = 1 - successorEnd B d := by
    simp [segmentLength, hwrap]
  have henddef :
      successorEnd B d =
        RibbonPlacement.intervalStart B
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) +
          B.dartWidth
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) :=
    rfl
  have hendraw :
      RibbonPlacement.intervalStart B
          (B.rotationSystem.rotation.symm
            (G.reverseDart (d : G.Dart))) +
        B.dartWidth
          (B.rotationSystem.rotation.symm
            (G.reverseDart (d : G.Dart))) =
        successorEnd B d :=
    rfl
  rw [rawPoint_squareCapFlag, rawPoint_squareAttachFlag]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareCapFlag, squareAttachFlag, rawPoint, glueSide,
      glueLeft, glueEndpointParam, glueLength,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      squareBoundary, squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      hwrap] <;>
    linarith [hlen, henddef, hendraw]

/-- If the final bottom-side segment vanishes, the right outer side itself
ends at the last attachment endpoint. -/
theorem rawPoint_segmentFour_end_of_five_zero
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (hwrap : ¬ successorEnd B d ≤ incomingStart B d)
    (hfive : ¬ 0 < segmentLength B d 5) :
    rawPoint B
        (squareCapFlag B f d (segmentFour B d hwrap) true) =
      rawPoint B
        (squareAttachFlag B
          (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true) := by
  have hend : successorEnd B d = 1 := by
    have hle := successorEnd_le_one B d
    have hnonneg := segmentLength_nonneg B d 5
    simp [segmentLength, hwrap] at hfive hnonneg
    linarith
  have hfour : segmentLength B d 4 = 1 := by
    simp [segmentLength, hwrap]
  have henddef :
      successorEnd B d =
        RibbonPlacement.intervalStart B
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) +
          B.dartWidth
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) :=
    rfl
  have hendraw :
      RibbonPlacement.intervalStart B
          (B.rotationSystem.rotation.symm
            (G.reverseDart (d : G.Dart))) +
        B.dartWidth
          (B.rotationSystem.rotation.symm
            (G.reverseDart (d : G.Dart))) =
        successorEnd B d :=
    rfl
  rw [rawPoint_squareCapFlag, rawPoint_squareAttachFlag]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext <;>
    simp [squareCapFlag, squareAttachFlag, rawPoint, glueSide,
      glueLeft, glueEndpointParam, glueLength,
      RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
      squareBoundary, squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentFour, hwrap] <;>
    linarith [hfour, hend, henddef, hendraw]

/-! ## Exhaustiveness of outer-side endpoint coincidences -/

/-- Adjacency of endpoint labels among the positive outer sides.  The only
such pairs are `2.end--3.start`, `3.end--4.start`, and, when present,
`4.end--5.start`. -/
def CapEndpointAdjacent
    (i : Fin 6) (terminal : Bool)
    (j : Fin 6) (otherTerminal : Bool) : Prop :=
  (i = 2 ∧ terminal = true ∧ j = 3 ∧ otherTerminal = false) ∨
  (i = 3 ∧ terminal = false ∧ j = 2 ∧ otherTerminal = true) ∨
  (i = 3 ∧ terminal = true ∧ j = 4 ∧ otherTerminal = false) ∨
  (i = 4 ∧ terminal = false ∧ j = 3 ∧ otherTerminal = true) ∨
  (i = 4 ∧ terminal = true ∧ j = 5 ∧ otherTerminal = false) ∨
  (i = 5 ∧ terminal = false ∧ j = 4 ∧ otherTerminal = true)

set_option maxHeartbeats 800000 in
/-- Equality of two square-cap endpoint occurrences is exhausted by literal
equality and the three consecutive-side corners. -/
theorem squareCapFlag_eq_or_adjacent
    (B : RibbonBlueprint G)
    {f f' : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (k : FaceDart B.rotationSystem f')
    (i : PositiveSquareSegment B f d)
    (j : PositiveSquareSegment B f' k)
    (terminal otherTerminal : Bool)
    (hraw :
      rawPoint B (squareCapFlag B f' k j otherTerminal) =
        rawPoint B (squareCapFlag B f d i terminal)) :
    squareCapFlag B f' k j otherTerminal =
        squareCapFlag B f d i terminal ∨
      (CapEndpointAdjacent i terminal j otherTerminal ∧
        (k : G.Dart) = (d : G.Dart)) := by
  have hv := congrArg (rawSquareVertex B) hraw
  simp only [rawPoint_squareCapFlag, rawSquareVertex, rawSquare,
    Option.some.injEq] at hv
  have hdwrap := positiveSquareSegment_wrap B i
  have hkwrap := positiveSquareSegment_wrap B j
  have hdk : (d : G.Dart) = (k : G.Dart) :=
    dart_eq_of_wrap_of_same_square B hdwrap hkwrap hv.symm
  have hff' : f = f' := by
    calc
      f = B.rotationSystem.faceOf (d : G.Dart) := d.property.symm
      _ = B.rotationSystem.faceOf (k : G.Dart) := congrArg _ hdk
      _ = f' := k.property
  subst f'
  have hdk' : d = k := Subtype.ext hdk
  subst k
  have hx := congrArg (rawSquareCoordX B) hraw
  have hy := congrArg (rawSquareCoordY B) hraw
  have hsuccpos : 0 < successorEnd B d := by
    exact add_pos_of_nonneg_of_pos
      (RibbonPlacement.intervalStart_nonneg B
        (FaceCycles.facePerm B.rotationSystem (d : G.Dart)))
      (B.width_pos
        (FaceCycles.facePerm B.rotationSystem (d : G.Dart)).1)
  have hinzero := incomingStart_eq_zero_of_wrap B d hdwrap
  have hsuccnot : ¬ successorEnd B d ≤ 0 :=
    not_le.mpr hsuccpos
  simp only [rawPoint_squareCapFlag, rawSquareCoordX,
    rawSquareCoordY, rawSquare, squareBoundary] at hx hy
  rcases i with ⟨i, hi0, hipos⟩
  rcases j with ⟨j, hj0, hjpos⟩
  fin_cases i <;> fin_cases j <;>
    cases terminal <;> cases otherTerminal
  all_goals
    simp [CapEndpointAdjacent, squareCapFlag,
      squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      segmentLength, hdwrap] at hx hy ⊢
  all_goals
    simp [segmentLength, hdwrap, hinzero, hsuccnot] at hipos hjpos
  all_goals try { exact False.elim (hi0 rfl) }
  all_goals try { exact False.elim (hj0 rfl) }
  all_goals try {
    exact False.elim
      (segmentLength_one_not_pos B d hipos)
  }
  all_goals try {
    exact False.elim
      (segmentLength_one_not_pos B d hjpos)
  }
  all_goals try { left; rfl }
  all_goals try { right; constructor <;> aesop }
  all_goals
    exfalso
    linarith [hsuccpos]

private theorem dart_eq_of_intervalStart_eq_zero
    (B : RibbonBlueprint G)
    {v : G.Vertex} {q k : G.Dart}
    (hqv : G.dartVertex q = v)
    (hkv : G.dartVertex k = v)
    (hqzero :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0)
    (hkstart : RibbonPlacement.intervalStart B k = 0) :
    k = q := by
  have hqmem :
      q ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v q).mpr hqv
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hkv
  by_contra hkq
  have hkidxne :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≠ 0 := by
    intro hkzero
    have hidx :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k =
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q := by
      omega
    exact hkq ((List.idxOf_inj hkmem).mp hidx)
  have hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q <
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k := by
    omega
  have hsep :=
    RibbonPlacement.interval_end_le_start_of_idxOf_lt B
      hqv hkv hidx
  rw [hkstart] at hsep
  have hqw : 0 < B.dartWidth q := by
    simpa [RibbonBlueprint.dartWidth] using B.width_pos q.1
  linarith [hqw, RibbonPlacement.intervalStart_nonneg B q]

private theorem dart_eq_of_intervalEnd_eq_last
    (B : RibbonBlueprint G)
    {v : G.Vertex} {s k : G.Dart}
    (hsv : G.dartVertex s = v)
    (hkv : G.dartVertex k = v)
    (hslast :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length)
    (hkend :
      RibbonPlacement.intervalStart B k + B.dartWidth k =
        RibbonPlacement.intervalStart B s + B.dartWidth s) :
    k = s := by
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hkv
  by_contra hks
  have hidxne :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≠
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
    intro hidx
    exact hks ((List.idxOf_inj hkmem).mp hidx)
  have hklt :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
        (RotationCycles.cyclicDarts B.rotationSystem v).length :=
    List.idxOf_lt_length_of_mem hkmem
  have hidx :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
    omega
  have hsep :=
    RibbonPlacement.interval_end_le_start_of_idxOf_lt B
      hkv hsv hidx
  have hsw : 0 < B.dartWidth s := by
    simpa [RibbonBlueprint.dartWidth] using B.width_pos s.1
  linarith [hsw]

private theorem intervalStart_lt_lastEnd
    (B : RibbonBlueprint G)
    {v : G.Vertex} {s k : G.Dart}
    (hsv : G.dartVertex s = v)
    (hkv : G.dartVertex k = v)
    (hslast :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length) :
    RibbonPlacement.intervalStart B k <
      RibbonPlacement.intervalStart B s + B.dartWidth s := by
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hkv
  by_cases hks : k = s
  · subst k
    have hsw : 0 < B.dartWidth s := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos s.1
    linarith [hsw]
  · have hidxne :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≠
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      intro hidx
      exact hks ((List.idxOf_inj hkmem).mp hidx)
    have hklt :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
          (RotationCycles.cyclicDarts B.rotationSystem v).length :=
      List.idxOf_lt_length_of_mem hkmem
    have hidx :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      omega
    have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hkv hsv hidx
    have hkw : 0 < B.dartWidth k := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos k.1
    have hsw : 0 < B.dartWidth s := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos s.1
    linarith [hkw, hsw]

private theorem intervalEnd_le_lastEnd
    (B : RibbonBlueprint G)
    {v : G.Vertex} {s k : G.Dart}
    (hsv : G.dartVertex s = v)
    (hkv : G.dartVertex k = v)
    (hslast :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length) :
    RibbonPlacement.intervalStart B k + B.dartWidth k ≤
      RibbonPlacement.intervalStart B s + B.dartWidth s := by
  have hkmem :
      k ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v k).mpr hkv
  by_cases hks : k = s
  · subst k
    exact le_rfl
  · have hidxne :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ≠
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      intro hidx
      exact hks ((List.idxOf_inj hkmem).mp hidx)
    have hklt :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
          (RotationCycles.cyclicDarts B.rotationSystem v).length :=
      List.idxOf_lt_length_of_mem hkmem
    have hidx :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s := by
      omega
    exact
      (RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hkv hsv hidx).trans
        (le_add_of_nonneg_right
          (by exact (B.width_pos s.1).le))

set_option maxHeartbeats 800000 in
/-- A band-attachment endpoint can meet a positive square-cap endpoint only
at one of the two ends of the unique outer-boundary chain. -/
theorem squareAttach_eq_squareCap_cases
    (B : RibbonBlueprint G)
    (k : G.Dart) (terminal : Bool)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (otherTerminal : Bool)
    (hraw :
      rawPoint B (squareAttachFlag B k terminal) =
        rawPoint B (squareCapFlag B f d i otherTerminal)) :
    (i.1 = 2 ∧ otherTerminal = false ∧ terminal = false ∧
      k = G.reverseDart (d : G.Dart)) ∨
    (i.1 = 4 ∧ otherTerminal = true ∧ terminal = true ∧
      k = FaceCycles.facePerm B.rotationSystem (d : G.Dart) ∧
      ¬ 0 < segmentLength B d 5) ∨
    (i.1 = 5 ∧ otherTerminal = true ∧ terminal = true ∧
      k = FaceCycles.facePerm B.rotationSystem (d : G.Dart)) := by
  have hwrap := positiveSquareSegment_wrap B i
  have hidx :=
    PolygonalGlueIncidence.squareArc_wrap_index B d hwrap
  let q := G.reverseDart (d : G.Dart)
  let s := FaceCycles.facePerm B.rotationSystem (d : G.Dart)
  let v := G.dartVertex q
  have hqv : G.dartVertex q = v := rfl
  have hsv : G.dartVertex s = v :=
    RibbonCellComplex.dartVertex_facePerm B.rotationSystem d
  have hv := congrArg (rawSquareVertex B) hraw
  simp only [rawPoint_squareAttachFlag, rawPoint_squareCapFlag,
    rawSquareVertex, rawSquare, Option.some.injEq] at hv
  have hkv : G.dartVertex k = v := hv.trans hsv
  have hqzero :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf q = 0 := by
    simpa [q, v] using hidx.1
  have hslast :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf s + 1 =
        (RotationCycles.cyclicDarts B.rotationSystem v).length := by
    simpa [q, s, v] using hidx.2
  have hx := congrArg (rawSquareCoordX B) hraw
  have hy := congrArg (rawSquareCoordY B) hraw
  simp only [rawPoint_squareAttachFlag, rawPoint_squareCapFlag,
    rawSquareCoordX, rawSquareCoordY, rawSquare,
    RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
    squareBoundary] at hx hy
  have hstart0 := RibbonPlacement.intervalStart_nonneg B k
  have hwidth := B.width_pos k.1
  have hspos := B.width_pos s.1
  have hwidth' : 0 < B.dartWidth k := by
    simpa [RibbonBlueprint.dartWidth] using hwidth
  have hspos' : 0 < B.dartWidth s := by
    simpa [RibbonBlueprint.dartWidth] using hspos
  have hendk := RibbonPlacement.interval_end_le_one B k
  have hstartltlast :=
    intervalStart_lt_lastEnd B hsv hkv hslast
  have hendlelast :=
    intervalEnd_le_lastEnd B hsv hkv hslast
  have hsuccdef :
      successorEnd B d =
        RibbonPlacement.intervalStart B s + B.dartWidth s :=
    rfl
  have hinzero := incomingStart_eq_zero_of_wrap B d hwrap
  have hsuccpos : 0 < successorEnd B d := by
    change 0 <
      RibbonPlacement.intervalStart B s + B.dartWidth s
    linarith [RibbonPlacement.intervalStart_nonneg B s]
  have hsuccnot : ¬ successorEnd B d ≤ 0 :=
    not_le.mpr hsuccpos
  rcases i with ⟨i, hi0, hipos⟩
  fin_cases i <;> cases terminal <;> cases otherTerminal
  all_goals
    simp [squareBoundaryPoint,
      PolygonalEndpointIncidence.segmentEndpointParam,
      glueEndpointParam, glueLength, segmentLength,
      hwrap, hinzero, hsuccnot] at hx hy hipos ⊢
  all_goals try { exact False.elim (hi0 rfl) }
  all_goals try {
    exfalso
    linarith [hwidth', hspos', hendk,
      hstartltlast, hendlelast, hsuccdef]
  }
  ·
    exact dart_eq_of_intervalStart_eq_zero B
      hqv hkv hqzero (by linarith)
  · refine ⟨?_, ?_⟩
    · have hsuccone : successorEnd B d = 1 := by
        have hle := successorEnd_le_one B d
        linarith [hendlelast, hx, hsuccdef]
      exact dart_eq_of_intervalEnd_eq_last B
        hsv hkv hslast (by
          change
            RibbonPlacement.intervalStart B k + B.dartWidth k =
              RibbonPlacement.intervalStart B s + B.dartWidth s
          linarith [hx, hsuccone, hsuccdef])
    · have hle := successorEnd_le_one B d
      linarith [hendlelast, hx, hsuccdef]
  ·
    exact dart_eq_of_intervalEnd_eq_last B
      hsv hkv hslast (by
        change
          RibbonPlacement.intervalStart B k + B.dartWidth k =
            RibbonPlacement.intervalStart B s + B.dartWidth s
        exact hx)

/-! ## Attachment endpoints -/

private theorem dart_eq_of_intervalStart_eq
    (B : RibbonBlueprint G)
    {v : G.Vertex} {d k : G.Dart}
    (hdv : G.dartVertex d = v)
    (hkv : G.dartVertex k = v)
    (hstart :
      RibbonPlacement.intervalStart B d =
        RibbonPlacement.intervalStart B k) :
    d = k := by
  have hdmem :
      d ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v d).mpr hdv
  by_contra hdk
  have hidxne :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf d ≠
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k := by
    intro hidx
    exact hdk ((List.idxOf_inj hdmem).mp hidx)
  rcases lt_or_gt_of_ne hidxne with hlt | hgt
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hdv hkv hlt
    have hdw : 0 < B.dartWidth d := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos d.1
    linarith
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hkv hdv hgt
    have hkw : 0 < B.dartWidth k := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos k.1
    linarith

private theorem dart_eq_of_intervalEnd_eq
    (B : RibbonBlueprint G)
    {v : G.Vertex} {d k : G.Dart}
    (hdv : G.dartVertex d = v)
    (hkv : G.dartVertex k = v)
    (hend :
      RibbonPlacement.intervalStart B d + B.dartWidth d =
        RibbonPlacement.intervalStart B k + B.dartWidth k) :
    d = k := by
  have hdmem :
      d ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v d).mpr hdv
  by_contra hdk
  have hidxne :
      (RotationCycles.cyclicDarts B.rotationSystem v).idxOf d ≠
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k := by
    intro hidx
    exact hdk ((List.idxOf_inj hdmem).mp hidx)
  rcases lt_or_gt_of_ne hidxne with hlt | hgt
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hdv hkv hlt
    have hkw : 0 < B.dartWidth k := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos k.1
    linarith
  · have hsep :=
      RibbonPlacement.interval_end_le_start_of_idxOf_lt B
        hkv hdv hgt
    have hdw : 0 < B.dartWidth d := by
      simpa [RibbonBlueprint.dartWidth] using B.width_pos d.1
    linarith

/-- Two attachment endpoints at the same raw square point are either the
same flag, or are respectively the terminal endpoint of an earlier dart
and the initial endpoint of a later dart. -/
theorem squareAttachFlag_eq_or_ordered
    (B : RibbonBlueprint G)
    (d k : G.Dart) (terminal otherTerminal : Bool)
    (hraw :
      rawPoint B (squareAttachFlag B k otherTerminal) =
        rawPoint B (squareAttachFlag B d terminal)) :
    squareAttachFlag B k otherTerminal =
        squareAttachFlag B d terminal ∨
      (let v := G.dartVertex d
       (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k <
           (RotationCycles.cyclicDarts B.rotationSystem v).idxOf d ∧
         otherTerminal = true ∧ terminal = false) ∨
      (let v := G.dartVertex d
       (RotationCycles.cyclicDarts B.rotationSystem v).idxOf d <
           (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k ∧
         terminal = true ∧ otherTerminal = false) := by
  let v := G.dartVertex d
  have hv := congrArg (rawSquareVertex B) hraw
  simp only [rawPoint_squareAttachFlag, rawSquareVertex, rawSquare,
    Option.some.injEq] at hv
  have hdv : G.dartVertex d = v := rfl
  have hkv : G.dartVertex k = v := hv
  have hdmem :
      d ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v d).mpr hdv
  have hx := congrArg (rawSquareCoordX B) hraw
  simp only [rawPoint_squareAttachFlag, rawSquareCoordX, rawSquare,
    RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint] at hx
  have hd0 := RibbonPlacement.intervalStart_nonneg B d
  have hk0 := RibbonPlacement.intervalStart_nonneg B k
  have hdw : 0 < B.dartWidth d := by
    simpa [RibbonBlueprint.dartWidth] using B.width_pos d.1
  have hkw : 0 < B.dartWidth k := by
    simpa [RibbonBlueprint.dartWidth] using B.width_pos k.1
  have hdparam0 (b : Bool) :
      0 ≤
        ((glueEndpointParam B (Sum.inl d) b :
          GlueParam B (Sum.inl d)) : ℝ) :=
    (glueEndpointParam B (Sum.inl d) b).property.1
  have hdparamle (b : Bool) :
      ((glueEndpointParam B (Sum.inl d) b :
          GlueParam B (Sum.inl d)) : ℝ) ≤ B.dartWidth d :=
    (glueEndpointParam B (Sum.inl d) b).property.2
  have hkparam0 (b : Bool) :
      0 ≤
        ((glueEndpointParam B (Sum.inl k) b :
          GlueParam B (Sum.inl k)) : ℝ) :=
    (glueEndpointParam B (Sum.inl k) b).property.1
  have hkparamle (b : Bool) :
      ((glueEndpointParam B (Sum.inl k) b :
          GlueParam B (Sum.inl k)) : ℝ) ≤ B.dartWidth k :=
    (glueEndpointParam B (Sum.inl k) b).property.2
  have hxdLower :
      RibbonPlacement.intervalStart B d ≤
        RibbonPlacement.intervalStart B d +
          (glueEndpointParam B (Sum.inl d) terminal : ℝ) := by
    linarith [hdparam0 terminal]
  have hxdUpper :
      RibbonPlacement.intervalStart B d +
          (glueEndpointParam B (Sum.inl d) terminal : ℝ) ≤
        RibbonPlacement.intervalStart B d + B.dartWidth d := by
    linarith [hdparamle terminal]
  have hxkLower :
      RibbonPlacement.intervalStart B k ≤
        RibbonPlacement.intervalStart B k +
          (glueEndpointParam B (Sum.inl k) otherTerminal : ℝ) := by
    linarith [hkparam0 otherTerminal]
  have hxkUpper :
      RibbonPlacement.intervalStart B k +
          (glueEndpointParam B (Sum.inl k) otherTerminal : ℝ) ≤
        RibbonPlacement.intervalStart B k + B.dartWidth k := by
    linarith [hkparamle otherTerminal]
  have hdfalse :
      (glueEndpointParam B (Sum.inl d) false : ℝ) = 0 :=
    rfl
  have hdtrue :
      (glueEndpointParam B (Sum.inl d) true : ℝ) =
        B.dartWidth d :=
    rfl
  have hkfalse :
      (glueEndpointParam B (Sum.inl k) false : ℝ) = 0 :=
    rfl
  have hktrue :
      (glueEndpointParam B (Sum.inl k) true : ℝ) =
        B.dartWidth k :=
    rfl
  by_cases hdk : d = k
  · subst k
    cases terminal <;> cases otherTerminal
    · exact Or.inl rfl
    · simp [glueEndpointParam, glueLength] at hx
      linarith
    · simp [glueEndpointParam, glueLength] at hx
      linarith
    · exact Or.inl rfl
  · have hidxne :
        (RotationCycles.cyclicDarts B.rotationSystem v).idxOf d ≠
          (RotationCycles.cyclicDarts B.rotationSystem v).idxOf k := by
      intro hidx
      exact hdk ((List.idxOf_inj hdmem).mp hidx)
    rcases lt_or_gt_of_ne hidxne with hlt | hgt
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          hdv hkv hlt
      right
      right
      refine ⟨hlt, ?_, ?_⟩
      · cases terminal
        · exfalso
          linarith [hxkLower, hdfalse]
        · rfl
      · cases otherTerminal
        · rfl
        · exfalso
          linarith [hxdUpper, hktrue]
    · have hsep :=
        RibbonPlacement.interval_end_le_start_of_idxOf_lt B
          hkv hdv hgt
      right
      left
      refine ⟨hgt, ?_, ?_⟩
      · cases otherTerminal
        · exfalso
          linarith [hxdLower, hkfalse]
        · rfl
      · cases terminal
        · rfl
        · exfalso
          linarith [hxkUpper, hdtrue]

/-- Relative to a fixed attachment endpoint, there is at most one distinct
attachment flag representing the same raw square point. -/
theorem squareAttachFlag_eq_of_ne
    (B : RibbonBlueprint G)
    (d k l : G.Dart)
    (terminal otherTerminal thirdTerminal : Bool)
    (hk :
      rawPoint B (squareAttachFlag B k otherTerminal) =
        rawPoint B (squareAttachFlag B d terminal))
    (hl :
      rawPoint B (squareAttachFlag B l thirdTerminal) =
        rawPoint B (squareAttachFlag B d terminal))
    (hkne :
      squareAttachFlag B k otherTerminal ≠
        squareAttachFlag B d terminal)
    (hlne :
      squareAttachFlag B l thirdTerminal ≠
        squareAttachFlag B d terminal) :
    squareAttachFlag B k otherTerminal =
      squareAttachFlag B l thirdTerminal := by
  have hkcases :=
    squareAttachFlag_eq_or_ordered B d k terminal otherTerminal hk
  have hlcases :=
    squareAttachFlag_eq_or_ordered B d l terminal thirdTerminal hl
  rcases hkcases with hkeq | hkbefore | hkafter
  · exact False.elim (hkne hkeq)
  · rcases hlcases with hleq | hlbefore | hlafter
    · exact False.elim (hlne hleq)
    · rcases hkbefore with ⟨_, hkt, hdt⟩
      rcases hlbefore with ⟨_, hlt, _⟩
      subst terminal
      subst otherTerminal
      subst thirdTerminal
      have hvk := congrArg (rawSquareVertex B) hk
      have hvl := congrArg (rawSquareVertex B) hl
      simp only [rawPoint_squareAttachFlag, rawSquareVertex, rawSquare,
        Option.some.injEq] at hvk hvl
      have hxk := congrArg (rawSquareCoordX B) hk
      have hxl := congrArg (rawSquareCoordX B) hl
      simp [rawPoint_squareAttachFlag, rawSquareCoordX, rawSquare,
        RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
        glueEndpointParam, glueLength] at hxk hxl
      have hkl : k = l :=
        dart_eq_of_intervalEnd_eq B hvk hvl (hxk.trans hxl.symm)
      subst l
      rfl
    · rcases hkbefore with ⟨_, _, hdt⟩
      rcases hlafter with ⟨_, hdt', _⟩
      simp [hdt] at hdt'
  · rcases hlcases with hleq | hlbefore | hlafter
    · exact False.elim (hlne hleq)
    · rcases hkafter with ⟨_, hdt, hkt⟩
      rcases hlbefore with ⟨_, _, hdt'⟩
      simp [hdt] at hdt'
    · rcases hkafter with ⟨_, hdt, hkt⟩
      rcases hlafter with ⟨_, _, hlt⟩
      subst terminal
      subst otherTerminal
      subst thirdTerminal
      have hvk := congrArg (rawSquareVertex B) hk
      have hvl := congrArg (rawSquareVertex B) hl
      simp only [rawPoint_squareAttachFlag, rawSquareVertex, rawSquare,
        Option.some.injEq] at hvk hvl
      have hxk := congrArg (rawSquareCoordX B) hk
      have hxl := congrArg (rawSquareCoordX B) hl
      simp [rawPoint_squareAttachFlag, rawSquareCoordX, rawSquare,
        RibbonBandGluing.squareAttach, RibbonBandGluing.squarePoint,
        glueEndpointParam, glueLength] at hxk hxl
      have hkl : k = l :=
        dart_eq_of_intervalStart_eq B hvk hvl (hxk.trans hxl.symm)
      subst l
      rfl

private theorem rawPoint_attachEnd_eq_start
    (B : RibbonBlueprint G) (d k : G.Dart)
    (hv : G.dartVertex d = G.dartVertex k)
    (hcoord :
      RibbonPlacement.intervalStart B d + B.dartWidth d =
        RibbonPlacement.intervalStart B k) :
    rawPoint B (squareAttachFlag B d true) =
      rawPoint B (squareAttachFlag B k false) := by
  rw [rawPoint_squareAttachFlag, rawPoint_squareAttachFlag]
  rw [hv]
  apply congrArg
  apply Subtype.ext
  apply Prod.ext
  · simp [RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, glueEndpointParam,
      glueLength]
    exact hcoord
  · simp [RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint]

set_option maxHeartbeats 800000 in
/-- Every attachment endpoint has another square-side flag at the same raw
corner.  At an internal cut it is the adjacent attachment interval; at the
two outer cuts it is the corresponding cap-boundary side. -/
theorem exists_otherFlag_at_squareAttach
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    ∃ r : EndpointFlag B,
      r ≠ squareAttachFlag B d terminal ∧
      rawPoint B r = rawPoint B (squareAttachFlag B d terminal) := by
  let v := G.dartVertex d
  have hdv : G.dartVertex d = v := rfl
  have hdmem :
      d ∈ RotationCycles.cyclicDarts B.rotationSystem v :=
    (RotationCycles.mem_cyclicDarts_iff
      B.rotationSystem v d).mpr hdv
  cases terminal
  · rcases
      RotationCycles.inverseRotation_index_cases
        B.rotationSystem v d hdmem with hprev | hfirst
    · let p := B.rotationSystem.rotation.symm d
      have hpv : G.dartVertex p = v := by
        have hp :=
          B.rotationSystem.rotation_vertex p
        change G.dartVertex (B.rotationSystem.rotation p) =
          G.dartVertex p at hp
        rw [B.rotationSystem.rotation.apply_symm_apply] at hp
        exact hp.symm
      have hcoord :=
        RibbonPlacement.interval_end_eq_start_of_idxOf_succ B
          hpv hdv hprev.1
      refine ⟨squareAttachFlag B p true, ?_, ?_⟩
      · intro h
        have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
        simp [squareAttachFlag] at ht
      · exact rawPoint_attachEnd_eq_start B p d
          (hpv.trans hdv.symm)
          hcoord
    · let e0 := G.reverseDart d
      let f := B.rotationSystem.faceOf e0
      let e : FaceDart B.rotationSystem f := ⟨e0, rfl⟩
      let p := B.rotationSystem.rotation.symm d
      have hrev :
          G.reverseDart (e : G.Dart) = d := by
        change G.reverseDart (G.reverseDart d) = d
        exact G.reverseDart.left_inv d
      have hface :
          FaceCycles.facePerm B.rotationSystem (e : G.Dart) = p := by
        rw [FaceCycles.facePerm_apply, hrev]
      have hpv : G.dartVertex p = v := by
        have hp :=
          B.rotationSystem.rotation_vertex p
        change G.dartVertex (B.rotationSystem.rotation p) =
          G.dartVertex p at hp
        rw [B.rotationSystem.rotation.apply_symm_apply] at hp
        exact hp.symm
      have hdstart :
          RibbonPlacement.intervalStart B d = 0 :=
        RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
          B hdv hfirst.1
      have hwrap :
          ¬ successorEnd B e ≤ incomingStart B e := by
        have hp0 := RibbonPlacement.intervalStart_nonneg B p
        have hpw : 0 < B.dartWidth p := by
          simpa [RibbonBlueprint.dartWidth] using B.width_pos p.1
        rw [show successorEnd B e =
            RibbonPlacement.intervalStart B p + B.dartWidth p by
              simp only [successorEnd, hface],
          show incomingStart B e =
            RibbonPlacement.intervalStart B d by
              simp only [incomingStart, hrev]]
        linarith
      let i := segmentTwo B e hwrap
      refine ⟨squareCapFlag B f e i false, ?_, ?_⟩
      · intro h
        have hj := congrArg (fun z : EndpointFlag B => z.1) h
        simp [squareCapFlag, squareAttachFlag] at hj
      · change
          rawPoint B (squareCapFlag B f e
              (segmentTwo B e hwrap) false) =
            rawPoint B (squareAttachFlag B d false)
        have hs := rawPoint_segmentTwo_start B e hwrap
        rw [hrev] at hs
        exact hs.symm
  · rcases
      RotationCycles.rotation_index_cases
        B.rotationSystem v d hdmem with hnext | hlast
    · let k := B.rotationSystem.rotation d
      have hkv : G.dartVertex k = v :=
        (B.rotationSystem.rotation_vertex d).trans hdv
      have hcoord :=
        RibbonPlacement.interval_end_eq_start_of_idxOf_succ B
          hdv hkv hnext.1
      refine ⟨squareAttachFlag B k false, ?_, ?_⟩
      · intro h
        have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
        simp [squareAttachFlag] at ht
      · exact
          (rawPoint_attachEnd_eq_start B d k
            (hdv.trans hkv.symm) hcoord).symm
    · let k := B.rotationSystem.rotation d
      let e0 := G.reverseDart k
      let f := B.rotationSystem.faceOf e0
      let e : FaceDart B.rotationSystem f := ⟨e0, rfl⟩
      have hrev :
          G.reverseDart (e : G.Dart) = k := by
        change G.reverseDart (G.reverseDart k) = k
        exact G.reverseDart.left_inv k
      have hface :
          FaceCycles.facePerm B.rotationSystem (e : G.Dart) = d := by
        rw [FaceCycles.facePerm_apply, hrev]
        exact B.rotationSystem.rotation.symm_apply_apply d
      have hkv : G.dartVertex k = v :=
        (B.rotationSystem.rotation_vertex d).trans hdv
      have hkstart :
          RibbonPlacement.intervalStart B k = 0 :=
        RibbonPlacement.intervalStart_eq_zero_of_idxOf_eq_zero
          B hkv hlast.1
      have hwrap :
          ¬ successorEnd B e ≤ incomingStart B e := by
        have hd0 := RibbonPlacement.intervalStart_nonneg B d
        have hdw : 0 < B.dartWidth d := by
          simpa [RibbonBlueprint.dartWidth] using B.width_pos d.1
        rw [show successorEnd B e =
            RibbonPlacement.intervalStart B d + B.dartWidth d by
              simp only [successorEnd, hface],
          show incomingStart B e =
            RibbonPlacement.intervalStart B k by
              simp only [incomingStart, hrev]]
        linarith
      by_cases hfive : 0 < segmentLength B e 5
      · let i : PositiveSquareSegment B f e :=
          ⟨5, by decide, hfive⟩
        refine ⟨squareCapFlag B f e i true, ?_, ?_⟩
        · intro h
          have hj := congrArg (fun z : EndpointFlag B => z.1) h
          simp [squareCapFlag, squareAttachFlag] at hj
        · change
            rawPoint B (squareCapFlag B f e
                ⟨5, by decide, hfive⟩ true) =
              rawPoint B (squareAttachFlag B d true)
          have hs := rawPoint_segmentFive_end B e hwrap hfive
          rw [hface] at hs
          exact hs
      · let i := segmentFour B e hwrap
        refine ⟨squareCapFlag B f e i true, ?_, ?_⟩
        · intro h
          have hj := congrArg (fun z : EndpointFlag B => z.1) h
          simp [squareCapFlag, squareAttachFlag] at hj
        · change
            rawPoint B (squareCapFlag B f e
                (segmentFour B e hwrap) true) =
              rawPoint B (squareAttachFlag B d true)
          have hs :=
            rawPoint_segmentFour_end_of_five_zero
              B e hwrap hfive
          rw [hface] at hs
          exact hs

/-! ## Arbitrary flags at a non-isolated square corner -/

/-- Any endpoint flag whose raw point is an attachment corner is itself
either an attachment occurrence or a positive square-cap occurrence. -/
theorem endpointFlag_at_squareAttach_cases
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool)
    (r : EndpointFlag B)
    (hr :
      rawPoint B r =
        rawPoint B (squareAttachFlag B d terminal)) :
    (∃ (k : G.Dart) (otherTerminal : Bool),
      r = squareAttachFlag B k otherTerminal) ∨
    (∃ (f : B.rotationSystem.Face)
        (k : FaceDart B.rotationSystem f)
        (i : PositiveSquareSegment B f k)
        (otherTerminal : Bool),
      r = squareCapFlag B f k i otherTerminal) := by
  rw [rawPoint_squareAttachFlag] at hr
  rcases r with ⟨j, right, otherTerminal⟩
  rcases j with k | j
  · cases right
    · left
      exact ⟨k, otherTerminal, rfl⟩
    · have hk := congrArg (rawCellKind B) hr
      norm_num [rawCellKind, rawPoint, squareAttachFlag,
        glueSide, glueRight, rawSquare, rawBand] at hk
  · rcases j with j | j
    · rcases j with ⟨f, k⟩
      have hk := congrArg (rawCellKind B) hr
      cases right <;>
        norm_num [rawCellKind, rawPoint, squareAttachFlag,
          glueSide, glueLeft, glueRight, rawSquare,
          rawBand, rawCapTriangle] at hk <;> omega
    · rcases j with j | j
      · rcases j with ⟨f, k, i⟩
        cases right
        · right
          exact ⟨f, k, i, otherTerminal, rfl⟩
        · have hk := congrArg (rawCellKind B) hr
          norm_num [rawCellKind, rawPoint, squareAttachFlag,
            glueSide, glueRight, rawSquare,
            rawCapTriangle] at hk
          omega
      · rcases j with j | j
        · rcases j with ⟨f, k⟩
          have hk := congrArg (rawCellKind B) hr
          cases right <;>
            norm_num [rawCellKind, rawPoint, squareAttachFlag,
              glueSide, glueLeft, glueRight, rawSquare,
              rawCapTriangle] at hk <;> omega
        · rcases j with ⟨v, i⟩
          cases right
          · have hv := congrArg (rawSquareVertex B) hr
            simp [rawSquareVertex, rawPoint, squareAttachFlag,
              glueSide, glueLeft, rawSquare] at hv
            exact False.elim (v.property d hv.symm)
          · have hk := congrArg (rawCellKind B) hr
            norm_num [rawCellKind, rawPoint, squareAttachFlag,
              glueSide, glueRight, rawSquare,
              rawIsolatedCap] at hk
            omega

private theorem attach_eq_of_common_squareCap
    (B : RibbonBlueprint G)
    (d k : G.Dart) (terminal otherTerminal : Bool)
    {f : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f e)
    (capTerminal : Bool)
    (hd :
      rawPoint B (squareAttachFlag B d terminal) =
        rawPoint B (squareCapFlag B f e i capTerminal))
    (hk :
      rawPoint B (squareAttachFlag B k otherTerminal) =
        rawPoint B (squareCapFlag B f e i capTerminal)) :
    squareAttachFlag B d terminal =
      squareAttachFlag B k otherTerminal := by
  have hd' :=
    squareAttach_eq_squareCap_cases
      B d terminal e i capTerminal hd
  have hk' :=
    squareAttach_eq_squareCap_cases
      B k otherTerminal e i capTerminal hk
  rcases hd' with hfirst | hfour | hfive
  · rcases hfirst with ⟨hi, hc, ht, hdart⟩
    rcases hk' with hfirst' | hfour' | hfive'
    · rcases hfirst' with ⟨_, _, ht', hkart⟩
      subst terminal
      subst otherTerminal
      rw [hdart, hkart]
    · rcases hfour' with ⟨hi', _, _, _, _⟩
      simp [hi] at hi'
    · rcases hfive' with ⟨hi', _, _, _⟩
      simp [hi] at hi'
  · rcases hfour with ⟨hi, hc, ht, hdart, _⟩
    rcases hk' with hfirst' | hfour' | hfive'
    · rcases hfirst' with ⟨hi', _, _, _⟩
      simp [hi] at hi'
    · rcases hfour' with ⟨_, _, ht', hkart, _⟩
      subst terminal
      subst otherTerminal
      rw [hdart, hkart]
    · rcases hfive' with ⟨hi', _, _, _⟩
      simp [hi] at hi'
  · rcases hfive with ⟨hi, hc, ht, hdart⟩
    rcases hk' with hfirst' | hfour' | hfive'
    · rcases hfirst' with ⟨hi', _, _, _⟩
      simp [hi] at hi'
    · rcases hfour' with ⟨hi', _, _, _, _⟩
      simp [hi] at hi'
    · rcases hfive' with ⟨_, _, ht', hkart⟩
      subst terminal
      subst otherTerminal
      rw [hdart, hkart]

private theorem cap_eq_of_common_squareAttach
    (B : RibbonBlueprint G)
    (d : G.Dart) (terminal : Bool)
    {f f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (k : FaceDart B.rotationSystem f')
    (i : PositiveSquareSegment B f e)
    (j : PositiveSquareSegment B f' k)
    (capTerminal otherCapTerminal : Bool)
    (hi :
      rawPoint B (squareAttachFlag B d terminal) =
        rawPoint B (squareCapFlag B f e i capTerminal))
    (hj :
      rawPoint B (squareAttachFlag B d terminal) =
        rawPoint B (squareCapFlag B f' k j otherCapTerminal)) :
    squareCapFlag B f e i capTerminal =
      squareCapFlag B f' k j otherCapTerminal := by
  have hraw :
      rawPoint B (squareCapFlag B f' k j otherCapTerminal) =
        rawPoint B (squareCapFlag B f e i capTerminal) :=
    hj.symm.trans hi
  rcases
      squareCapFlag_eq_or_adjacent
        B e k i j capTerminal otherCapTerminal hraw with heq | hadj
  · exact heq.symm
  · rcases hadj with ⟨hadj, hke⟩
    have hicases :=
      squareAttach_eq_squareCap_cases
        B d terminal e i capTerminal hi
    rcases hicases with hfirst | hfour | hfive
    · rcases hfirst with ⟨hil, hit, _, _⟩
      simp [CapEndpointAdjacent, hil, hit] at hadj
    · rcases hfour with ⟨hil, hit, _, _, hnotfive⟩
      simp [CapEndpointAdjacent, hil, hit] at hadj
      rcases hadj with ⟨hjl, hjt⟩
      have hjcases :=
        squareAttach_eq_squareCap_cases
          B d terminal k j otherCapTerminal hj
      rcases hjcases with hfirst | hfour' | hfive'
      · rcases hfirst with ⟨hjval, _, _, _⟩
        simp [hjl] at hjval
      · rcases hfour' with ⟨hjval, _, _, _, _⟩
        simp [hjl] at hjval
      · rcases hfive' with ⟨_, hjterm, _, _⟩
        simp [hjt] at hjterm
    · rcases hfive with ⟨hil, hit, _, _⟩
      simp [CapEndpointAdjacent, hil, hit] at hadj

/-- Relative to a fixed attachment flag, every two distinct endpoint flags
at the same raw square corner are equal. -/
theorem endpointFlag_eq_of_rawPoint_eq_squareAttach_of_ne
    (B : RibbonBlueprint G)
    (d : G.Dart) (terminal : Bool)
    (q r : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (squareAttachFlag B d terminal))
    (hr :
      rawPoint B r =
        rawPoint B (squareAttachFlag B d terminal))
    (hqne : q ≠ squareAttachFlag B d terminal)
    (hrne : r ≠ squareAttachFlag B d terminal) :
    q = r := by
  rcases endpointFlag_at_squareAttach_cases B d terminal q hq with
      ⟨k, kt, rfl⟩ | ⟨f, e, i, it, rfl⟩
  · rcases endpointFlag_at_squareAttach_cases B d terminal r hr with
        ⟨l, lt, rfl⟩ | ⟨f', e', i', it', rfl⟩
    · exact squareAttachFlag_eq_of_ne
        B d k l terminal kt lt hq hr hqne hrne
    · exfalso
      have hsame :=
        attach_eq_of_common_squareCap
          B d k terminal kt e' i' it' hr.symm
            (hq.trans hr.symm)
      exact hqne hsame.symm
  · rcases endpointFlag_at_squareAttach_cases B d terminal r hr with
        ⟨l, lt, rfl⟩ | ⟨f', e', i', it', rfl⟩
    · exfalso
      have hsame :=
        attach_eq_of_common_squareCap
          B d l terminal lt e i it hq.symm
            (hr.trans hq.symm)
      exact hrne hsame.symm
    · exact cap_eq_of_common_squareAttach
        B d terminal e e' i i' it it' hq.symm hr.symm

/-- A chosen second flag at an attachment corner. -/
noncomputable def otherSquareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    EndpointFlag B :=
  Classical.choose (exists_otherFlag_at_squareAttach B d terminal)

theorem otherSquareAttachFlag_ne
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    otherSquareAttachFlag B d terminal ≠
      squareAttachFlag B d terminal :=
  (Classical.choose_spec
    (exists_otherFlag_at_squareAttach B d terminal)).1

theorem rawPoint_otherSquareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    rawPoint B (otherSquareAttachFlag B d terminal) =
      rawPoint B (squareAttachFlag B d terminal) :=
  (Classical.choose_spec
    (exists_otherFlag_at_squareAttach B d terminal)).2

/-- The two endpoint flags at an attachment corner, bundled as rays. -/
noncomputable def squareAttachCornerRay
    (B : RibbonBlueprint G) (d : G.Dart)
    (terminal side : Bool) :
    SectorRay B (incidentOfFlag B (squareAttachFlag B d terminal)) :=
  if side then
    ⟨otherSquareAttachFlag B d terminal,
      rawPoint_otherSquareAttachFlag B d terminal⟩
  else
    ⟨squareAttachFlag B d terminal, rfl⟩

/-- The endpoint rays at an attachment corner are equivalent to `Bool`. -/
noncomputable def squareAttachCornerRayEquivBool
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    SectorRay B (incidentOfFlag B
      (squareAttachFlag B d terminal)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = squareAttachFlag B d terminal then false else true
      invFun := squareAttachCornerRay B d terminal
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    by_cases h : r.1 = squareAttachFlag B d terminal
    · have hr :
          r = ⟨squareAttachFlag B d terminal, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [squareAttachCornerRay]
    · have heq :
          r.1 = otherSquareAttachFlag B d terminal :=
        endpointFlag_eq_of_rawPoint_eq_squareAttach_of_ne
          B d terminal r.1
            (otherSquareAttachFlag B d terminal)
          r.property
          (rawPoint_otherSquareAttachFlag B d terminal)
          h (otherSquareAttachFlag_ne B d terminal)
      have hr :
          r =
            ⟨otherSquareAttachFlag B d terminal,
              rawPoint_otherSquareAttachFlag B d terminal⟩ :=
        Subtype.ext heq
      subst r
      simp [squareAttachCornerRay,
        otherSquareAttachFlag_ne B d terminal]
  · intro side
    cases side
    · simp [squareAttachCornerRay]
    · simp [squareAttachCornerRay,
        otherSquareAttachFlag_ne B d terminal]

/-- Every attachment corner in a vertex square has exactly two endpoint
rays. -/
theorem card_sectorRay_incident_squareAttachFlag
    (B : RibbonBlueprint G) (d : G.Dart) (terminal : Bool) :
    Fintype.card
        (SectorRay B
          (incidentOfFlag B (squareAttachFlag B d terminal))) = 2 := by
  rw [Fintype.card_congr
    (squareAttachCornerRayEquivBool B d terminal)]
  decide

set_option maxHeartbeats 800000 in
/-- For a fixed first endpoint label, the adjacent cap-side endpoint label
is unique. -/
theorem capEndpointAdjacent_unique
    (i j k : Fin 6) (terminal jt kt : Bool)
    (hj : CapEndpointAdjacent i terminal j jt)
    (hk : CapEndpointAdjacent i terminal k kt) :
    j = k ∧ jt = kt := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    cases terminal <;> cases jt <;> cases kt <;>
    simp [CapEndpointAdjacent] at hj hk ⊢

private theorem no_capAdjacent_of_attach
    (B : RibbonBlueprint G)
    (d : G.Dart) (terminal : Bool)
    {f f' : B.rotationSystem.Face}
    (e : FaceDart B.rotationSystem f)
    (k : FaceDart B.rotationSystem f')
    (i : PositiveSquareSegment B f e)
    (j : PositiveSquareSegment B f' k)
    (capTerminal otherCapTerminal : Bool)
    (hattach :
      rawPoint B (squareAttachFlag B d terminal) =
        rawPoint B (squareCapFlag B f e i capTerminal))
    (hadj :
      CapEndpointAdjacent i capTerminal j otherCapTerminal)
    (hke : (k : G.Dart) = (e : G.Dart)) :
    False := by
  have hicases :=
    squareAttach_eq_squareCap_cases
      B d terminal e i capTerminal hattach
  rcases hicases with hfirst | hfour | hfive
  · rcases hfirst with ⟨hil, hit, _, _⟩
    simp [CapEndpointAdjacent, hil, hit] at hadj
  · rcases hfour with ⟨hil, hit, _, _, hnotfive⟩
    simp [CapEndpointAdjacent, hil, hit] at hadj
    rcases hadj with ⟨hjl, hjt⟩
    have hjval : (j : Fin 6) = 5 := hjl
    have hpos : 0 < segmentLength B e 5 := by
      have hposj := j.property.2
      have hlen :
          segmentLength B (k : G.Dart) (j : Fin 6) =
            segmentLength B (e : G.Dart) (j : Fin 6) :=
        congrArg (fun z : G.Dart =>
          segmentLength B z (j : Fin 6)) hke
      rw [hlen] at hposj
      simpa [hjval] using hposj
    exact hnotfive hpos
  · rcases hfive with ⟨hil, hit, _, _⟩
    simp [CapEndpointAdjacent, hil, hit] at hadj

/-- Any endpoint flag at a positive square-cap endpoint is either another
positive square-cap occurrence or an attachment occurrence. -/
theorem endpointFlag_at_squareCap_cases
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool)
    (r : EndpointFlag B)
    (hr :
      rawPoint B r =
        rawPoint B (squareCapFlag B f d i terminal)) :
    (∃ (k : G.Dart) (otherTerminal : Bool),
      r = squareAttachFlag B k otherTerminal) ∨
    (∃ (f' : B.rotationSystem.Face)
        (k : FaceDart B.rotationSystem f')
        (j : PositiveSquareSegment B f' k)
        (otherTerminal : Bool),
      r = squareCapFlag B f' k j otherTerminal) := by
  rw [rawPoint_squareCapFlag] at hr
  rcases r with ⟨j, right, otherTerminal⟩
  rcases j with k | j
  · cases right
    · left
      exact ⟨k, otherTerminal, rfl⟩
    · have hk := congrArg (rawCellKind B) hr
      norm_num [rawCellKind, rawPoint, glueSide, glueRight,
        rawSquare, rawBand] at hk
  · rcases j with j | j
    · rcases j with ⟨f', k⟩
      have hk := congrArg (rawCellKind B) hr
      cases right <;>
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;>
        omega
    · rcases j with j | j
      · rcases j with ⟨f', k, j⟩
        cases right
        · right
          exact ⟨f', k, j, otherTerminal, rfl⟩
        · have hk := congrArg (rawCellKind B) hr
          norm_num [rawCellKind, rawPoint, glueSide, glueRight,
            rawSquare, rawCapTriangle] at hk
          omega
      · rcases j with j | j
        · rcases j with ⟨f', k⟩
          have hk := congrArg (rawCellKind B) hr
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawCapTriangle] at hk <;>
            omega
        · rcases j with ⟨v, side⟩
          cases right
          · have hv := congrArg (rawSquareVertex B) hr
            simp [rawSquareVertex, rawPoint, glueSide, glueLeft,
              rawSquare] at hv
            exact False.elim
              (v.property
                (FaceCycles.facePerm B.rotationSystem (d : G.Dart))
                hv.symm)
          · have hk := congrArg (rawCellKind B) hr
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawSquare, rawIsolatedCap] at hk
            omega

/-- Relative to a fixed positive square-cap endpoint, every two distinct
endpoint flags at the same raw square corner are equal. -/
theorem endpointFlag_eq_of_rawPoint_eq_squareCap_of_ne
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool)
    (q r : EndpointFlag B)
    (hq :
      rawPoint B q =
        rawPoint B (squareCapFlag B f d i terminal))
    (hr :
      rawPoint B r =
        rawPoint B (squareCapFlag B f d i terminal))
    (hqne : q ≠ squareCapFlag B f d i terminal)
    (hrne : r ≠ squareCapFlag B f d i terminal) :
    q = r := by
  rcases endpointFlag_at_squareCap_cases
      B d i terminal q hq with
      ⟨k, kt, rfl⟩ | ⟨f', e, j, jt, rfl⟩
  · rcases endpointFlag_at_squareCap_cases
      B d i terminal r hr with
      ⟨l, lt, rfl⟩ | ⟨f'', e', j', jt', rfl⟩
    · exact
        (attach_eq_of_common_squareCap
          B k l kt lt d i terminal hq hr)
    · exfalso
      rcases squareCapFlag_eq_or_adjacent
          B d e' i j' terminal jt'
          hr with heq | hadj
      · exact hrne heq
      · exact no_capAdjacent_of_attach
          B k kt d e' i j' terminal jt' hq hadj.1 hadj.2
  · rcases endpointFlag_at_squareCap_cases
      B d i terminal r hr with
      ⟨l, lt, rfl⟩ | ⟨f'', e', j', jt', rfl⟩
    · exfalso
      rcases squareCapFlag_eq_or_adjacent
          B d e i j terminal jt
          hq with heq | hadj
      · exact hqne heq
      · exact no_capAdjacent_of_attach
          B l lt d e i j terminal jt hr hadj.1 hadj.2
    · rcases squareCapFlag_eq_or_adjacent
          B d e i j terminal jt hq with heq | hadj
      · exact False.elim (hqne heq)
      · rcases squareCapFlag_eq_or_adjacent
            B d e' i j' terminal jt' hr with heq' | hadj'
        · exact False.elim (hrne heq')
        · rcases capEndpointAdjacent_unique
              i j j' terminal jt jt' hadj.1 hadj'.1 with
            ⟨hjj', hjtt'⟩
          have hee' : (e : G.Dart) = (e' : G.Dart) :=
            hadj.2.trans hadj'.2.symm
          have hff : f' = f'' := by
            calc
              f' = B.rotationSystem.faceOf (e : G.Dart) :=
                e.property.symm
              _ = B.rotationSystem.faceOf (e' : G.Dart) :=
                congrArg _ hee'
              _ = f'' := e'.property
          subst f''
          have hee : e = e' := Subtype.ext hee'
          subst e'
          have hjj : j = j' := Subtype.ext hjj'
          subst j'
          subst jt'
          rfl

set_option maxHeartbeats 800000 in
/-- Every positive square-cap endpoint has its explicitly adjacent second
flag. -/
theorem exists_otherFlag_at_squareCap
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    ∃ r : EndpointFlag B,
      r ≠ squareCapFlag B f d i terminal ∧
      rawPoint B r = rawPoint B (squareCapFlag B f d i terminal) := by
  have hwrap := positiveSquareSegment_wrap B i
  rcases i with ⟨i, hi0, hpos⟩
  fin_cases i
  · exact False.elim (hi0 rfl)
  · exact False.elim (segmentLength_one_not_pos B d hpos)
  · cases terminal
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentTwo B d hwrap) false ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentTwo B d hwrap) false)
      refine
        ⟨squareAttachFlag B (G.reverseDart (d : G.Dart)) false,
          ?_, rawPoint_segmentTwo_start B d hwrap⟩
      intro h
      have hj := congrArg (fun z : EndpointFlag B => z.1) h
      simp [squareAttachFlag, squareCapFlag] at hj
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentTwo B d hwrap) true ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentTwo B d hwrap) true)
      refine
        ⟨squareCapFlag B f d (segmentThree B d hwrap) false,
          ?_, (rawPoint_segmentTwo_end_eq_three_start
            B d hwrap).symm⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
  · cases terminal
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentThree B d hwrap) false ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentThree B d hwrap) false)
      refine
        ⟨squareCapFlag B f d (segmentTwo B d hwrap) true,
          ?_, rawPoint_segmentTwo_end_eq_three_start B d hwrap⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentThree B d hwrap) true ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentThree B d hwrap) true)
      refine
        ⟨squareCapFlag B f d (segmentFour B d hwrap) false,
          ?_, (rawPoint_segmentThree_end_eq_four_start
            B d hwrap).symm⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
  · cases terminal
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentFour B d hwrap) false ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentFour B d hwrap) false)
      refine
        ⟨squareCapFlag B f d (segmentThree B d hwrap) true,
          ?_, rawPoint_segmentThree_end_eq_four_start B d hwrap⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ r, r ≠
            squareCapFlag B f d (segmentFour B d hwrap) true ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d (segmentFour B d hwrap) true)
      by_cases hfive : 0 < segmentLength B d 5
      · refine
          ⟨squareCapFlag B f d
              ⟨5, by decide, hfive⟩ false,
            ?_, (rawPoint_segmentFour_end_eq_five_start
              B d hwrap hfive).symm⟩
        intro h
        have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
        simp [squareCapFlag] at ht
      · refine
          ⟨squareAttachFlag B
              (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true,
            ?_, (rawPoint_segmentFour_end_of_five_zero
              B d hwrap hfive).symm⟩
        intro h
        have hj := congrArg (fun z : EndpointFlag B => z.1) h
        simp [squareAttachFlag, squareCapFlag] at hj
  · cases terminal
    · change
        ∃ r, r ≠
            squareCapFlag B f d
              ⟨5, hi0, hpos⟩ false ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ false)
      refine
        ⟨squareCapFlag B f d (segmentFour B d hwrap) true,
          ?_, rawPoint_segmentFour_end_eq_five_start
            B d hwrap hpos⟩
      intro h
      have ht := congrArg (fun z : EndpointFlag B => z.2.2) h
      simp [squareCapFlag] at ht
    · change
        ∃ r, r ≠
            squareCapFlag B f d
              ⟨5, hi0, hpos⟩ true ∧
          rawPoint B r =
            rawPoint B
              (squareCapFlag B f d ⟨5, hi0, hpos⟩ true)
      refine
        ⟨squareAttachFlag B
            (FaceCycles.facePerm B.rotationSystem (d : G.Dart)) true,
          ?_, (rawPoint_segmentFive_end B d hwrap hpos).symm⟩
      intro h
      have hj := congrArg (fun z : EndpointFlag B => z.1) h
      simp [squareAttachFlag, squareCapFlag] at hj

/-- A chosen second flag at a positive square-cap endpoint. -/
noncomputable def otherSquareCapFlag
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    EndpointFlag B :=
  Classical.choose (exists_otherFlag_at_squareCap B d i terminal)

theorem otherSquareCapFlag_ne
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    otherSquareCapFlag B d i terminal ≠
      squareCapFlag B f d i terminal :=
  (Classical.choose_spec
    (exists_otherFlag_at_squareCap B d i terminal)).1

theorem rawPoint_otherSquareCapFlag
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    rawPoint B (otherSquareCapFlag B d i terminal) =
      rawPoint B (squareCapFlag B f d i terminal) :=
  (Classical.choose_spec
    (exists_otherFlag_at_squareCap B d i terminal)).2

noncomputable def squareCapCornerRay
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal side : Bool) :
    SectorRay B (incidentOfFlag B (squareCapFlag B f d i terminal)) :=
  if side then
    ⟨otherSquareCapFlag B d i terminal,
      rawPoint_otherSquareCapFlag B d i terminal⟩
  else
    ⟨squareCapFlag B f d i terminal, rfl⟩

noncomputable def squareCapCornerRayEquivBool
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    SectorRay B
      (incidentOfFlag B (squareCapFlag B f d i terminal)) ≃ Bool := by
  classical
  refine
    { toFun := fun r =>
        if r.1 = squareCapFlag B f d i terminal then false else true
      invFun := squareCapCornerRay B d i terminal
      left_inv := ?_
      right_inv := ?_ }
  · intro r
    by_cases h : r.1 = squareCapFlag B f d i terminal
    · have hr :
          r = ⟨squareCapFlag B f d i terminal, rfl⟩ :=
        Subtype.ext h
      subst r
      simp [squareCapCornerRay]
    · have heq :
          r.1 = otherSquareCapFlag B d i terminal :=
        endpointFlag_eq_of_rawPoint_eq_squareCap_of_ne
          B d i terminal r.1
            (otherSquareCapFlag B d i terminal)
          r.property
          (rawPoint_otherSquareCapFlag B d i terminal)
          h (otherSquareCapFlag_ne B d i terminal)
      have hr :
          r =
            ⟨otherSquareCapFlag B d i terminal,
              rawPoint_otherSquareCapFlag B d i terminal⟩ :=
        Subtype.ext heq
      subst r
      simp [squareCapCornerRay,
        otherSquareCapFlag_ne B d i terminal]
  · intro side
    cases side
    · simp [squareCapCornerRay]
    · simp [squareCapCornerRay,
        otherSquareCapFlag_ne B d i terminal]

theorem card_sectorRay_incident_squareCapFlag
    (B : RibbonBlueprint G)
    {f : B.rotationSystem.Face}
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d)
    (terminal : Bool) :
    Fintype.card
        (SectorRay B
          (incidentOfFlag B (squareCapFlag B f d i terminal))) = 2 := by
  rw [Fintype.card_congr
    (squareCapCornerRayEquivBool B d i terminal)]
  decide

private theorem card_sectorRay_of_representative
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : Sector B u)
    (p : EndpointFlag B)
    (hp : rawPoint B p = x.1)
    (hcard :
      Fintype.card
          (SectorRay B (incidentOfFlag B p)) = 2) :
    Fintype.card (SectorRay B x) = 2 := by
  have hu :
      u = Quotient.mk (endpointSetoid B) p := by
    apply injective_vertexPoint B
    calc
      vertexPoint B u = quotientMap B x.1 := x.property.2.symm
      _ = quotientMap B (rawPoint B p) :=
        congrArg (quotientMap B) hp.symm
      _ = vertexPoint B
          (Quotient.mk (endpointSetoid B) p) := rfl
  subst u
  have hx : x = incidentOfFlag B p := by
    apply Subtype.ext
    exact hp.symm
  subst x
  exact hcard

/-- Every incident raw endpoint in a vertex-square cell has exactly two
rays, including both non-isolated ribbon vertices and isolated squares. -/
theorem card_sectorRay_of_eq_rawSquare
    (B : RibbonBlueprint G)
    {u : EndpointVertex B}
    (x : Sector B u)
    (v : G.Vertex)
    (z : RibbonBandGluing.UnitSquareCell)
    (hx : x.1 = rawSquare B v z) :
    Fintype.card (SectorRay B x) = 2 := by
  have hend : x.1 ∈ Set.range (rawPoint B) := by
    simpa only [range_rawPoint B] using x.property.1
  obtain ⟨q, hq⟩ := hend
  have hsquare : rawPoint B q = rawSquare B v z :=
    hq.trans hx
  rcases q with ⟨j, right, terminal⟩
  rcases j with d | j
  · cases right
    · apply card_sectorRay_of_representative B x
          (squareAttachFlag B d terminal)
      · simpa only [squareAttachFlag] using hq
      · exact
          card_sectorRay_incident_squareAttachFlag B d terminal
    · have hk := congrArg (rawCellKind B) hsquare
      norm_num [rawCellKind, rawPoint, glueSide, glueRight,
        rawSquare, rawBand] at hk
  · rcases j with j | j
    · rcases j with ⟨f, d⟩
      have hk := congrArg (rawCellKind B) hsquare
      cases right <;>
        norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
          glueRight, rawSquare, rawBand, rawCapTriangle] at hk <;>
        omega
    · rcases j with j | j
      · rcases j with ⟨f, d, i⟩
        cases right
        · apply card_sectorRay_of_representative B x
              (squareCapFlag B f d i terminal)
          · simpa only [squareCapFlag] using hq
          · exact card_sectorRay_incident_squareCapFlag
              B d i terminal
        · have hk := congrArg (rawCellKind B) hsquare
          norm_num [rawCellKind, rawPoint, glueSide, glueRight,
            rawSquare, rawCapTriangle] at hk
          omega
      · rcases j with j | j
        · rcases j with ⟨f, d⟩
          have hk := congrArg (rawCellKind B) hsquare
          cases right <;>
            norm_num [rawCellKind, rawPoint, glueSide, glueLeft,
              glueRight, rawSquare, rawCapTriangle] at hk <;>
            omega
        · rcases j with ⟨w, side⟩
          cases right
          · apply card_sectorRay_of_representative B x
                (_root_.SdpBounds.PolygonalEndpointIsolatedRays.isolatedFlag
                  B w false side terminal)
            · simpa only [
                _root_.SdpBounds.PolygonalEndpointIsolatedRays.isolatedFlag]
                using hq
            · exact
                _root_.SdpBounds.PolygonalEndpointIsolatedRays.card_sectorRay_incident_isolatedSquareFlag
                    B w side terminal
          · have hk := congrArg (rawCellKind B) hsquare
            norm_num [rawCellKind, rawPoint, glueSide, glueRight,
              rawSquare, rawIsolatedCap] at hk
            omega

/-- The completed raw-cell incidence computation: every polygon sector at
every quotient endpoint has exactly two boundary rays. -/
theorem twoRaysPerSector
    (B : RibbonBlueprint G) :
    TwoRaysPerSector B := by
  intro u x
  rcases x with ⟨x, hx⟩
  rcases x with square | rest
  · rcases square with ⟨v, z⟩
    exact card_sectorRay_of_eq_rawSquare B ⟨_, hx⟩ v z rfl
  · rcases rest with band | rest
    · rcases band with ⟨e, z⟩
      exact
        PolygonalEndpointBandRays.card_sectorRay_of_eq_rawBand
          B ⟨_, hx⟩ e z rfl
    · rcases rest with cap | isolated
      · rcases cap with ⟨f, d, z⟩
        exact
          PolygonalEndpointCapRays.card_sectorRay_of_eq_rawCapTriangle
            B ⟨_, hx⟩ f d z rfl
      · rcases isolated with ⟨v, z⟩
        exact
          _root_.SdpBounds.PolygonalEndpointIsolatedRays.card_sectorRay_of_eq_rawIsolatedCap
              B ⟨_, hx⟩ v z rfl
end PolygonalEndpointSquareRays
end SdpBounds
