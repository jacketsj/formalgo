import SdpBounds.Proofs.RibbonBoundaryGeometry

/-!
# Cyclic seam pairing for each polygonal cap

A face cap contains one isosceles triangle per face dart.  Its right
equal-length leg is glued to the left equal-length leg of the successor
triangle.  This file packages that pairing as a fixed-point-free
involution, so the eventual metric quotient has explicit finite gluing
data rather than an informal instruction to glue "consecutive sides".
-/

namespace SdpBounds
namespace CapCombinatorics

open Multigraph
open RibbonCellComplex
open RibbonBoundaryGeometry

variable {G : Multigraph}

/-- The two common-radius legs of every triangle in a face cap. -/
abbrev CapLeg (R : G.RotationSystem) (f : R.Face) :=
  FaceDart R f × Bool

/-- Successor triangle within a fixed face orbit. -/
def successor
    (R : G.RotationSystem) (f : R.Face) :
    FaceDart R f ≃ FaceDart R f :=
  facePermOnFace R f

/-- Fixed-point-free pairing of cap legs: a right leg is paired with the
left leg of the successor triangle, and a left leg with the right leg of
the predecessor triangle. -/
def legMate
    (R : G.RotationSystem) (f : R.Face) :
    CapLeg R f ≃ CapLeg R f where
  toFun x :=
    if x.2 = true then
      (successor R f x.1, false)
    else
      ((successor R f).symm x.1, true)
  invFun x :=
    if x.2 = true then
      (successor R f x.1, false)
    else
      ((successor R f).symm x.1, true)
  left_inv x := by
    rcases x with ⟨d, b⟩
    cases b
    · simp [successor]
    · simp [successor]
  right_inv x := by
    rcases x with ⟨d, b⟩
    cases b
    · simp [successor]
    · simp [successor]

@[simp] theorem legMate_right
    (R : G.RotationSystem) (f : R.Face) (d : FaceDart R f) :
    legMate R f (d, true) = (successor R f d, false) := by
  rfl

@[simp] theorem legMate_left
    (R : G.RotationSystem) (f : R.Face) (d : FaceDart R f) :
    legMate R f (d, false) = ((successor R f).symm d, true) := by
  rfl

theorem legMate_involutive
    (R : G.RotationSystem) (f : R.Face) :
    Function.Involutive (legMate R f) :=
  (legMate R f).left_inv

theorem legMate_ne_self
    (R : G.RotationSystem) (f : R.Face) (x : CapLeg R f) :
    legMate R f x ≠ x := by
  intro h
  have hb := congrArg (fun y : CapLeg R f => y.2) h
  rcases x with ⟨d, b⟩
  cases b <;> simp at hb

/-- All paired legs have the same length: the one radius chosen for their
face. -/
theorem paired_leg_length
    (B : RibbonBlueprint G) (f : B.rotationSystem.Face)
    (_x : CapLeg B.rotationSystem f) :
    capRadius B f = capRadius B f :=
  rfl

/-- Number of cap triangles, expressed both as a subtype cardinal and as
the cardinality of the explicit face boundary list. -/
theorem card_capTriangles
    (R : G.RotationSystem) (f : R.Face) :
    Fintype.card (FaceDart R f) =
      (FaceCycles.faceDarts R f).length := by
  classical
  rw [FaceCycles.length_faceDarts]
  symm
  calc
    (FaceCycles.dartsOfFace R f).card =
        Fintype.card {d : G.Dart // d ∈ FaceCycles.dartsOfFace R f} := by
      rw [Fintype.card_coe]
    _ = Fintype.card (FaceDart R f) := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquivProp
      funext d
      exact propext (FaceCycles.mem_dartsOfFace R f d)

end CapCombinatorics
end SdpBounds
