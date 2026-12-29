import SdpBounds.Proofs.Internal.Multigraph
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Orientable genus certificates

A rotation system is the standard finite encoding of a cellular embedding in
an oriented closed surface.  `rotation` cyclically orders the darts at every
vertex.  The orbits of `reverseDart.trans rotation.symm` are the boundary
circuits capped by faces.  The final field is precisely Euler's formula

`|V| - |E| + |F| = 2 |components| - 2 genus`,

with one additional face for each isolated vertex.
-/

namespace SdpBounds.Multigraph

/-- A finite certificate that a graph has a cellular embedding in an
orientable surface.  `Component` and `Face` are exactly the finite orbit sets
described by `componentOf` and `faceOf`. -/
structure RotationSystem (G : Multigraph) where
  /-- Cyclic order of the darts at each vertex. -/
  rotation : Equiv.Perm G.Dart
  rotation_vertex : ∀ d, G.dartVertex (rotation d) = G.dartVertex d
  rotation_cyclic :
    ∀ d₁ d₂, G.dartVertex d₁ = G.dartVertex d₂ →
      rotation.SameCycle d₁ d₂

  /-- Connected components of the graph. -/
  Component : Type
  componentFintype : Fintype Component
  componentDecidableEq : DecidableEq Component
  componentOf : G.Vertex → Component
  component_surjective : Function.Surjective componentOf
  component_sound : ∀ e, componentOf (G.source e) = componentOf (G.target e)
  component_complete :
    ∀ u v, componentOf u = componentOf v → G.Reachable u v

  /-- Faces of the capped ribbon surface. -/
  Face : Type
  faceFintype : Fintype Face
  faceDecidableEq : DecidableEq Face
  faceOf : G.Dart → Face
  face_surjective : Function.Surjective faceOf
  face_step :
    ∀ d, faceOf (rotation.symm (G.reverseDart d)) = faceOf d
  face_complete :
    ∀ d₁ d₂, faceOf d₁ = faceOf d₂ →
      Equiv.Perm.SameCycle
        (G.reverseDart.trans rotation.symm) d₁ d₂

  /-- Genus determined by Euler's formula. -/
  genus : ℕ
  euler :
    (Fintype.card G.Vertex : ℤ) - Fintype.card G.Edge +
          (Fintype.card Face + G.isolatedCount) =
      2 * Fintype.card Component - 2 * genus

attribute [instance] RotationSystem.componentFintype
  RotationSystem.componentDecidableEq RotationSystem.faceFintype
  RotationSystem.faceDecidableEq

/-- `G` embeds in an orientable surface of genus at most `g`. -/
def EmbeddableInOrientableGenus (G : Multigraph) (g : ℕ) : Prop :=
  ∃ R : RotationSystem G, R.genus ≤ g

end SdpBounds.Multigraph
