import SdpBounds.Proofs.RibbonWeights

/-!
# Finite blueprint for the weighted ribbon surface

This file packages the part of Section 3 that is entirely finite.  A rotation
system supplies the cyclic gluing data and its Euler genus; strictly positive
edge widths fit into the unit side available at every vertex.  Each edge has
one dart at each endpoint, so summing dart widths at a vertex is exactly the
weighted degree.
-/

open scoped BigOperators

namespace SdpBounds

open Multigraph

/-- Finite metric and cyclic data from which the polygonal ribbon surface is
assembled. -/
structure RibbonBlueprint (G : Multigraph) where
  rotationSystem : G.RotationSystem
  width : G.EdgeWeight
  width_pos : ∀ e, 0 < width e
  widths_fit : ∀ v, G.weightedDegree width v ≤ 1

namespace RibbonBlueprint

variable {G : Multigraph}

/-- The width attached to a dart is the width of its underlying edge. -/
def dartWidth (B : RibbonBlueprint G) (d : G.Dart) : ℝ :=
  B.width d.1

/-- Every edge contributes exactly one dart at each of its two endpoints. -/
theorem sum_dartWidth_at_vertex
    (B : RibbonBlueprint G) (v : G.Vertex) :
    (∑ d : {d : G.Dart // G.dartVertex d = v}, B.dartWidth d) =
      G.weightedDegree B.width v := by
  classical
  let p : G.Dart → Prop := fun d => G.dartVertex d = v
  let s : Finset G.Dart := Finset.univ.filter p
  have hsub :
      (∑ d ∈ s, B.dartWidth d) =
        ∑ d : {d : G.Dart // p d}, B.dartWidth d := by
    apply Finset.sum_subtype
    intro d
    simp [s, p]
  rw [← hsub]
  change
    (∑ d ∈ s, B.width d.1) =
      ∑ e with G.Incident v e, B.width e
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  change
    (if G.target e = v then B.width e else 0) +
        (if G.source e = v then B.width e else 0) =
      if G.Incident v e then B.width e else 0
  by_cases hs : G.source e = v
  · have ht : G.target e ≠ v := by
      intro htv
      exact G.loopless e (hs.trans htv.symm)
    simp [Multigraph.Incident, hs, ht]
  · by_cases ht : G.target e = v
    · simp [Multigraph.Incident, hs, ht]
    · simp [Multigraph.Incident, hs, ht]

theorem sum_dartWidth_at_vertex_le_one
    (B : RibbonBlueprint G) (v : G.Vertex) :
    (∑ d : {d : G.Dart // G.dartVertex d = v}, B.dartWidth d) ≤ 1 := by
  rw [B.sum_dartWidth_at_vertex]
  exact B.widths_fit v

/-- The Euler genus recorded by the finite blueprint. -/
def genus (B : RibbonBlueprint G) : ℕ :=
  B.rotationSystem.genus

/-- Keeping every edge means the capped ribbon has exactly the genus recorded
by the supplied embedding certificate. -/
theorem genus_le_of_embedding
    (B : RibbonBlueprint G) {g : ℕ}
    (hR : B.rotationSystem.genus ≤ g) :
    B.genus ≤ g :=
  hR

end RibbonBlueprint

/-- Every fractional matching and certified rotation system yield a positive
metric ribbon blueprint.  Empty edge sets are handled separately; otherwise
the padded widths from `RibbonWeights.lean` leave at least one quarter of the
unit side unused. -/
theorem exists_ribbonBlueprint
    {G : Multigraph} {g : ℕ}
    (hemb : G.EmbeddableInOrientableGenus g)
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a) :
    ∃ B : RibbonBlueprint G,
      B.genus ≤ g ∧
      ∀ e, a e ≤ 2 * B.width e := by
  obtain ⟨R, hRg⟩ := hemb
  cases isEmpty_or_nonempty G.Edge with
  | inl hEmpty =>
      let w : G.EdgeWeight := 0
      have hwpos (e : G.Edge) : 0 < w e :=
        isEmptyElim e
      have hwfit (v : G.Vertex) :
          G.weightedDegree w v ≤ 1 := by
        simp [w, Multigraph.weightedDegree]
      let B : RibbonBlueprint G :=
        ⟨R, w, hwpos, hwfit⟩
      refine ⟨B, hRg, ?_⟩
      intro e
      exact isEmptyElim e
  | inr hEdge =>
      letI : Nonempty G.Edge := hEdge
      let B : RibbonBlueprint G :=
        ⟨R, G.paddedWidth a, G.paddedWidth_pos ha,
          G.weightedDegree_paddedWidth_le_one ha⟩
      refine ⟨B, hRg, ?_⟩
      intro e
      exact G.edgeWeight_le_two_mul_paddedWidth ha e

end SdpBounds
