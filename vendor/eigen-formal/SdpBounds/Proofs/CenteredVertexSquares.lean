import SdpBounds.Proofs.CenteredLowPole
import SdpBounds.Proofs.HerschConformal
import SdpBounds.Proofs.VertexSquareMeasure

/-!
# Centering the low-pole map on the vertex squares

This is the exact measure-theoretic specialization used by the graph proof.
The atomless probability measure is the normalized sum of areas on the
embedded vertex squares.  The Hersch conclusion is converted, without a
normalization ambiguity, to the finite identity that the square averages
sum to zero.
-/

open scoped BigOperators Manifold ContDiff Topology RealInnerProductSpace

namespace SdpBounds
namespace CenteredVertexSquares

open Jacobians Jacobians.Dolbeault MeasureTheory
open CenteredLowPole Hersch VertexSquareMeasure

variable {G : Multigraph}
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSingletonClass X]

private theorem continuous_centeredSphereMap
    (q : MeromorphicFunction X) (a : Sphere3)
    (ha : Multigraph.normSq a < 1) :
    Continuous (fun x => transform a (sphereMap q x)) := by
  let lift : X → Metric.sphere (0 : Sphere3) 1 :=
    fun x => ⟨sphereMap q x, by
      have hx := normSq_sphereMap q x
      change ‖sphereMap q x‖ ^ 2 = 1 at hx
      have hn : ‖sphereMap q x‖ = 1 := by
        nlinarith [norm_nonneg (sphereMap q x)]
      simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hlift : Continuous lift :=
    Continuous.subtype_mk (continuous_sphereMap q) _
  have h :=
    (continuous_sphereTransform a ha).comp hlift
  exact continuous_subtype_val.comp h

/-- A low-pole sphere map centered against precisely the union of the vertex
squares.  The final equality is the graph-theoretic centering identity. -/
theorem exists_centered_lowPole_on_vertexSquares
    [Nonempty G.Vertex]
    (C : VertexSquareMeasure.Charts G X) :
    ∃ (P : X) (q : MeromorphicFunction X) (d : ℕ)
        (a : Sphere3),
      q ∈ linearSystem (X := X)
          (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus X + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (transform a (sphereMap q x)) = 1) ∧
      (∑ v, ∫ p,
        transform a (sphereMap q (C.toFun v p))
          ∂SquareEstimate.squareMeasure) = 0 := by
  let μ : Measure X := C.normalizedMeasure
  letI : IsProbabilityMeasure μ :=
    VertexSquareMeasure.Charts.normalizedMeasure_isProbability C
  letI : NoAtoms μ :=
    VertexSquareMeasure.Charts.normalizedMeasure_noAtoms C
  obtain ⟨P, q, d, a, hq, hnc, hpoles, hd, ha, hunit, hcenter⟩ :=
    CenteredLowPole.exists_centered_sphereMap μ
  let F : X → Sphere3 := fun x => transform a (sphereMap q x)
  have hFcont : Continuous F :=
    continuous_centeredSphereMap q a ha
  have hFint (v : G.Vertex) :
      Integrable F
        (SquareEstimate.squareMeasure.map (C.toFun v)) := by
    apply Integrable.of_bound
      hFcont.measurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      have hx : Multigraph.normSq (F x) = 1 := hunit x
      change ‖F x‖ ^ 2 = 1 at hx
      nlinarith [norm_nonneg (F x)]
  have hsum :
      (∑ v, ∫ p, F (C.toFun v p)
        ∂SquareEstimate.squareMeasure) = 0 := by
    exact
      VertexSquareMeasure.Charts.sum_squareIntegrals_eq_zero_of_integral_eq_zero
        C F hFint hcenter
  exact ⟨P, q, d, a, hq, hnc, hpoles, hd, ha, hunit, hsum⟩

end CenteredVertexSquares
end SdpBounds
