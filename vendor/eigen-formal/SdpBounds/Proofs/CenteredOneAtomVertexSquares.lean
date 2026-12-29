import SdpBounds.Proofs.CenteredLowPole
import SdpBounds.Proofs.HerschOneAtom
import SdpBounds.Proofs.VertexSquareMeasure

/-!
# Centering vertex squares together with one external atom

This is the exact Hersch statement needed for a dominant connected
component.  The normalized square-area cloud on that component is
atomless.  All vertices outside the component are represented by one
unit-vector atom, whose multiplicity is strictly smaller than the number
of vertices inside the component.
-/

open scoped BigOperators Manifold ContDiff Topology RealInnerProductSpace

namespace SdpBounds
namespace CenteredOneAtomVertexSquares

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
  exact continuous_subtype_val.comp
    ((continuous_sphereTransform a ha).comp hlift)

/-- A sphere map with its only possible pole prescribed at `P`, centered
against all component squares plus `k` copies of one external unit vector.
The final equation is unnormalized: the square integrals have coefficient
one and the external vector has coefficient exactly `k`. -/
theorem exists_centered_lowPole_plus_atom_at
    [Nonempty G.Vertex]
    (C : VertexSquareMeasure.Charts G X)
    (P : X) (k : ℕ) (hk : k < Fintype.card G.Vertex)
    (z₀ : Sphere3) (hz₀ : Multigraph.normSq z₀ = 1) :
    ∃ (q : MeromorphicFunction X) (d : ℕ)
        (a : Sphere3),
      q ∈ linearSystem (X := X)
          (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus X + 1 ∧
      Multigraph.normSq a < 1 ∧
      (∀ x, Multigraph.normSq
        (transform a (sphereMap q x)) = 1) ∧
      Multigraph.normSq (transform a z₀) = 1 ∧
      (∑ v, ∫ p,
          transform a (sphereMap q (C.toFun v p))
            ∂SquareEstimate.squareMeasure) +
        (k : ℝ) • transform a z₀ = 0 := by
  let μ : Measure X := C.normalizedMeasure
  letI : IsProbabilityMeasure μ :=
    VertexSquareMeasure.Charts.normalizedMeasure_isProbability C
  letI : NoAtoms μ :=
    VertexSquareMeasure.Charts.normalizedMeasure_noAtoms C
  obtain ⟨q, d, hq, hnc, hpoles, hd⟩ :=
    LowPole.exists_nonconstant_degree_le_at P
  let φ : X → Sphere3 := sphereMap q
  have hφ : Measurable φ := (continuous_sphereMap q).measurable
  let ν : Measure Sphere3 := μ.map φ
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hφ.aemeasurable
  letI : NoAtoms ν := sphereMap_pushforward_noAtoms μ q hnc
  have hνsphere :
      ∀ᵐ z ∂ν, Multigraph.normSq z = 1 := by
    have hsmeas :
        MeasurableSet
          {z : Sphere3 | Multigraph.normSq z = 1} := by
      exact (isClosed_eq (by
        unfold Multigraph.normSq
        fun_prop) continuous_const).measurableSet
    apply (ae_map_iff hφ.aemeasurable hsmeas).2
    exact Filter.Eventually.of_forall fun x => normSq_sphereMap q x
  have hm : 0 < Fintype.card G.Vertex :=
    Fintype.card_pos
  obtain ⟨a, ha, _hunitν, hunit₀, hcenter⟩ :=
    exists_centering_parameter_atomless_plus_atom
      ν (Fintype.card G.Vertex) k hm hk z₀ hz₀ hνsphere
  let F : X → Sphere3 :=
    fun x => transform a (sphereMap q x)
  have hunit (x : X) :
      Multigraph.normSq (F x) = 1 :=
    normSq_transform ha (normSq_sphereMap q x)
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
  have htransInt :
      Integrable (transform a) ν :=
    transform_integrable ν ha hνsphere
  have hpull :
      (∫ z, transform a z ∂ν) = ∫ x, F x ∂μ := by
    exact integral_map hφ.aemeasurable
      htransInt.aestronglyMeasurable
  have hexpand :
      (∫ x, F x ∂μ) =
        ((Fintype.card G.Vertex : ENNReal)⁻¹).toReal •
          ∑ v, ∫ p, F (C.toFun v p)
            ∂SquareEstimate.squareMeasure :=
    C.integral_normalizedMeasure F hFint
  have hcoef :
      (Fintype.card G.Vertex : ℝ) *
          ((Fintype.card G.Vertex : ENNReal)⁻¹).toReal = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card G.Vertex ≠ 0))
  rw [hpull, hexpand, smul_smul, hcoef, one_smul] at hcenter
  exact ⟨q, d, a, hq, hnc, hpoles, hd, ha, hunit,
    hunit₀, hcenter⟩

/-- A one-pole sphere map centered against all component squares plus `k`
copies of one external unit vector. -/
theorem exists_centered_lowPole_plus_atom
    [Nonempty G.Vertex]
    (C : VertexSquareMeasure.Charts G X)
    (k : ℕ) (hk : k < Fintype.card G.Vertex)
    (z₀ : Sphere3) (hz₀ : Multigraph.normSq z₀ = 1) :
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
      Multigraph.normSq (transform a z₀) = 1 ∧
      (∑ v, ∫ p,
          transform a (sphereMap q (C.toFun v p))
            ∂SquareEstimate.squareMeasure) +
        (k : ℝ) • transform a z₀ = 0 := by
  let P : X := Classical.choice ‹Nonempty X›
  obtain ⟨q, d, a, hq, hnc, hpoles, hd, ha, hunit,
      hunit₀, hcenter⟩ :=
    exists_centered_lowPole_plus_atom_at C P k hk z₀ hz₀
  exact ⟨P, q, d, a, hq, hnc, hpoles, hd, ha, hunit,
    hunit₀, hcenter⟩

end CenteredOneAtomVertexSquares
end SdpBounds
