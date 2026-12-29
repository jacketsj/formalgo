import SdpBounds.Proofs.HerschExistence
import SdpBounds.Proofs.LowPolePushforward
import SdpBounds.Proofs.StandardSphere

/-!
# The centered low-pole sphere map

This file combines the retained one-pole Riemann-inequality argument with the
proved Hersch lemma.  It constructs the sphere-valued map and proves its
centering identity.  The conformal-energy calculation is kept in the separate
geometric part of the development.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace SdpBounds.CenteredLowPole

open Jacobians Jacobians.Dolbeault MeasureTheory
open SdpBounds.LowPole
open SdpBounds.Hersch

abbrev Sphere3 := StandardSphere.Sphere3

/-- Stereographic identification of the projective line with its unit-vector
model in `ℝ³`. -/
noncomputable def sphereVector (w : RiemannSphere) : Sphere3 :=
  StandardSphere.vector w

theorem continuous_sphereVector : Continuous sphereVector :=
  StandardSphere.continuous_vector

theorem sphereVector_injective : Function.Injective sphereVector := by
  exact StandardSphere.vector_injective

@[simp] theorem norm_sphereVector (w : RiemannSphere) :
    ‖sphereVector w‖ = 1 := by
  exact StandardSphere.norm_vector w

@[simp] theorem normSq_sphereVector (w : RiemannSphere) :
    Multigraph.normSq (sphereVector w) = 1 := by
  simp only [Multigraph.normSq, norm_sphereVector, one_pow]

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

/-- The Euclidean sphere realization of a meromorphic map. -/
noncomputable def sphereMap (f : MeromorphicFunction X) : X → Sphere3 :=
  fun x => sphereVector (f.toRiemannSphere x)

theorem continuous_sphereMap (f : MeromorphicFunction X) :
    Continuous (sphereMap f) :=
  continuous_sphereVector.comp
    f.contMDiff_toRiemannSphere.continuous

@[simp] theorem normSq_sphereMap (f : MeromorphicFunction X) (x : X) :
    Multigraph.normSq (sphereMap f x) = 1 :=
  normSq_sphereVector _

/-- A Hersch postcomposition of the meromorphic sphere map is continuous
on the whole compact surface, including poles. -/
theorem continuous_centeredSphereMap
    (f : MeromorphicFunction X) (a : Sphere3)
    (ha : Multigraph.normSq a < 1) :
    Continuous (fun x => transform a (sphereMap f x)) := by
  let lift : X → Metric.sphere (0 : Sphere3) 1 :=
    fun x => ⟨sphereMap f x, by
      have hx := normSq_sphereMap f x
      change ‖sphereMap f x‖ ^ 2 = 1 at hx
      have hn : ‖sphereMap f x‖ = 1 := by
        nlinarith [norm_nonneg (sphereMap f x)]
      simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hlift : Continuous lift :=
    Continuous.subtype_mk (continuous_sphereMap f) _
  exact continuous_subtype_val.comp
    ((continuous_sphereTransform a ha).comp hlift)

/-- Postcomposing a nonconstant meromorphic function with the injective
sphere realization preserves atomlessness of its pushforward. -/
theorem sphereMap_pushforward_noAtoms
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [NoAtoms μ]
    (f : MeromorphicFunction X) (hnc : ¬ IsGermConstant f) :
    NoAtoms (μ.map (sphereMap f)) := by
  have hmeas : Measurable (sphereMap f) :=
    (continuous_sphereMap f).measurable
  have hdiv := div_ne_zero_of_not_germConstant f hnc
  constructor
  intro z
  rw [Measure.map_apply hmeas (measurableSet_singleton z)]
  by_cases hne : (sphereMap f ⁻¹' ({z} : Set Sphere3)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub :
        sphereMap f ⁻¹' ({z} : Set Sphere3) ⊆
          f.toRiemannSphere ⁻¹' {f.toRiemannSphere x} := by
      intro y hy
      have hyz : sphereMap f y = z := by simpa using hy
      have hxz : sphereMap f x = z := by simpa using hx
      have heq :
          sphereVector (f.toRiemannSphere y) =
            sphereVector (f.toRiemannSphere x) := hyz.trans hxz.symm
      simpa using sphereVector_injective heq
    exact ((Jacobians.ProperMapDegreeSheets.fibre_finite_of_div_ne_zero
      f hdiv (f.toRiemannSphere x)).subset hsub).measure_zero μ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Low-pole map at a prescribed possible pole, degree bound, explicit
Hersch parameter, unit-sphere constraint, and the exact centered integral. -/
theorem exists_centered_sphereMap_at
    [MeasurableSpace X] [BorelSpace X]
    (P : X) (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] :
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
      (∫ x, transform a (sphereMap q x) ∂μ) = 0 := by
  obtain ⟨q, d, hq, hnc, hpoles, hd⟩ :=
    exists_nonconstant_degree_le_at P
  let φ : X → Sphere3 := sphereMap q
  have hφ : Measurable φ := (continuous_sphereMap q).measurable
  let ν : Measure Sphere3 := μ.map φ
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hφ.aemeasurable
  letI : NoAtoms ν := sphereMap_pushforward_noAtoms μ q hnc
  have hνsphere : ∀ᵐ z ∂ν, Multigraph.normSq z = 1 := by
    have hsmeas :
        MeasurableSet {z : Sphere3 | Multigraph.normSq z = 1} := by
      exact (isClosed_eq (by
        unfold Multigraph.normSq
        fun_prop) continuous_const).measurableSet
    apply (ae_map_iff hφ.aemeasurable hsmeas).2
    exact Filter.Eventually.of_forall fun x => normSq_sphereMap q x
  obtain ⟨a, ha, hmean⟩ :=
    exists_centering_parameter ν hνsphere
  have hunit (x : X) :
      Multigraph.normSq (transform a (sphereMap q x)) = 1 :=
    normSq_transform ha (normSq_sphereMap q x)
  have htransInt :=
    transform_integrable ν ha hνsphere
  have hpull :
      (∫ z, transform a z ∂ν) =
        ∫ x, transform a (sphereMap q x) ∂μ := by
    exact integral_map hφ.aemeasurable htransInt.aestronglyMeasurable
  refine ⟨q, d, a, hq, hnc, hpoles, hd, ha, hunit, ?_⟩
  rw [← hpull]
  exact hmean

/-- Low-pole map, degree bound, explicit Hersch parameter, unit-sphere
constraint, and the exact centered integral. -/
theorem exists_centered_sphereMap
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] :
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
      (∫ x, transform a (sphereMap q x) ∂μ) = 0 := by
  let P : X := Classical.choice ‹Nonempty X›
  obtain ⟨q, d, a, hq, hnc, hpoles, hd, ha, hunit, hcenter⟩ :=
    exists_centered_sphereMap_at P μ
  exact ⟨P, q, d, a, hq, hnc, hpoles, hd, ha, hunit, hcenter⟩

end SdpBounds.CenteredLowPole
