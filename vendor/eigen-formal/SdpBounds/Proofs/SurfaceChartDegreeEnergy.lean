import SdpBounds.Proofs.LowPoleDegreeFibres
import SdpBounds.Proofs.LowPolePushforward
import SdpBounds.Proofs.PlanarCenteredEnergy

/-!
# Degree--energy on disjoint planar surface charts

This file is the global adapter between proper-map degree and the literal
planar cells used by the ribbon construction.  A countable family of
pairwise disjoint surface parameterizations gives an injection from its
tagged coordinate fibre into one fibre of the meromorphic sphere map.
The previously proved finite-sheet theorem then gives one common
`8 * π * degree` energy budget for the whole family.
-/

open scoped Manifold ContDiff Topology ENNReal

namespace SdpBounds
namespace SurfaceChartDegreeEnergy

open Jacobians Jacobians.Dolbeault
open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

/-- The tagged union of all planar chart domains. -/
def taggedDomain {ι : Type*} (U : ι → Set ℂ) :
    Set (ι × ℂ) :=
  {p | p.2 ∈ U p.1}

/-- A family of disjoint surface parameterizations identifies the tagged
fibre of their finite complex representations with distinct points of the
corresponding meromorphic fibre. -/
theorem familyFibre_encard_le_meromorphicFibre
    {ι : Type*}
    (q : MeromorphicFunction X)
    (U : ι → Set ℂ) (φ : ι → ℂ → X)
    (T : ι → ℂ → ℂ)
    (hφinj : Set.InjOn
      (fun p : ι × ℂ => φ p.1 p.2) (taggedDomain U))
    (hcomm : ∀ i z, z ∈ U i →
      q.toRiemannSphere (φ i z) =
        ((T i z : ℂ) : RiemannSphere))
    (y : ℂ) :
    (FiniteSheetArea.familyFibre U T y).encard ≤
      (q.toRiemannSphere ⁻¹'
        {((y : ℂ) : RiemannSphere)}).encard := by
  let lift : ι × ℂ → X := fun p => φ p.1 p.2
  have hmaps : Set.MapsTo lift
      (FiniteSheetArea.familyFibre U T y)
      (q.toRiemannSphere ⁻¹'
        {((y : ℂ) : RiemannSphere)}) := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hcomm p.1 p.2 hp.1, hp.2]
  have hinj : Set.InjOn lift
      (FiniteSheetArea.familyFibre U T y) :=
    hφinj.mono fun _ hp => hp.1
  exact Set.encard_le_encard_of_injOn hmaps hinj

/-- The retained pole count bounds every tagged affine-chart fibre of the
meromorphic function. -/
theorem familyFibre_encard_le_polesCount
    {ι : Type*}
    (q : MeromorphicFunction X)
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (U : ι → Set ℂ) (φ : ι → ℂ → X)
    (T : ι → ℂ → ℂ)
    (hφinj : Set.InjOn
      (fun p : ι × ℂ => φ p.1 p.2) (taggedDomain U))
    (hcomm : ∀ i z, z ∈ U i →
      q.toRiemannSphere (φ i z) =
        ((T i z : ℂ) : RiemannSphere))
    (y : ℂ) :
    (FiniteSheetArea.familyFibre U T y).encard ≤ d := by
  have hdiv : (q.div : Divisor X) ≠ 0 :=
    LowPole.div_ne_zero_of_not_germConstant q hnc
  exact
    (familyFibre_encard_le_meromorphicFibre
      q U φ T hφinj hcomm y).trans
      (LowPoleDegreeFibres.fibre_encard_le_polesCount
        q hdiv d hpoles ((y : ℂ) : RiemannSphere))

/-- Exact global degree--energy estimate on any countable collection of
disjoint affine surface charts.  `T i` is the finite complex
representation of `q` in the parameterization `φ i`; possible poles are
simply outside these affine target-chart domains and cost no extra
multiplicity. -/
theorem tsum_lintegral_centeredEnergy_le_degree
    {ι : Type*} [Countable ι]
    (q : MeromorphicFunction X)
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : Multigraph.normSq a < 1)
    (U : ι → Set ℂ) (φ : ι → ℂ → X)
    (T : ι → ℂ → ℂ)
    (hU : ∀ i, IsOpen (U i))
    (hT : ∀ i, DifferentiableOn ℂ (T i) (U i))
    (hφinj : Set.InjOn
      (fun p : ι × ℂ => φ p.1 p.2) (taggedDomain U))
    (hcomm : ∀ i z, z ∈ U i →
      q.toRiemannSphere (φ i z) =
        ((T i z : ℂ) : RiemannSphere)) :
    (∑' i, ∫⁻ z in U i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (T i z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  apply PlanarCenteredEnergy.tsum_lintegral_coordinateEnergy_le
    U T d a hU hT ha
  exact familyFibre_encard_le_polesCount
    q hnc d hpoles U φ T hφinj hcomm

end SurfaceChartDegreeEnergy
end SdpBounds
