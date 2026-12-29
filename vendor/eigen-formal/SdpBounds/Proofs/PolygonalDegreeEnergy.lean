import SdpBounds.Proofs.PolygonalEnergyCells
import SdpBounds.Proofs.PolygonalStripEnergyCells
import SdpBounds.Proofs.SurfaceChartDegreeEnergy

/-!
# Degree--energy bounds on the literal polygonal cell families

The vertex-square family and the collar--band--collar strip family overlap,
so they must be charged to the whole-surface energy in two separate
applications of the area formula.  This file makes those two applications
exact.

No atlas or finite meromorphic representation is postulated here.  The
consumer supplies the actual finite complex representations `T` on the
displayed open domains and proves their commutation with the meromorphic
sphere map.  Pairwise disjointness is no longer an input: it follows from
the literal quotient calculations in `PolygonalEnergyCells` and
`PolygonalStripEnergyCells`.
-/

open scoped Manifold ContDiff Topology ENNReal

namespace SdpBounds
namespace PolygonalDegreeEnergy

open Jacobians Jacobians.Dolbeault Set
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Strict planar domain of a component vertex square. -/
noncomputable def squareDomain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) : Set ℂ :=
  PolygonalEnergyCells.domain B c (Sum.inl v)

/-- Strict square parameterization into the component surface. -/
noncomputable def squareParameterization
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) (z : ℂ) :
    ComponentSurface B c :=
  PolygonalEnergyCells.parameterization B c (Sum.inl v) z

theorem isOpen_squareDomain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) :
    IsOpen (squareDomain B c v) :=
  PolygonalEnergyCells.isOpen_domain B c (Sum.inl v)

/-- All strict component squares are mutually disjoint in the quotient. -/
theorem squareParameterization_injOn
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Set.InjOn
      (fun p : ComponentVertex B c × ℂ =>
        squareParameterization B c p.1 p.2)
      (SurfaceChartDegreeEnergy.taggedDomain (squareDomain B c)) := by
  intro p hp q hq hpq
  let P : PolygonalEnergyCells.EnergyCell B c × ℂ :=
    (Sum.inl p.1, p.2)
  let Q : PolygonalEnergyCells.EnergyCell B c × ℂ :=
    (Sum.inl q.1, q.2)
  have hP :
      P ∈ {r | r.2 ∈ PolygonalEnergyCells.domain B c r.1} := hp
  have hQ :
      Q ∈ {r | r.2 ∈ PolygonalEnergyCells.domain B c r.1} := hq
  have hPQ :=
    PolygonalEnergyCells.parameterization_injOn B c hP hQ hpq
  change (Sum.inl p.1, p.2) = (Sum.inl q.1, q.2) at hPQ
  have hfst : (Sum.inl p.1 : EnergyCell B c) = Sum.inl q.1 :=
    congrArg (fun x : EnergyCell B c × ℂ => x.1) hPQ
  have hsnd : p.2 = q.2 :=
    congrArg (fun x : EnergyCell B c × ℂ => x.2) hPQ
  exact Prod.ext (Sum.inl.inj hfst) hsnd

/-- One exact `8πd` budget for all strict component vertex squares. -/
theorem square_lintegral_le_degree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : Multigraph.normSq a < 1)
    (T : ComponentVertex B c → ℂ → ℂ)
    (hT :
      ∀ v, DifferentiableOn ℂ (T v) (squareDomain B c v))
    (hcomm :
      ∀ v z, z ∈ squareDomain B c v →
        q.toRiemannSphere (squareParameterization B c v z) =
          ((T v z : ℂ) : RiemannSphere)) :
    (∑' v, ∫⁻ z in squareDomain B c v,
        ENNReal.ofReal (Complex.normSq (deriv (T v) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (T v z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  letI : Nonempty (ComponentSurface B c) :=
    ⟨PolygonalEnergyCells.basePoint B c⟩
  exact
    SurfaceChartDegreeEnergy.tsum_lintegral_centeredEnergy_le_degree
      q hnc d hpoles a ha
      (squareDomain B c) (squareParameterization B c) T
      (isOpen_squareDomain B c) hT
      (squareParameterization_injOn B c) hcomm

/-- One exact `8πd` budget for the mutually disjoint physical source
collars, middle bands, and target collars of every component edge. -/
theorem strip_lintegral_le_degree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : Multigraph.normSq a < 1)
    (T :
      PolygonalStripEnergyCells.StripCell B c → ℂ → ℂ)
    (hT :
      ∀ i, DifferentiableOn ℂ (T i)
        (PolygonalStripEnergyCells.domain B c i))
    (hcomm :
      ∀ i z, z ∈ PolygonalStripEnergyCells.domain B c i →
        q.toRiemannSphere
            (PolygonalStripEnergyCells.parameterization B c i z) =
          ((T i z : ℂ) : RiemannSphere)) :
    (∑' i, ∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (T i z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  letI : Nonempty (ComponentSurface B c) :=
    ⟨PolygonalEnergyCells.basePoint B c⟩
  exact
    SurfaceChartDegreeEnergy.tsum_lintegral_centeredEnergy_le_degree
      q hnc d hpoles a ha
      (PolygonalStripEnergyCells.domain B c)
      (PolygonalStripEnergyCells.parameterization B c) T
      (PolygonalStripEnergyCells.isOpen_domain B c) hT
      (PolygonalStripEnergyCells.parameterization_injOn B c) hcomm

end PolygonalDegreeEnergy
end SdpBounds
