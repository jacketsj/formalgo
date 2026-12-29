import SdpBounds.Proofs.LowPole
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Atomlessness of the low-pole map's pushforward

The retained nonconstant meromorphic function has nontrivial divisor by the
compact Liouville theorem.  Its sphere map therefore has finite fibres, so
the pushforward of any atomless measure remains atomless.  This discharges the
measure-theoretic input to Hersch centering.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds.LowPole

open Jacobians Jacobians.Dolbeault MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

theorem div_ne_zero_of_not_germConstant (f : MeromorphicFunction X)
    (hnc : ¬ IsGermConstant f) :
    (f.div : Divisor X) ≠ 0 := by
  intro hdiv
  apply hnc
  apply germ_eq_const_of_mem_linearSystem_zero f
  intro x
  apply untop₀_nonneg_iff.mp
  rw [← MeromorphicFunction.div_apply_eq_untop₀, hdiv]
  simp

theorem pushforward_noAtoms
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace RiemannSphere] [BorelSpace RiemannSphere]
    (μ : Measure X) [NoAtoms μ]
    (f : MeromorphicFunction X) (hnc : ¬ IsGermConstant f) :
    NoAtoms (μ.map f.toRiemannSphere) := by
  have hdiv := div_ne_zero_of_not_germConstant f hnc
  have hmeas : Measurable f.toRiemannSphere :=
    f.contMDiff_toRiemannSphere.continuous.measurable
  constructor
  intro w
  rw [Measure.map_apply hmeas (measurableSet_singleton w)]
  exact (Jacobians.ProperMapDegreeSheets.fibre_finite_of_div_ne_zero
    f hdiv w).measure_zero μ

end SdpBounds.LowPole
