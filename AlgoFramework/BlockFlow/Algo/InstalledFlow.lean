import BlockFlow.Algo.FiniteFlow

/-!
# Fully installed finite-arithmetic solver

Instantiate the finite interface with the measured hierarchy and
numerical retry algorithm. The only requests of the resulting
program are for single binary digits.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Independent BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Finite.Outer
open scoped ENNReal

-- Sketch: The finite graph builder and numerical retry routine
-- furnish the required conditional guarantee at each invocation.
theorem installed_reliable : ProviderFamily.Reliable installedProvider :=
  fun Q h a => Q.installedProvider_correct h a 240

-- Sketch: Instantiate the independent pathwise and probabilistic
-- return theorems with this provider.
theorem finite_flow (a : ℕ) (P : Input) :
    ((finiteFlowM installedProvider a (Check.graph P)).Ensures fun z =>
      ∀ o, Return.result P z.value = some o → P.MaxFlowSolved o) ∧
    Almost (P.finiteFlowLaw installedProvider a)
      (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) :=
  ⟨P.finiteFlowM_sound _ a, P.finiteFlowLaw_almost _ installed_reliable a⟩

end BlockFlow.MaxFlow.Input
