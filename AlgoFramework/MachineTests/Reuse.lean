import MachineKit.Derive
import Formalgo.Algorithms.ShortestPaths.Statement
open Formalgo Formalgo.Algorithms.ShortestPaths NNReal
namespace Reuse
derive_machine distances for singleSourceShortestPaths ℕ
derive_machine realDistances for singleSourceShortestPaths ℝ≥0
#machine_check distances
#machine_check realDistances
example :
    ∃ factor, (tdWordRAM [.less, .add, .sub]).SolvableWithin (singleSourceShortestPaths ℕ)
      fun ⟨vertices, graph, _⟩ =>
        factor * (graph.edgeSet.ncard + vertices * Nat.log 2 vertices) + factor := by
  machine_lookup

example :
    ∃ factor, RealRAM.withAddSub.semantics.SolvableWithin (singleSourceShortestPaths ℝ≥0)
      fun ⟨vertices, graph, _⟩ =>
        factor * (graph.edgeSet.ncard + vertices * Nat.log 2 vertices) + factor := by
  machine_lookup

example :
    ∃ factor, (tdWordRAM [.less, .add, .sub]).SolvableWithin (allPairsShortestPaths ℕ)
      fun ⟨vertices, _, _⟩ => factor * vertices ^ 3 + factor := by
  machine_lookup

example :
    ∃ factor, RealRAM.withAddSub.semantics.SolvableWithin (allPairsShortestPaths ℝ≥0)
      fun ⟨vertices, _, _⟩ => factor * vertices ^ 3 + factor := by
  machine_lookup

example (h : False) :
    ∃ factor, RealRAM.withAddSub.semantics.SolvableWithin (allPairsShortestPaths ℝ≥0)
      fun ⟨vertices, _, _⟩ => factor * vertices ^ 2 + factor := by
  fail_if_success machine_lookup
  exact h.elim
end Reuse
