import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.MultiDigraph
import Formalgo.Algorithms.Flow.LLMUnchecked.StatementBridge

/-!
# Minimum-cost flow
-/

namespace Formalgo.Algorithms.Flow

/-- Directed multigraph with integral capacities, signed costs, and vertex demands
`(n, m, G, cap, cost, dem)`. -/
abbrev MinCostFlowInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × (G.edgeSet → ℤ) × (Fin n → ℤ)

/-- Exact integral minimum-cost flow with infeasibility detection: whenever `G` is full, outputs
`none` if no feasible integral flow satisfies all capacities and vertex demands
(`netIn f v = dem v`, positive for sinks receiving flow and negative for sources), and
`some ⟨m, f⟩` for a feasible integral flow minimizing `∑_e cost e * f e` otherwise. -/
def minCostFlow : IOSpec MinCostFlowInput (Option (Σ m, Fin m → ℕ)) where
  valid
  | ⟨_, m, G, cap, cost, dem⟩, output =>
    G.IsFull →
      let flow : Optimization (Fin m → ℕ) ℤ :=
        { feasible f :=
            (∀ e : G.edgeSet, f e ≤ cap e) ∧
            ∀ v, G.netIn (fun e => (f e : ℤ)) v = dem v
          objective f := open Classical in ∑ e : G.edgeSet, cost e * f e }
      (output = none ∧ ¬ ∃ f, flow.feasible f) ∨
        ∃ f, output = some ⟨m, f⟩ ∧ flow.IsMin f

/-- A randomized TD word RAM with `<`, `+`, `−`, `*` and `/` computes an exact integral
minimum-cost flow (or reports infeasibility) in `Õ(n + m)` expected steps (Las Vegas, hiding
polylog factors in `n + m + max(|cap|, |cost|, |dem|)`). -/
theorem minCostFlowInNearLinearTime :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin minCostFlow
      (fun ⟨n, m, _, cap, cost, dem⟩ =>
        let U := max (⨆ e, cap e)
          (max (⨆ e, (cost e).natAbs) (⨆ v, (dem v).natAbs))
        (K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b : ℕ)) :=
  LLMUnchecked.exactMinCostBridge minCostFlow fun _ _ h => h

end Formalgo.Algorithms.Flow
