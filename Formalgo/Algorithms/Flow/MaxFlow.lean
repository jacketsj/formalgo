import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.MultiDigraph
import Formalgo.Algorithms.Flow.LLMUnchecked.StatementBridge

/-!
# Maximum `s`-`t` flow
-/

namespace Formalgo.Algorithms.Flow

/-- Directed multigraph with integral capacities and source/sink `(n, m, G, cap, s, t)`. -/
abbrev MaxFlowInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × ℕ × ℕ

/-- Exact maximum integral `s`-`t` flow: whenever `G` is full and `s, t < n` are distinct, outputs
an integral flow `f` respecting capacities and flow conservation at every vertex other than `s` and
`t` that maximizes the net flow entering `t`. -/
def maxFlow : IOSpec MaxFlowInput (Σ m, Fin m → ℕ) where
  valid
  | ⟨n, m, G, cap, s, t⟩, output =>
    G.IsFull → ∀ (hs : s < n) (ht : t < n), s ≠ t →
      let s : Fin n := ⟨s, hs⟩
      let t : Fin n := ⟨t, ht⟩
      let flow : Optimization (Fin m → ℕ) ℤ :=
        { feasible f :=
            (∀ e : G.edgeSet, f e ≤ cap e) ∧
            ∀ v, v ≠ s → v ≠ t → G.inflow (fun e => f e) v = G.outflow (fun e => f e) v
          objective f := G.netIn (fun e => (f e : ℤ)) t }
      ∃ f, output = ⟨m, f⟩ ∧ flow.IsMax f

/-- A randomized TD word RAM with `<`, `+`, `−`, `*` and `/` computes an exact maximum integral
`s`-`t` flow in `Õ(n + m)` expected steps (Las Vegas, hiding polylog factors in
`n + m + max cap`). -/
theorem maxFlowInNearLinearTime :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin maxFlow
      (fun ⟨n, m, _, cap, _⟩ =>
        let U := ⨆ e, cap e
        (K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b : ℕ)) :=
  LLMUnchecked.maxFlowBridge maxFlow fun _ _ h => h

end Formalgo.Algorithms.Flow
