import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.MultiDigraph
import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.CleanBridge

/-!
# Maximum-throughput multicommodity flow
-/

namespace Formalgo.Algorithms.Flow

/-- Directed multigraph with edge capacities, commodity sources `s`, sinks `t`, and relative
accuracy parameter `ε` (assumed `0 < ε ≤ 1` in the specification). -/
abbrev MaxMultiflowInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × ℚ

/-- `(1 - ε)`-maximum-throughput `k`-commodity flow: whenever `G` is full, `0 < k`, `0 < ε ≤ 1`,
all capacities are positive, and each commodity has distinct `s i, t i < n`, outputs a nonnegative
capacitated `k`-commodity flow with nonnegative per-commodity throughput whose total throughput is
within `1 - ε` of optimal. -/
def maxMultiflow : IOSpec MaxMultiflowInput (Σ k m, Fin k → Fin m → ℚ) where
  valid
  | ⟨n, m, k, G, cap, s, t, ε⟩, output =>
    G.IsFull → 0 < k → 0 < ε → ε ≤ 1 → (∀ e, 0 < cap e) →
    ∀ (hs : ∀ i, s i < n) (ht : ∀ i, t i < n), (∀ i, s i ≠ t i) →
      let s i : Fin n := ⟨s i, hs i⟩
      let t i : Fin n := ⟨t i, ht i⟩
      let flow : Optimization (Fin k → Fin m → ℚ) ℚ :=
        { feasible f :=
            (∀ i (e : G.edgeSet), 0 ≤ f i e) ∧
            (∀ e : G.edgeSet, ∑ i, f i e ≤ cap e) ∧
            (∀ i v, v ≠ s i → v ≠ t i → G.netIn (fun e => f i e) v = 0) ∧
            ∀ i, 0 ≤ G.netIn (fun e => f i e) (t i)
          objective f := ∑ i, G.netIn (fun e => f i e) (t i) }
      ∃ f, output = ⟨k, m, f⟩ ∧ flow.IsMax f ((1 - ε) * ·)

/-- A randomized TD word RAM with `<`, `+`, `−`, `*` and `/` computes a `(1 - ε)`-maximum
throughput `k`-commodity flow in `Õ(k(n + m) / ε)` expected steps (Las Vegas, hiding polylog
factors in `k(n + m) + max cap + ε.den`). -/
theorem maxMultiflowInNearLinearTime :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin maxMultiflow
      (fun ⟨n, m, k, _, cap, _, _, ε⟩ =>
        let U := ⨆ e, cap e
        (K * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ b : ℕ)) :=
  LLMUnchecked.Multicommodity.maxMultiflowBridge maxMultiflow fun _ _ h => h

end Formalgo.Algorithms.Flow
