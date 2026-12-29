import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.MultiDigraph
import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.CleanBridge

/-!
# Minimum-congestion multicommodity flow
-/

namespace Formalgo.Algorithms.Flow

/-- Maximum edge load-to-capacity ratio `max_e (∑_i f i e) / cap e` (or `0` if `G` has no
edges). -/
noncomputable def congestion {α β ι R : Type*} [Fintype β] [Fintype ι]
    [AddCommMonoid R] [Div R] [LinearOrder R]
    (G : MultiDigraph α β) (cap : G.edgeSet → R) (f : ι → β → R) : R :=
  open Classical in
  if h : (Finset.univ : Finset G.edgeSet).Nonempty then
    Finset.univ.sup' h fun e => (∑ i, f i e) / cap e
  else 0

/-- Directed multigraph with edge capacities, commodity sources `s`, sinks `t`, demands `d`, and
relative accuracy parameter `ε` (assumed `0 < ε ≤ 1` in the specification). -/
abbrev MinCongestionInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × ℚ

/-- `(1 + ε)`-minimum-congestion `k`-commodity flow with infeasibility detection: whenever `G` is
full, `0 < k`, `0 < ε ≤ 1`, all capacities and demands are positive, and each commodity has
distinct `s i, t i < n`, outputs `none` if no nonnegative flow routes all demands, and
`some ⟨k, m, f⟩` for a flow whose congestion is within `1 + ε` of optimal otherwise. -/
def minCongestionFlow : IOSpec MinCongestionInput (Option (Σ k m, Fin k → Fin m → ℚ)) where
  valid
  | ⟨n, m, k, G, cap, s, t, d, ε⟩, output =>
    G.IsFull → 0 < k → 0 < ε → ε ≤ 1 → (∀ e, 0 < cap e) → (∀ i, 0 < d i) →
    ∀ (hs : ∀ i, s i < n) (ht : ∀ i, t i < n), (∀ i, s i ≠ t i) →
      let s i : Fin n := ⟨s i, hs i⟩
      let t i : Fin n := ⟨t i, ht i⟩
      let flow : Optimization (Fin k → Fin m → ℚ) ℚ :=
        { feasible f :=
            (∀ i (e : G.edgeSet), 0 ≤ f i e) ∧
            ∀ i v, G.netIn (fun e => f i e) v =
              (Pi.single (t i) (d i : ℚ) - Pi.single (s i) (d i : ℚ) : Fin n → ℚ) v
          objective := congestion G fun e => (cap e : ℚ) }
      (output = none ∧ ¬ ∃ f, flow.feasible f) ∨
        ∃ f, output = some ⟨k, m, f⟩ ∧ flow.IsMin f ((1 + ε) * ·)

/-- A randomized TD word RAM with `<`, `+`, `−`, `*` and `/` computes a
`(1 + ε)`-minimum-congestion `k`-commodity flow (or reports infeasibility) in
`Õ(k(n + m) / ε)` expected steps (Las Vegas, hiding polylog factors in
`k(n + m) + max(cap, d) + ε.den`). -/
theorem minCongestionFlowInNearLinearTime :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin minCongestionFlow
      (fun ⟨n, m, k, _, cap, _, _, d, ε⟩ =>
        let U := max (⨆ e, cap e) (⨆ i, d i)
        (K * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ b : ℕ)) :=
  LLMUnchecked.Multicommodity.minCongestionFlowBridge minCongestionFlow fun _ _ h => h

end Formalgo.Algorithms.Flow
