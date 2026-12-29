import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.DirectedCuts
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialBridge

/-!
# Directed edge conductance
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts

open Formalgo.DirectedCuts

/-- Directed multigraph with edge capacities `cap`, balance parameter `α`, and additive error
`δ`. -/
abbrev EdgeConductanceInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × ℚ × ℚ

/-- Bicriteria Cheeger-approximate balanced directed edge-conductance cut: whenever `G` is full,
`2 ≤ n`, all capacities and total incident capacities are positive, `0 < α ≤ 1/2`, `0 < δ ≤ 1`,
and at least one `α`-balanced cut exists (vacuous otherwise), outputs a `(β · α)`-balanced cut `S`
whose edge conductance is at most `C · √opt + C · δ` relative to every `α`-balanced cut. -/
def directedEdgeConductance (C β : ℝ) : IOSpec EdgeConductanceInput (Σ n, Set (Fin n)) where
  valid
  | ⟨n, _, G, cap, α, δ⟩, output =>
    G.IsFull → 2 ≤ n → (∀ e, 0 < cap e) → (∀ v, 0 < G.inflow cap v + G.outflow cap v) →
    0 < α → α ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
      let cut : Optimization (Set (Fin n)) ℝ :=
        { feasible S :=
            (α : ℝ) * cutVolume G cap Set.univ ≤
              min (cutVolume G cap S) (cutVolume G cap Sᶜ)
          objective := edgeConductance G cap }
      (∃ T, cut.feasible T) →
        ∃ S, output = ⟨n, S⟩ ∧
          cut.IsMin S
            (fun opt => C * Real.sqrt opt + C * (δ : ℝ))
            (fun S =>
              β * (α : ℝ) * cutVolume G cap Set.univ ≤
                min (cutVolume G cap S) (cutVolume G cap Sᶜ))

/-- For some absolute constants `C, β > 0` and every `c : ℕ`, a randomized TD word RAM with
`<`, `+`, `−`, `*` and `/` computes a Cheeger-approximate balanced directed edge-conductance cut
in `Õ(n + m)` steps (hiding polylog factors in `n + m + U`, where `U = max(max cap, α.den, δ.den)`,
with constants `K, b` depending on `c`) with failure probability at most `(n + m + U + 2)⁻ᶜ`. -/
theorem directedEdgeConductanceInNearLinearTime :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : ℕ, ∃ K b : ℕ,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (directedEdgeConductance C β)
        (fun ⟨n, m, _, cap, α, δ⟩ =>
          let U := max (⨆ e, cap e) (max α.den δ.den)
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b
            successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ c }) :=
  LLMUnchecked.edgeConductanceBridge directedEdgeConductance fun _ _ _ _ h => h

end Formalgo.Algorithms.DirectedSpectralCuts
