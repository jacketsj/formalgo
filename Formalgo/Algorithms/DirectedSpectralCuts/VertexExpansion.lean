import Formalgo.Core.Code.Graph
import Formalgo.Core.Optimization
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.DirectedCuts
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialBridge

/-!
# Directed vertex expansion
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts

open Formalgo.DirectedCuts

/-- Directed multigraph with vertex weights `w`, balance parameter `α`, and additive error `δ`. -/
abbrev VertexExpansionInput :=
  Σ n m, MultiDigraph (Fin n) (Fin m) × (Fin n → ℕ) × ℚ × ℚ

/-- Bicriteria Cheeger-approximate balanced directed vertex-expansion cut: whenever `G` is full,
`2 ≤ n`, all weights are positive, `0 < α ≤ 1/2`, `0 < δ ≤ 1`, and at least one `α`-balanced cut
exists (vacuous otherwise), outputs a `(β · α)`-balanced cut `S` whose vertex expansion is at most
`C · √(opt · Ξ_π(G)) + C · δ` relative to every `α`-balanced cut. -/
def directedVertexExpansion (C β : ℝ) : IOSpec VertexExpansionInput (Σ n, Set (Fin n)) where
  valid
  | ⟨n, _, G, w, α, δ⟩, output =>
    G.IsFull → 2 ≤ n → (∀ v, 0 < w v) → 0 < α → α ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
      let π := normalizeWeight w
      let cut : Optimization (Set (Fin n)) ℝ :=
        { feasible S := (α : ℝ) ≤ min (mass π S) (mass π Sᶜ)
          objective := vertexExpansion G π }
      (∃ T, cut.feasible T) →
        ∃ S, output = ⟨n, S⟩ ∧
          cut.IsMin S
            (fun opt => C * Real.sqrt (opt * ballEntropy π G.underlying) + C * (δ : ℝ))
            (fun S => β * (α : ℝ) ≤ min (mass π S) (mass π Sᶜ))

/-- For some absolute constants `C, β > 0` and every `c : ℕ`, a randomized TD word RAM with
`<`, `+`, `−`, `*` and `/` computes a Cheeger-approximate balanced directed vertex-expansion cut
in `Õ(n + m)` steps (hiding polylog factors in `n + m + U`, where `U = max(max w, α.den, δ.den)`,
with constants `K, b` depending on `c`) with failure probability at most `(n + m + U + 2)⁻ᶜ`. -/
theorem directedVertexExpansionInNearLinearTime :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : ℕ, ∃ K b : ℕ,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (directedVertexExpansion C β)
        (fun ⟨n, m, _, w, α, δ⟩ =>
          let U := max (⨆ v, w v) (max α.den δ.den)
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b
            successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ c }) :=
  LLMUnchecked.vertexExpansionBridge directedVertexExpansion fun _ _ _ _ h => h

end Formalgo.Algorithms.DirectedSpectralCuts
