import Formalgo.Core.Code.Graph
import Formalgo.Core.Randomized
import Formalgo.Core.TDWordRAM
import Formalgo.Data.GraphClasses
import Formalgo.Algorithms.GraphSeparators.LLMUnchecked.StatementBridge

/-!
# Near-linear-time balanced vertex separators
Oblivious near-linear-time balanced vertex separator theorems for bounded-genus, minor-free,
induced-minor-free, region-intersection, mixed ball–sphere, `k`-nearest-neighbor, and bounded-ply
ball graphs. In every theorem below, the balance `β > 0` and leading constant `C > 0` are absolute
(independent of graph-class parameters `g`, `h`, `H`, `d`, `k`, `p`).
-/

namespace Formalgo.Algorithms.GraphSeparators

open Formalgo.GraphClasses

/-- Output a vertex subset `S ⊆ Fin n` defining a `β`-balanced partition whenever `2 ≤ n` (so
deleting the smaller of `∂S` and `∂Sᶜ`, of size `sepSize G S`, separates `S` from `Sᶜ` into parts
of size at most `(1 - β) n`) with separator size satisfying `sizeBound`. -/
def balancedSeparator (β : ℝ) (sizeBound : ∀ n, SimpleGraph (Fin n) → ℕ → Prop) :
    IOSpec (Σ n, SimpleGraph (Fin n)) (Σ n, Set (Fin n)) where
  valid
  | ⟨n, G⟩, output =>
    2 ≤ n → ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
      β * n ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
      sizeBound n G (sepSize G S)

/-- For some absolute constants `C, β > 0` and every `c : ℕ`, a randomized TD word RAM with
`<`, `+`, `−`, `*` and `/` computes `spec C β` in `Õ(n + m)` steps (where `m = G.edgeSet.ncard`
and constants `K, b` depend on `c`) with failure probability at most `(n + m + 2)⁻ᶜ`. -/
def SeparableInNearLinearTime
    (spec : ℝ → ℝ → IOSpec (Σ n, SimpleGraph (Fin n)) (Σ n, Set (Fin n))) : Prop :=
  ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : ℕ, ∃ K b : ℕ,
    TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C β)
      (fun ⟨n, G⟩ =>
        { time := K * (n + G.edgeSet.ncard + 1) *
            (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ b
          successProb := 1 - 1 / (n + G.edgeSet.ncard + 2 : ℝ) ^ c })

/-- Balanced `O(√((g + 1) n))` vertex separator on graphs of orientable genus at most `g`
(including planar graphs at `g = 0`), without taking `g` or an embedding as input. -/
theorem boundedGenusSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      ∀ g : ℕ, OrientableGenusAtMost G g → (s : ℝ) ≤ C * Real.sqrt ((g + 1) * n) :=
  LLMUnchecked.boundedGenusBridge _ fun _ _ _ _ h => h

/-- Balanced `O(h log h √n)` vertex separator on `K_h`-minor-free graphs, without taking `h` as
input (vacuous for `h ≤ 1` when `2 ≤ n`). -/
theorem cliqueMinorFreeSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      ∀ h : ℕ, CliqueMinorFree G h → (s : ℝ) ≤ C * h * Real.log h * Real.sqrt n :=
  LLMUnchecked.cliqueMinorFreeBridge _ fun _ _ _ _ h => h

/-- Balanced `O(√(|V(H)| + |E(H)| + 1) log²(|V(H)| + |E(H)| + 2) √(m + n))` vertex separator on
`H`-induced-minor-free graphs, without taking `H` as input. -/
theorem inducedMinorFreeSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      let m : ℝ := G.edgeSet.ncard
      ∀ (h : ℕ) (H : SimpleGraph (Fin h)), IsInducedMinorFree H G →
        let e : ℝ := H.edgeSet.ncard
        (s : ℝ) ≤ C * Real.sqrt (h + e + 1) * Real.log (h + e + 2) ^ 2 * Real.sqrt (m + n) :=
  LLMUnchecked.inducedMinorFreeBridge _ fun _ _ _ _ h => h

/-- Balanced `O(h log² h √(m + n))` vertex separator on region-intersection graphs of
`K_h`-minor-free host graphs, without taking the host graph or regions as input (vacuous for
`h ≤ 1` when `2 ≤ n`). -/
theorem regionIntersectionSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      let m : ℝ := G.edgeSet.ncard
      ∀ (N h : ℕ) (H : SimpleGraph (Fin N)),
        CliqueMinorFree H h → IsRegionIntersectionGraph H G →
        (s : ℝ) ≤ C * h * Real.log h ^ 2 * Real.sqrt (m + n) :=
  LLMUnchecked.regionIntersectionBridge _ fun _ _ _ _ h => h

/-- Balanced `O((m + n)^(1/d) n^(1 - 2/d) √log(2 + m/n))` vertex separator on mixed ball–sphere
intersection graphs in `ℝ^d` (`d ≥ 2`), without taking the geometric representation as input. -/
theorem mixedBallSphereSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      let m : ℝ := G.edgeSet.ncard
      ∀ d : ℕ, 2 ≤ d → IsMixedBallSphereGraph d G →
        (s : ℝ) ≤ C * (m + n) ^ ((1 : ℝ) / d) * n ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (2 + m / n)) :=
  LLMUnchecked.mixedBallSphereBridge _ fun _ _ _ _ h => h

/-- Balanced `O(√log(k + 2) (k + 1)^(1/d) n^(1 - 1/d))` vertex separator on subgraphs of `k`-NN
graphs in `ℝ^d` (`d ≥ 2`), without taking the point set or parameters as input. -/
theorem knnSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      ∀ d k : ℕ, 2 ≤ d → IsKNNSubgraph d k G →
        (s : ℝ) ≤ C * Real.sqrt (Real.log (k + 2)) * (k + 1) ^ ((1 : ℝ) / d) *
          n ^ (1 - (1 : ℝ) / d) :=
  LLMUnchecked.knnBridge _ fun _ _ _ _ h => h

/-- Balanced `O(√(d + log p) p^(1/d) n^(1 - 1/d))` vertex separator on subgraphs of `p`-ply ball
graphs in `ℝ^d` (`d ≥ 2`), without taking the balls or parameters as input (vacuous for `p = 0`
when `2 ≤ n`). -/
theorem plyBallSeparator :
    SeparableInNearLinearTime fun C β => balancedSeparator β fun n G s =>
      ∀ d p : ℕ, 2 ≤ d → IsPlyBallSubgraph d p G →
        (s : ℝ) ≤ C * Real.sqrt (d + Real.log p) * p ^ ((1 : ℝ) / d) * n ^ (1 - (1 : ℝ) / d) :=
  LLMUnchecked.plyBallBridge _ fun _ _ _ _ h => h

end Formalgo.Algorithms.GraphSeparators
