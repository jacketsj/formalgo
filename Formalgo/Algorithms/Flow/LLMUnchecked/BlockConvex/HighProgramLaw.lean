import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighPowers
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgramEnvelope

set_option linter.all false

/-! # High-power search with fresh fair field-solver tapes

Each adaptive call samples a new tape at its own scale. The field
implementation has exactly the original query law, which transfers
the high-power relative-error guarantee without changing its risk
allocation or its public number of queries.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Gen Engine

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε) (c : Services.BaseCosts F) {T : ℕ}
    (hc : ∀ u, c.Priced u T)

/-- The risk exponent used for each fresh trial. -/
noncomputable def searchRisk (p : ℕ) (lower upper : ℝ) (a : ℕ) : ℕ :=
  a + scaleBits (Search.calls p lower upper)

noncomputable def fieldSearch (lower upper : ℝ) (a : ℕ) : PMF (Fin m → ℝ) :=
  Search.search (F.loads N) p (x.fieldQuery c hc (searchRisk p lower upper a)) lower upper

theorem fieldSearch_law (lower upper : ℝ) (a : ℕ) :
    x.fieldSearch c hc lower upper a = scaledFlow x lower upper a := by
  unfold fieldSearch scaledFlow searchRisk
  rw [show x.fieldQuery c hc (a + scaleBits (Search.calls p lower upper)) =
      x.query (a + scaleBits (Search.calls p lower upper)) from funext (x.fieldQuery_law c hc _)]

/-- The field implementation yields the original purely relative
approximation with the same failure probability. -/
theorem fieldSearch_almost (lower upper : ℝ) (a : ℕ) (hl : 0 < lower)
    (hb : (sInf (Search.costSet N.Feasible (F.loads N) p)) ^ (1 / (p : ℝ)) ∈
      Set.Icc lower upper) :
    Almost (x.fieldSearch c hc lower upper a)
      (fun f => N.Feasible f ∧ ∀ g, N.Feasible g →
        ∑ B, (F.loads N f B) ^ p ≤ (1 + ε) * ∑ B, (F.loads N g B) ^ p)
      (ENNReal.ofReal (1 / max 2 (m : ℝ) ^ a)) := by
  rw [x.fieldSearch_law c hc]
  exact highPowers x lower upper a hl hb

/-- Exact public query-count allowance, including the two initial
endpoint solves. -/
theorem search_count (lower upper : ℝ) :
    (Search.method (F.loads N) p lower upper).Within (fun _ => 1)
      (Search.calls p lower upper) :=
  Search.method_calls _ _ _ _

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
