import Engine.MethodBudget
import BlockFlow.Spec.Eval

/-!
# D12: capping an opaque method's allowance

The exact scalar link asks the same question and forgets
the proof of its unique exact reply. Once the exact linked
method is within budget, capping the opaque method preserves
the entire exact linked path and therefore its evaluation.
-/

namespace BlockFlow.Spec

open Engine

/-- Projection from an exact scalar reply to its opaque value. -/
def forgetExactReply (q : OpQ ℝ) : OpR q → OpRet ℝ q := by
  cases q <;> exact Subtype.val

/-- The exact reduction is the single-question projection. -/
-- Sketch: Each scalar operation asks once for the proof-bearing answer.
theorem exact_projection (q : OpQ ℝ) :
    exact q = .call q (fun r => .done (forgetExactReply q r)) := by
  cases q <;> rfl

/-- Every exact scalar question has its mathematical answer. -/
-- Sketch: Pair the exact evaluation with its defining reflexive equation.
theorem exactReply_nonempty (q : OpQ ℝ) : Nonempty (OpR q) := by
  cases q <;> exact ⟨⟨_, rfl⟩⟩

/-- Capping an exact-linked method at any valid linked budget
preserves its entire proof-bearing request path. -/
-- Sketch: Apply the generic cap theorem to the exact projection.
theorem budgeted_link_exact_eq {A : Type} (m : Method (OpRet ℝ) A)
    (hCost b : ℕ) (fallback : A) (h : (m.link exact).Within (opFee hCost) b) :
    (Method.budgeted (opFee hCost) b fallback m).link exact = m.link exact :=
  Method.budgeted_link_eq (opFee hCost) b fallback m exact forgetExactReply exact_projection
    exactReply_nonempty h

/-- The capped method's exact evaluation agrees with the original
whenever the original exact-linked path was within budget. -/
-- Sketch: The linked methods agree, and exact evaluation is the
-- unique result of either link.
theorem evalExact_budgeted_eq {A : Type} (m : Method (OpRet ℝ) A)
    (hCost b : ℕ) (fallback : A) (h : (m.link exact).Within (opFee hCost) b) :
    evalExact (Method.budgeted (opFee hCost) b fallback m) = evalExact m := by
  apply evalExact_of_link (P := fun a => a = evalExact m)
  rw [budgeted_link_exact_eq m hCost b fallback h]
  exact link_exact_eval m

/-- If the linked budget is certified on the support of a ticket
law, the capped and original exact reply laws coincide. -/
-- Sketch: Express both maps as support-dependent pure continuations,
-- and use the evaluation equality at every supported ticket.
theorem evalExact_budgeted_map_eq {T A : Type} (law : PMF T)
    (m : T → Method (OpRet ℝ) A) (hCost b : ℕ) (fallback : A)
    (h : ∀ t ∈ law.support, ((m t).link exact).Within (opFee hCost) b) :
    law.map (fun t => evalExact (Method.budgeted (opFee hCost) b fallback (m t))) =
      law.map (fun t => evalExact (m t)) := by
  rw [PMF.map, PMF.map, ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  congr 1
  funext t ht
  exact congrArg PMF.pure (evalExact_budgeted_eq (m t) hCost b fallback (h t ht))

end BlockFlow.Spec
