import BlockFlow.Algo.RepresentedFlow
import BlockFlow.MaxFlow.Driver.CappedWork

/-!
# Exact-service max flow with a uniform scalar budget

The same open method stays within the stated scalar fee on every
tape and response path. With exact replies and the adaptive model
distribution of tickets, it returns a verified integral maximum
flow and a minimum cut with the requested probability. Structural
work, machine costs and ticket generation are separate.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime
open scoped ENNReal

/-- Run the actual numerical controller between the two verified
public graph transformations. -/
def cappedM {V : Type} [Inhabited V] (hCost k : ℕ) (g : Check.Graph) (ts : Tape V) :
    Method (OpRet V) Return.Output := do
  let y ← proposeM (capped hCost k) (Pack.pack g).1 ts
  pure (Return.run (g, y))

variable (P : Input)

/-- Adapt ticket generation to the actual guarded controller. -/
noncomputable def cappedTickets (a hCost k : ℕ) :=
  P.publicTickets (capped hCost k) (P.normalized.numericalDraw P.normalized_positive (a + 2))

/-- Exact evaluation on model-prepared input tapes. -/
noncomputable def cappedLaw (a hCost k : ℕ) :=
  Return.outputs P (P.cappedTickets a hCost k) fun ts =>
    evalExact (cappedM hCost k (Check.graph P) ts)

-- Sketch: An arbitrary tape can produce arbitrary solver responses.
-- The verifier is sound on every proposal, regardless of its source.
theorem cappedM_sound (hCost k : ℕ) (ts : Tape ℝ) {o : P.MaxFlowResult}
    (ho : Return.result P (evalExact (cappedM hCost k (Check.graph P) ts)) = some o) :
    P.MaxFlowSolved o := by
  rw [cappedM, evalExact_bind, evalExact_pure, Return.run_result] at ho
  exact P.acceptFlow_sound _ ho

-- Sketch: Postprocessing returns a value without any scalar calls.
private theorem within_return {V : Type} {m : Method (OpRet V) (ℕ × List ℕ)}
    {hCost fee : ℕ} (g : Check.Graph) (h : m.Within (opFee hCost) fee) :
    (do let y ← m; pure (Return.run (g, y)) : Method (OpRet V) Return.Output).Within
      (opFee hCost) fee :=
  h.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Aside from the guarded search the two public
-- transformations ask no questions of the scalar service.
theorem cappedM_within {V : Type} [Inhabited V] (hCost k : ℕ) (ts : Tape V) :
    (cappedM hCost k (Check.graph P) ts).Within (opFee hCost)
      (30000 * (k + 8000) * (P.m + 1) * P.inputBits ^ 30) := by
  apply within_return
  refine Method.Within.mono ?_ (P.normalized_searchFee_le k)
  exact P.proposeM_within (capped hCost k) _ (pack_valid _) (P.normalized.capped_priced hCost k) ts

-- Sketch: Each active state has a dispatch allowance covering all
-- supported hierarchy and trial outcomes on its good branch.
theorem cappedLaw_almost {a hCost k : ℕ} (hk : refineFactor (a + 2) hCost ≤ (k : ℝ)) :
    Almost (P.cappedLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  unfold cappedLaw cappedTickets
  apply P.represented_almost (capped hCost k) _ a
    (P.normalized.capped_local P.normalized_positive hk) _ (pack_valid _)
  intro ts _
  rw [cappedM, evalExact_bind, evalExact_pure]
  exact return_valid _ _

-- Sketch: Round up the universal real coefficient once, before
-- receiving the input graph. Use the same cap for both conclusions.
theorem budgeted_flow (a hCost : ℕ) :
    ∃ k C : ℕ, ∀ P : Input,
      (∀ {V : Type} [Inhabited V] (ts : Tape V),
        (cappedM hCost k (Check.graph P) ts).Within (opFee hCost)
          (C * (P.m + 1) * P.inputBits ^ 30)) ∧
      Almost (P.cappedLaw a hCost k) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
        (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  let k := ⌈refineFactor (a + 2) hCost⌉₊
  exact ⟨k, 30000 * (k + 8000), fun Q =>
    ⟨fun ts => Q.cappedM_within hCost k ts, Q.cappedLaw_almost (Nat.le_ceil _)⟩⟩

end BlockFlow.MaxFlow.Input
