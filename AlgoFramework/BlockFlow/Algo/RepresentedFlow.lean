import BlockFlow.MaxFlow.Driver.Numerical

/-!
# Numerical max flow on prepared hierarchy and solver tickets

Pack the raw graph, run the represented threshold search and check
its answer back on the original labels. The probability theorem uses
exact scalar evaluation and a mathematical, adaptive input law for
the tickets. This law includes real numerical settings, the hierarchy
and trial draws. An implementation of that law, finite precision
throughout the search and the whole-program cost are separate tasks.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime
open scoped ENNReal

/-- Every ticket supplies only the local rows, settings and trial draws. -/
abbrev Tape (V : Type) := List (List (Option (Ticket V)))

/-- Run the actual numerical controller between the two verified
public graph transformations. -/
def representedM {V : Type} [Inhabited V] (g : Check.Graph) (ts : Tape V) :
    Method (OpRet V) Return.Output := do
  let y ← proposeM numerical (Pack.pack g).1 ts
  pure (Return.run (g, y))

variable (P : Input)

/-- Output law under the exact service and the model ticket distribution. -/
noncomputable def representedLaw (a : ℕ) :=
  Return.outputs P (P.numericalTickets a) fun ts =>
    evalExact (representedM (Check.graph P) ts)

-- Sketch: Each public representation is the canonical graph by
-- the indexed rank theorem and its inverse.
theorem pack_valid (g : Check.Graph) : Pack.Valid g (Pack.pack g) := by
  refine ⟨rfl, ?_⟩
  rintro Q rfl
  exact ⟨Pack.pack_graph Q, Pack.pack_label Q⟩

-- Sketch: The residual program checks the proposed flow on the
-- normalized graph and decodes the accepted cut in public coordinates.
theorem return_valid (g : Check.Graph) (y : ℕ × List ℕ) :
    Return.Valid (g,y) (Return.run (g,y)) := by
  refine ⟨rfl, ?_⟩
  intro Q he
  change g = Check.graph Q at he
  subst g
  exact ⟨Return.shape Q y, Return.accepts Q y, Return.sound Q y⟩

-- Sketch: An arbitrary tape can produce arbitrary solver responses.
-- The verifier is sound on every proposal, regardless of its source.
theorem representedM_sound (ts : Tape ℝ) {o : P.MaxFlowResult}
    (ho : Return.result P (evalExact (representedM (Check.graph P) ts)) = some o) :
    P.MaxFlowSolved o := by
  rw [representedM, evalExact_bind, evalExact_pure, Return.run_result] at ho
  exact P.acceptFlow_sound _ ho

-- Sketch: Combine numerical reliability with the two graph transformations.
-- The success event returns both an integral flow and a minimum cut.
theorem representedLaw_almost (a : ℕ) :
    Almost (P.representedLaw a) (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  unfold representedLaw
  apply P.numerical_almost a _ (pack_valid _)
  intro ts _
  rw [representedM, evalExact_bind, evalExact_pure]
  exact return_valid _ _

end BlockFlow.MaxFlow.Input
