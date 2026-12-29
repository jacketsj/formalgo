import CompilerLab.Sparse
import Lean.Elab.Tactic

/-! Transfer a time bound along a logical consequence of the output guarantee.

LLM-generated. Not checked by a human. -/

namespace MachineKit

open Formalgo

/-- A consequence of the output specification preserves the same program and running time. -/
theorem semanticsSolvableWithinConsequence
    {Instruction Outcome Memory Address Value Input Output : Type*}
    [Fintype Outcome] [TapeMemory Memory Address Value]
    [NatCast Address] [DecidableEq Address] [Inhabited Value]
    [Code Input Value] [Code Output Value]
    {semantics : Semantics Instruction Outcome Memory}
    {source target : IOSpec Input Output} {time : Input → ℕ}
    (h : semantics.SolvableWithin source time)
    (hvalid : ∀ input output, source.valid input output → target.valid input output) :
    semantics.SolvableWithin target time := by
  obtain ⟨PC, hPC, program, hsolves, htime⟩ := h
  refine ⟨PC, hPC, program, ?_, htime⟩
  intro input
  obtain ⟨output, hout, hsource⟩ := hsolves input
  exact ⟨output, hout, hvalid input output hsource⟩

/-- Move a uniform refinement through an existential time constant. -/
private theorem existsConsequence {Input Output : Type*}
    {source target : IOSpec Input Output}
    {solvable : IOSpec Input Output → (Input → ℕ) → Prop} {time : ℕ → Input → ℕ}
    (transfer : ∀ {bound}, solvable source bound →
      (∀ input output, source.valid input output → target.valid input output) →
      solvable target bound)
    (h : ∃ C : ℕ, solvable source (time C))
    (hvalid : ∀ input output, source.valid input output → target.valid input output) :
    ∃ C : ℕ, solvable target (time C) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, transfer hC hvalid⟩

/-- `machine_transfer h` uses a solvability proof for the same machine and bound.
It leaves the implication from source validity to target validity as a goal.
It also handles bounds with an existential natural-number constant. -/
macro "machine_transfer " h:term : tactic =>
  `(tactic| first
    | refine CompilerLab.Sparse.solvableWithin_consequence $h:term ?_
    | refine MachineKit.semanticsSolvableWithinConsequence $h:term ?_
    | refine MachineKit.existsConsequence
        (fun {_} => CompilerLab.Sparse.solvableWithin_consequence) $h:term ?_
    | refine MachineKit.existsConsequence
        (fun {_} => MachineKit.semanticsSolvableWithinConsequence) $h:term ?_)

end MachineKit
