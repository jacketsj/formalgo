import Formalgo.Core.Code
import Formalgo.Core.Runnable

/-!
# Algorithms
A program, and a tape coding of inputs and outputs on the tape.
Semantics are given separately, so an algorithm can be run with different ones (e.g. word sizes).
-/

namespace Formalgo

/-- An algorithm: a program, and a tape coding of inputs and outputs. -/
structure Algorithm (PC Instruction Outcome Address Value Input Output : Type*) [Fintype PC]
    [Fintype Outcome] where
  /-- The program. -/
  program : Program PC Instruction Outcome
  /-- The tape coding of inputs and outputs. -/
  tapeCoding : TapeCoding Input Output Address Value

/-- An algorithm runs with semantics. -/
instance {PC Instruction Outcome Memory Address Value Input Output : Type*} [Fintype PC]
    [Fintype Outcome] [TapeMemory Memory Address Value] :
    Runnable (Algorithm PC Instruction Outcome Address Value Input Output)
      (Semantics Instruction Outcome Memory) Input Output (Program.State PC Memory)
    where
  run algorithm semantics := {
    status input steps := algorithm.program.run semantics steps
      ⟨algorithm.program.init, TapeMemory.init (algorithm.tapeCoding.encode input)⟩
    output state := algorithm.tapeCoding.decode (TapeMemory.tape state.memory) }

section Semantics

variable {Instruction Outcome Memory Address Value Input Output : Type*} [Fintype Outcome]
  [TapeMemory Memory Address Value]
  [NatCast Address] [DecidableEq Address] [Inhabited Value] [Code Input Value] [Code Output Value]

/-- Some program with the standard tape coding has an execution trace for which the property
`property` holds. -/
def Semantics.HasTrace (semantics : Semantics Instruction Outcome Memory)
    (property : ∀ {State}, ExecutionTrace Input Output State → Prop) : Prop :=
  ∃ (PC : Type) (_ : Fintype PC) (program : Program PC Instruction Outcome),
    let algorithm : Algorithm PC Instruction Outcome Address Value Input Output :=
      ⟨program, .standard⟩
    property (Runnable.run algorithm semantics)

/-- Some program solves `spec` within `time input` steps on each input, with the standard tape
coding. -/
def Semantics.SolvableWithin (semantics : Semantics Instruction Outcome Memory)
    (spec : IOSpec Input Output) (time : Input → ℕ) : Prop :=
  semantics.HasTrace fun trace =>
    trace.Solves spec ∧ ∀ input, trace.HaltsWithin input (time input)

end Semantics

end Formalgo
