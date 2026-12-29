import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure
import Formalgo.Core.TDWordRAM

/-!
# Randomized algorithms
A randomized machine pairs a `MachineFamily Ω Machine` with a probability measure `μ : Measure Ω`.
-/

namespace Formalgo

open MeasureTheory

/-- An infinite stream of independent uniform samples from a finite type `α`. -/
noncomputable abbrev uniformStream (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    Measure (ℕ → α) :=
  Measure.infinitePi fun _ => (PMF.uniformOfFintype α).toMeasure

/-- An infinite stream of independent uniform bit sequences (giving uniform `w`-bit words at every
word size `w`). -/
noncomputable abbrev uniformWordStream : Measure (ℕ → ℕ → Bool) :=
  Measure.infinitePi fun _ => uniformStream Bool

/-- A worst-case step bound and minimum success probability for an input. -/
structure TimeProb where
  /-- Maximum number of steps on every random outcome. -/
  time : ℕ
  /-- Minimum probability of a valid (or non-`none`) output. -/
  successProb : ℝ

namespace ExecutionTrace

variable {Input Output State Ω : Type*} [MeasurableSpace Ω]
  (trace : ExecutionTrace (Input × Ω) Output State)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Monte Carlo: halts within `(bound input).time` steps on every sample `ω`, and outputs a valid
answer on a measurable event of probability at least `(bound input).successProb`. -/
def SolvesMonteCarlo (spec : IOSpec Input Output) (bound : Input → TimeProb) : Prop :=
  ∀ input,
    let success := {ω | ∃ output, trace.Outputs (input, ω) output ∧ spec.valid input output}
    MeasurableSet success ∧ ENNReal.ofReal (bound input).successProb ≤ μ success ∧
      ∀ ω, trace.HaltsWithin (input, ω) (bound input).time

/-- Zero-error: halts within `(bound input).time` steps on every sample `ω`, outputs `some output`
on a measurable event of probability at least `(bound input).successProb`, and never outputs an
invalid `some output`. -/
def SolvesZeroError (trace : ExecutionTrace (Input × Ω) (Option Output) State)
    (spec : IOSpec Input Output) (bound : Input → TimeProb) : Prop :=
  trace.SolvesMonteCarlo μ ⟨fun _ output => output ≠ none⟩ bound ∧
    ∀ input ω output, trace.Outputs (input, ω) (some output) → spec.valid input output

/-- Las Vegas: never outputs an invalid answer, each halting event is measurable, and the expected
halting time is at most `expectedTime input`. -/
def SolvesLasVegas (spec : IOSpec Input Output) (expectedTime : Input → ℝ) : Prop :=
  ∀ input,
    (∀ ω output, trace.Outputs (input, ω) output → spec.valid input output) ∧
    (∀ k, MeasurableSet {ω | trace.HaltsWithin (input, ω) k}) ∧
    (∑' k : ℕ, μ {ω | ¬ trace.HaltsWithin (input, ω) k}) ≤ ENNReal.ofReal (expectedTime input)

end ExecutionTrace

/-- A machine family equipped with a probability measure on its random source `Ω`. -/
structure RandomizedMachine (Ω Machine : Type*) [MeasurableSpace Ω] extends
    MachineFamily Ω Machine where
  /-- The probability distribution over `Ω`. -/
  measure : Measure Ω
  /-- `measure` is a probability measure. -/
  [isProbability : IsProbabilityMeasure measure]

attribute [instance] RandomizedMachine.isProbability

/-- Machines that support running a single program across a `MachineFamily`. -/
class HasFamilyTrace (Machine Input Output : Type*) where
  /-- Some program has a trace across `family` satisfying `property`. -/
  hasTrace {Ω : Type} (family : MachineFamily Ω Machine)
      (property : ∀ {State : Type}, ExecutionTrace (Input × Ω) Output State → Prop) : Prop

instance {Instruction Outcome Input Output : Type*} {Memory Address Value : Type} [Fintype Outcome]
    [TapeMemory Memory Address Value] [NatCast Address] [DecidableEq Address] [Inhabited Value]
    [Code Input Value] [Code Output Value] :
    HasFamilyTrace (Semantics Instruction Outcome Memory) Input Output where
  hasTrace family property :=
    ∃ (PC : Type) (_ : Fintype PC) (program : Program PC Instruction Outcome),
      let algorithm : Algorithm PC Instruction Outcome Address Value Input Output :=
        ⟨program, .standard⟩
      property (Runnable.run algorithm family)

instance {Instruction : ℕ → Type*} {Memory Address Value : ℕ → Type} {Input Output : Type*}
    [Code Input ℕ] [∀ w, TapeMemory (Memory w) (Address w) (Value w)] [∀ w, NatCast (Address w)]
    [∀ w, DecidableEq (Address w)] [∀ w, Inhabited (Value w)] [∀ w, Code ℕ (Value w)]
    [∀ w, Code Input (Value w)] [∀ w, Code Output (Value w)] :
    HasFamilyTrace (TDMachine Instruction Memory) Input Output where
  hasTrace family property :=
    ∃ (PC : Type) (_ : Fintype PC) (width : ℕ) (program : Program PC (Instruction width) Bool)
      (scale : ℕ),
      let algorithm : TDAlgorithm Instruction PC Input Output :=
        ⟨width, program, fun input => scale * TDMachine.logInputSize input⟩
      property (Runnable.run algorithm family)

/-- Extend `semantics` on a tape with random samples drawn from `μ`. -/
def Semantics.randomized {Instruction Address Value Sample : Type*} [DecidableEq Address]
    [MeasurableSpace Sample] (semantics : Semantics Instruction Bool (Tape Address Value))
    (decode : Sample → Value) (μ : Measure (ℕ → Sample)) [IsProbabilityMeasure μ] :
    RandomizedMachine (ℕ → Sample)
      (Semantics (Channel.Instruction Instruction Address) Bool (Channel.Memory Address Value)) :=
  ⟨semantics.withChannel decode, μ⟩

/-- Extend `semantics` on a tape with uniform random `0`/`1` bits drawn via `receive`. -/
noncomputable def Semantics.withRandomBits {Instruction Address Value : Type*}
    [DecidableEq Address] [Zero Value] [One Value]
    (semantics : Semantics Instruction Bool (Tape Address Value)) :=
  semantics.randomized (fun (b : Bool) => if b then 1 else 0) (uniformStream Bool)

/-- Extend a `BitVec`-based TD machine with uniform random `w`-bit words drawn via `receive`. -/
noncomputable def TDMachine.randomized {Instruction : ℕ → Type*}
    (machine : TDMachine Instruction (fun w => Tape (BitVec w) (BitVec w))) :
    RandomizedMachine (ℕ → ℕ → Bool)
      (TDMachine (fun w => Channel.Instruction (Instruction w) (BitVec w))
        (fun w => Channel.Memory (BitVec w) (BitVec w))) :=
  ⟨machine.withWordChannel, uniformWordStream⟩

namespace RandomizedMachine

variable {Machine Input Output : Type*} {Ω : Type} [MeasurableSpace Ω]
  (machine : RandomizedMachine Ω Machine)

/-- Some program solves `spec` Monte Carlo, meeting the per-input `time` and `successProb`
bounds. -/
def SolvableMonteCarlo [HasFamilyTrace Machine Input Output]
    (spec : IOSpec Input Output) (bound : Input → TimeProb) : Prop :=
  HasFamilyTrace.hasTrace machine.toMachineFamily fun trace =>
    trace.SolvesMonteCarlo machine.measure spec bound

/-- Some program solves `spec` with zero error, meeting the per-input `time` and `successProb`
bounds. -/
def SolvableZeroError [HasFamilyTrace Machine Input (Option Output)]
    (spec : IOSpec Input Output) (bound : Input → TimeProb) : Prop :=
  HasFamilyTrace.hasTrace machine.toMachineFamily fun trace =>
    trace.SolvesZeroError machine.measure spec bound

/-- Some program solves `spec` Las Vegas with expected halting time at most
`expectedTime input`. -/
def SolvableLasVegasWithin [HasFamilyTrace Machine Input Output]
    (spec : IOSpec Input Output) (expectedTime : Input → ℝ) : Prop :=
  HasFamilyTrace.hasTrace machine.toMachineFamily fun trace =>
    trace.SolvesLasVegas machine.measure spec expectedTime

end RandomizedMachine

end Formalgo
