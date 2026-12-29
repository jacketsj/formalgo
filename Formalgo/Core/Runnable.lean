import Formalgo.Core.IOSpec
import Formalgo.Core.Run

/-!
# Runnable algorithms
Outputs, and time and space bounds (per-input), for any kind of algorithm that can be run.
-/

namespace Formalgo

/-- The status on each input after each number of steps, and the output of each state. -/
structure ExecutionTrace (Input Output State : Type*) where
  /-- The status on `input` after `steps` steps. -/
  status : Input → ℕ → Status State
  /-- The output of a state. -/
  output : State → Output

namespace ExecutionTrace

variable {Input Output State : Type*} (trace : ExecutionTrace Input Output State)

/-- `trace` halts on `input` with `output`. -/
def Outputs (input : Input) (output : Output) : Prop :=
  ∃ steps state, trace.status input steps = .halted state ∧ trace.output state = output

/-- `trace` halts on every input with a valid output. -/
def Solves (spec : IOSpec Input Output) : Prop :=
  ∀ input, ∃ output, trace.Outputs input output ∧ spec.valid input output

/-- `trace` halts on `input` within `steps` steps. -/
def HaltsWithin (input : Input) (steps : ℕ) : Prop :=
  ∃ state, trace.status input steps = .halted state

end ExecutionTrace

/-- Algorithms of type `A`, run with machines of type `Machine`. -/
class Runnable (A Machine : Type*) (Input Output State : outParam Type*) where
  /-- The execution trace of `algorithm` with `machine`. -/
  run (algorithm : A) (machine : Machine) : ExecutionTrace Input Output State

variable {A Machine Input Output State : Type*} [Runnable A Machine Input Output State]

/-- `algorithm` with `machine` halts on `input` with `output`. -/
def Outputs (algorithm : A) (machine : Machine) (input : Input) (output : Output) : Prop :=
  (Runnable.run algorithm machine).Outputs input output

/-- `algorithm` with `machine` halts on every input with a valid output. -/
def Solves (algorithm : A) (machine : Machine) (spec : IOSpec Input Output) : Prop :=
  (Runnable.run algorithm machine).Solves spec

/-- `algorithm` with `machine` halts on `input` within `steps` steps. -/
def HaltsWithin (algorithm : A) (machine : Machine) (input : Input) (steps : ℕ) : Prop :=
  (Runnable.run algorithm machine).HaltsWithin input steps

/-- Every state of `algorithm` with `machine` on `input` has `size` at most `bound`. -/
def SpaceWithin (algorithm : A) (machine : Machine) (size : State → ℕ) (input : Input)
    (bound : ℕ) : Prop :=
  ∀ steps, match (Runnable.run algorithm machine).status input steps with
    | .running state | .halted state => size state ≤ bound

/-- A family of machines indexed by an external parameter `Ω` (for example, an input channel). -/
structure MachineFamily (Ω Machine : Type*) where
  /-- The machine for parameter `ω`. -/
  on (ω : Ω) : Machine

/-- Running an algorithm on a family of machines gives a trace indexed by `(input, ω)`. -/
instance {A Machine Ω Input Output State : Type*} [Runnable A Machine Input Output State] :
    Runnable A (MachineFamily Ω Machine) (Input × Ω) Output (Ω × State) where
  run algorithm family := {
    status := fun (input, ω) steps =>
      ((Runnable.run algorithm (family.on ω)).status input steps).map (ω, ·)
    output := fun (ω, state) => (Runnable.run algorithm (family.on ω)).output state }

end Formalgo
