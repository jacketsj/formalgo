import BlockFlow.Impl.Hierarchy.SuffixLive
import BlockFlow.Impl.Hierarchy.SuffixPrice
import Engine.MeteredCountdown

/-! # Compiled suffix accumulator

Exactly one backward step runs per requested frame. Its
variable price includes both the new records and the actual
prefix of the accumulated table copied in that step.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords.Loop
open Engine MachineKit.Control

def flag (_ : State) := 0
def output := Countdown.output fuel flag step
def controller := Countdown.controller fuel flag step price
def work := Countdown.metered fuel flag step price

theorem solves : controller.Solves (fun s y => y = output s) work :=
  Countdown.solves_metered fuel flag step price (fun _ _ => rfl)

set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

instance : Growth work := by
  letI : Growth fuel := by unfold fuel; infer_instance
  exact Countdown.metered_growth fuel flag step price (live price)

attribute [charge_atom] work

noncomputable def tree : InvariantProgram controller :=
  .loop (Countdown.more fuel flag) (live price)
    (.expand (Countdown.expand plan plan_cost) (.cached SuffixWords.code SuffixWords.tree))

noncomputable def code := compile_invariant_region(tree)

def program : Algorithm output := ⟨controller,work,solves⟩

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Hierarchy.SuffixWords.Loop
