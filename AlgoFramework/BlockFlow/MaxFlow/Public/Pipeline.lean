import BlockFlow.MaxFlow.Public.Execute
import BlockFlow.MaxFlow.Public.Cut
import BlockFlow.MaxFlow.Public.Clip

/-! # One compiled program on graph records and bits

All retained metadata are scalar. The decoder consumes the bank
returned by the actual interpreter. Only the four public result
fields survive the final output traversal.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 16384

namespace Setup
open Engine.Wide Formalgo.Algorithms.MaxFlow
variable (s : Setup)

noncomputable def compute (x : Job) := MachineKit.Wide.simulate (Write.output s.p s.a x)
noncomputable def parse (x : List ℕ × Meta) := Read.output (decoder x.2 x.1)
noncomputable def emit (x : Job × Meta) := Cut.output (parse (s.compute x.1,x.2))
noncomputable def run (x : Raw) := s.emit (s.generated x)

noncomputable def computeRegion : VerifiedRegion s.compute :=
  (Write.region s.p s.a).thenDo MachineKit.Wide.machine
noncomputable def orient := verified_moving_action(fun z : List ℕ × Meta => decoder z.2 z.1)
noncomputable def parseRegion : VerifiedRegion parse := orient.thenDo Read.region
noncomputable def emitRegion : VerifiedRegion s.emit :=
  ((s.computeRegion.first Meta).thenDo parseRegion).thenDo Cut.region
noncomputable def region : VerifiedRegion s.run :=
  (Schedule.region s.R s.r s.D s.j).thenDo s.emitRegion

-- Sketch: Expose the exact deterministic input/output function
-- before restricting to networks and well-formed bit strings.
theorem compiled :
    ∃ C : ℕ, (tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Raw) (y : Output) => y = s.run x⟩
      (fun x => C * total s.region.plan.cost x) :=
  s.region.word

variable (P : Input) (xs : List (Fin 2))

-- Sketch: Composition charges each action at its actual argument.
theorem charges :
    s.region.plan.cost (raw P xs) =
      (Schedule.region s.R s.r s.D s.j).plan.cost (raw P xs) +
      ((Write.region s.p s.a).plan.cost (s.job P xs) +
        MachineKit.Wide.machine.plan.cost (s.state P xs) +
        (1+Read.region.plan.cost (decoder (s.info P xs) (s.bank P xs))) +
        Cut.region.plan.cost (Read.output (decoder (s.info P xs) (s.bank P xs)))) := by
  change _ + s.emitRegion.plan.cost (s.generated (raw P xs)) = _
  rw [generated_eq]
  rfl

theorem run_eq (h : s.Ready) (hx : xs.length = WordFlow.tapeLength P s.a) :
    s.run (raw P xs) = Cut.output (Read.clipped (limit P) (s.result P xs)) := by
  obtain ⟨K,d,hp⟩ := VM.binaryArithmetic.priced
  unfold run
  rw [generated_eq]
  exact congrArg Cut.output (s.execute P xs h hp hx).1

end Setup
end BlockFlow.MaxFlow.Public
