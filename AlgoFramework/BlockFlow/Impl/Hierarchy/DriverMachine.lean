import BlockFlow.Impl.Hierarchy.DriverLive
import BlockFlow.Impl.Hierarchy.DriverFrame
import MachineKit.VerifiedCountdown
import MachineKit.VerifiedWord

/-! # The hierarchy word machine parameterized by one level

Supply the compiled level region and its storage contract.
The resulting cost is the sum of the charges at the actual
level calls with the actual frame and membership overhead.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine MachineKit.Control

def flag (_ : State) := 0
def run (call : Call) := Countdown.output fuel flag (step call)
def output (call : Call) (x : Input) : Output := finish (run call (start x))

variable {call : Call}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

instance : Growth fuel := by unfold fuel; infer_instance

noncomputable def probe : CheckedProbe (Countdown.more fuel flag) :=
  compile_checked_probe(Countdown.more fuel flag)

noncomputable def runRegion (r : VerifiedRegion call) (h : Keeps call) :
    VerifiedRegion (run call) :=
  VerifiedRegion.countdown fuel flag (step call) (stepRegion r) probe
    (fun _ _ => rfl) (bound h _)

noncomputable def region (r : VerifiedRegion call) (h : Keeps call) :
    VerifiedRegion (output call) :=
  (initRegion.thenDo (runRegion r h)).thenDo finishRegion

def stepPrice (p : Algorithm call) (s : State) :=
  MemberWords.work s.1 + 1 + 3 + 1 + p.cost (invoke s).1 + 1 +
    appendPrice ((invoke s).2.1,labels call s)

def charge (p : Algorithm call) (x : Input) :=
  initWork x + Countdown.metered fuel flag (step call) (stepPrice p) (start x) +
    (SuffixWords.work (run call (start x)).1 + 1)

-- Sketch: Sequential composition retains exact path costs,
-- including the final materialization after the last level.
theorem region_cost (r : VerifiedRegion call) (h : Keeps call) :
    (region r h).plan.cost = charge r.plan := rfl

theorem compiled (r : VerifiedRegion call) (h : Keeps call) :
    ∃ C : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Input) (y : Output) => y = output call x⟩
      (fun x => C * total (charge r.plan) x) := by
  rw [← region_cost r h]
  exact (region r h).word

end BlockFlow.Impl.Hierarchy.DriverWords
