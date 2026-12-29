import BlockFlow.Impl.Hierarchy.DriverMachine
import BlockFlow.Impl.Level.WordControllerRegion

/-! # Link the hierarchy driver to the depth-first level

The only remaining callback of this machine is the compact
local game. A level's structural proof supplies the storage
contract required by the enclosing frame loop.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine MachineKit.Control
open BlockFlow.Impl.Level

variable {node : WordVisit.NodeInput → WordVisit.NodeOutput}

-- Sketch: Project the immutable graph and tape from the DFS
-- erasure law, then use its exact label length and cursor bound.
theorem keeps_level (hn : WordVisit.NodeLive node) : Keeps (WordController.output node) := by
  intro x
  obtain ⟨he,hl,hc⟩ := WordController.output_shape hn x
  have hg := congrArg (fun z : LevelInput => z.2.1) he
  have ht := congrArg (fun z : LevelInput => z.2.2.1) he
  exact ⟨hg,ht,
    hl,WordController.output_label_cap hn x,hc⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

noncomputable def hierarchyRegion (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    VerifiedRegion (output (WordController.output node)) :=
  region (WordController.region r hn) (keeps_level hn)

theorem compiled_with_node (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    ∃ C : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Input) (y : Output) => y = output (WordController.output node) x⟩
      (fun x => C * total (charge (WordController.region r hn).plan) x) :=
  compiled (WordController.region r hn) (keeps_level hn)

end BlockFlow.Impl.Hierarchy.DriverWords
