import BlockFlow.Impl.Hierarchy.GraphPreambleWords
import BlockFlow.Impl.Hierarchy.DriverLevel

/-! # One guarded physical graph service

An out-of-range dimension returns a failed status and two freshly
allocated empty arrays at the incoming cursor. On an in-range
request the preamble supplies the hierarchy's entire input.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine

open Engine MachineKit.Control BlockFlow.Impl.Level
open GraphPreambleWords (Input)
open DriverWords (Output)

def failed (x : Input) : Output := (0,([],[]),x.2.2.2)
def failurePlan : Algorithm failed :=
  (((Algorithm.appendRowsNat (fun _ : Input => 0) (fun _ => 0)).thenDo
    (Algorithm.appendRowsNat (fun _ => 0) (fun _ => 0)))).map
      (fun z => (0,(z.1.2,z.2),z.1.1.2.2.2))

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

noncomputable def failureTree : InvariantProgram failurePlan.kernel := .infer _
noncomputable def failureCode := compile_invariant_region(failureTree)
noncomputable def failure : VerifiedRegion failed :=
  VerifiedRegion.ofBound failurePlan failureCode (fun _ => 3) (fun _ => le_rfl)
-- Endpoint and weight rows are constructed by the caller.
-- The finite source method branches on dimensions alone.
def fits (x : Input) : Prop :=
  GraphPreambleWords.n x ≤ GraphPreambleWords.B x ∧ GraphPreambleWords.m x ≤ GraphPreambleWords.B x
instance (x : Input) : Decidable (fits x) := by unfold fits; infer_instance
noncomputable def check : CheckedProbe fits := compile_checked_probe(fits)

variable {node : WordVisit.NodeInput → WordVisit.NodeOutput}

def output (node : WordVisit.NodeInput → WordVisit.NodeOutput) (x : Input) : Output :=
  if fits x then
    DriverWords.output (WordController.output node) (GraphPreambleWords.output x)
  else failed x

noncomputable def region (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    VerifiedRegion (output node) :=
  VerifiedRegion.branch fits check
    (GraphPreambleWords.region.thenDo (DriverWords.hierarchyRegion r hn)) failure

def charge (p : Algorithm (WordController.output node)) (x : Input) :=
  1 + if fits x then
    GraphPreambleWords.work x + DriverWords.charge p (GraphPreambleWords.output x)
  else 3

theorem price (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    (region r hn).plan.cost = charge (WordController.region r hn).plan := rfl

theorem compiled (r : VerifiedRegion node) (hn : WordVisit.NodeLive node) :
    ∃ C : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Input) (y : Output) => y = output node x⟩
      (fun x => C * total (charge (WordController.region r hn).plan) x) := by
  rw [← price r hn]
  exact (region r hn).word

end BlockFlow.Impl.Hierarchy.GraphMachine
