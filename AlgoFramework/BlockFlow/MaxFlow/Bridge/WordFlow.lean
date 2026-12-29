import MachineKit.VerifiedWord
import BlockFlow.MaxFlow.Return.PackRegion
import BlockFlow.MaxFlow.Return.InspectRegion
import Engine.ClonePlan
import MachineKit.VerifiedRegionWork

/-! # Compose an indexed search with the physical public boundary

The compact graph is built once. One copy goes to search
while verification keeps an independently owned copy. The
original graph and the inverse labels stay resident until
the final traversal restores original edges. The verifier
checks every proposal, including the empty failure proposal.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine MachineKit.Control Check

abbrev Settings := Nat × Nat × Nat
abbrev Tape := Settings × List Nat
abbrev Request := Settings × Graph × List Nat
abbrev Reply := Nat × Nat × List Nat × Nat
abbrev Call := Request → Reply
abbrev Frame := Graph × Return.Context
abbrev Raw := Graph × Tape

def stage (z : Frame × Tape) : Graph × Return.Context × Tape := (z.1.1,z.1.2,z.2)
def send (z : (Graph × Graph) × Return.Context × Tape) : Request × Frame :=
  ((z.2.2.1,z.1.1,z.2.2.2),z.1.2,z.2.1)
def flow (z : Reply) := (z.2.1,z.2.2.1)
def receive (z : Reply × Frame) : Claim × Return.Context :=
  ((z.2.1,flow z.1),z.2.2)

def request (x : Raw) : Request := (x.2.1,(Pack.pack x.1).1,x.2.2)
def output (call : Call) (x : Raw) := Return.run (x.1,flow (call (request x)))

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 65536

noncomputable def cloneCode := compile_moving_region((ClonePlan.plan Graph).kernel)
noncomputable def clone : VerifiedRegion (fun g : Graph => (g,g)) :=
  VerifiedRegion.ofBound (ClonePlan.plan Graph) cloneCode ClonePlan.work (fun _ => le_rfl)

noncomputable def stageRegion := verified_moving_action(stage)
noncomputable def sendRegion := verified_moving_action(send)
noncomputable def receiveRegion := verified_moving_action(receive)

noncomputable def front : VerifiedRegion (fun x : Raw => (request x,Return.packed x.1)) :=
  ((((Return.packRegion.first Tape).thenDo stageRegion).thenDo
    (clone.first (Return.Context × Tape))).thenDo sendRegion)

noncomputable def finish : VerifiedRegion (fun z : Reply × Frame =>
    Return.close (Return.inspect (receive z).1,(receive z).2)) :=
  (receiveRegion.thenDo (Return.inspectRegion.first Return.Context)).thenDo Return.closeRegion

variable {call : Call}

noncomputable def region (r : VerifiedRegion call) : VerifiedRegion (output call) :=
  (front.thenDo (r.first Frame)).thenDo finish

def charge (p : Algorithm call) (x : Raw) :=
  let g := (Pack.pack x.1).1
  Pack.work x.1+1+ClonePlan.work g+1+p.cost (request x)+
    (1+verifyWork (g,flow (call (request x)))+(3*Pack.count x.1+5))

theorem price (r : VerifiedRegion call) : (region r).plan.cost = charge r.plan := rfl

theorem compiled (r : VerifiedRegion call) :
    ∃ C : Nat, (Formalgo.tdWordRAM MachineKit.Portable.wordArithmetic).SolvableWithin
      ⟨fun (x : Raw) (y : Return.Output) => y = output call x⟩
      (fun x => C * total (charge r.plan) x) := by
  rw [← price r]
  exact (region r).word

end BlockFlow.MaxFlow.WordFlow
