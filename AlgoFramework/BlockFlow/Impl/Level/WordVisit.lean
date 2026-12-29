import BlockFlow.Impl.CMGGame.LocalSetupWords
import Engine.NaturalPackedParentWord
import MachineKit.Retain

/-! # Sparse visit of one represented level parent

The shared graph and scratch remain resident through compact incident
packing and the local node callback. Its actual split mask returns
with the current active list and updated sign cursor. No global
endpoint, membership or tape array is recopied per parent. -/
namespace BlockFlow.Impl.Level.WordVisit
open Engine MachineKit.Control
open BlockFlow.Impl.CMGGame

abbrev Control := LocalSetupWords.Control
abbrev Input := Control × NaturalPackedParent.Static × List Nat × Nat
abbrev Work := Input × NaturalPackedParent.Scratch × List Nat
abbrev NodeInput := LocalSetupWords.Input × List Nat × Nat
abbrev Mask := Nat × Nat × List Nat
abbrev NodeOutput := Mask × List Nat × Nat
abbrev Output := Work × Mask
abbrev Packed := NaturalPackedParent.Output × (Control × List Nat × Nat)

def prepare (x : Work) : NaturalPackedParent.Input × (Control × List Nat × Nat) :=
  ((x.1.2.1,x.2.2,x.2.1),x.1.1,x.1.2.2)
def packed (x : Work) : Packed := (NaturalPackedParent.output (prepare x).1,(prepare x).2)
def packCore : Algorithm NaturalPackedParent.output := ⟨NaturalPackedParent.plan.kernel,NaturalPackedParent.work,NaturalPackedParent.solves⟩
def packPlan : Algorithm packed := (packCore.first (Control × List Nat × Nat)).prepare prepare

abbrev Saved := Control × NaturalPackedParent.Input

def localPrepare (z : Packed) : NodeInput × Saved := (((z.2.1,z.1.2.1,z.1.2.2),z.2.2),z.2.1,z.1.1)
def finish (z : NodeOutput × Saved) : Output := (((z.2.1,z.2.2.1,z.1.2),z.2.2.2.2,z.2.2.2.1),z.1.1)
def nodeStage (node : NodeInput → NodeOutput) (z : Packed) := finish (node (localPrepare z).1,(localPrepare z).2)
def localPlan {node : NodeInput → NodeOutput} (p : Algorithm node) : Algorithm (nodeStage node) := ((p.first Saved).prepare localPrepare).map finish

def output (node : NodeInput → NodeOutput) (x : Work) := nodeStage node (packed x)
def plan {node : NodeInput → NodeOutput} (p : Algorithm node) : Algorithm (output node) := packPlan.thenDo (localPlan p)

def work {node : NodeInput → NodeOutput} (p : Algorithm node) (x : Work) :=
  NaturalPackedParent.work (prepare x).1+p.cost (localPrepare (packed x)).1+3

-- Sketch: The compact graph materializer and supplied local
-- callback pay their actual charges plus three frame actions.
theorem solves {node : NodeInput → NodeOutput} (p : Algorithm node) : (plan p).kernel.Solves (fun x y => y=output node x) (work p) := by
  apply (plan p).correct.bound
  intro x
  change (1+NaturalPackedParent.work (prepare x).1)+(1+p.cost (localPrepare (packed x)).1+1)≤_
  unfold work; omega

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536
noncomputable def packTree : InvariantProgram packPlan.kernel := .thenDo (.infer _) (InvariantProgram.retain NaturalPackedParent.code NaturalPackedParent.tree (Control × List Nat × Nat))
noncomputable def localTree {node : NodeInput → NodeOutput} {p : Algorithm node} {limit : Nat} (c : Mobile p.kernel limit) (t : InvariantProgram p.kernel) : InvariantProgram (localPlan p).kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain c t Saved)) (.infer _)
noncomputable def tree {node : NodeInput → NodeOutput} {p : Algorithm node} {limit : Nat} (c : Mobile p.kernel limit) (t : InvariantProgram p.kernel) : InvariantProgram (plan p).kernel := .thenDo packTree (localTree c t)
end BlockFlow.Impl.Level.WordVisit
