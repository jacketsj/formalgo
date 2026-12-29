import BlockFlow.Impl.CMGGame.NaturalCapsRetain
import BlockFlow.Impl.Fair.PairWords.Retained
import MachineKit.Retain

/-! # Physical auxiliary fair call on a compact parent

Materialize only local auxiliary edges, reduce each capacity on the
shared product grid, and invoke the checked fair-pair program. The
graph, local masks, and indexed cut tables return to the caller. -/

namespace BlockFlow.Impl.CMGGame.LocalFairWords

open Engine Engine.RationalWords MachineKit.Control
open BlockFlow.Impl.Fair.PairWords

abbrev Input := NaturalCapsWords.Input × Retained.Shared × Retained.Controls
abbrev Output := Input × Packed.Output
abbrev Built := (NaturalCapsWords.Input × NaturalCapsWords.Output) × (Retained.Shared × Retained.Controls)
abbrev Saved := NaturalCapsWords.Input × Nat × Retained.Shared × Retained.Controls
abbrev Reduced := List Words × Saved

def buildStage (x : Input) : Built := (NaturalCapsWords.keep x.1,x.2)
def buildCore : Algorithm NaturalCapsWords.keep := ⟨NaturalCapsWords.keepPlan.kernel,NaturalCapsWords.work,NaturalCapsWords.keep_solves⟩
def buildPlan : Algorithm buildStage := buildCore.first (Retained.Shared × Retained.Controls)

def reducePrepare (z : Built) : NaturalCapsWords.Output × Saved := (z.1.2,z.1.1,z.1.2.1,z.2)
def reduceStage (z : Built) : Reduced := (NaturalCapsWords.capWords z.1.2,z.1.1,z.1.2.1,z.2)
def reduceCore : Algorithm NaturalCapsWords.capWords := ⟨NaturalCapsWords.capPlan.kernel,NaturalCapsWords.capWork,NaturalCapsWords.cap_solves⟩
def reducePlan : Algorithm reduceStage := (reduceCore.first Saved).prepare reducePrepare

abbrev FairSaved := NaturalCapsWords.Input × Retained.Controls

def fairPrepare (z : Reduced) : Retained.Input × FairSaved :=
  ((z.2.2.1,z.1,z.2.2.2.1.1,z.2.2.2.1.2,z.2.2.2.2),z.2.1,z.2.2.2.2)
def finish (z : Retained.Output × FairSaved) : Output := ((z.2.1,z.1.2,z.2.2),z.1.1)
def fairStage (z : Reduced) : Output := finish (Retained.output (fairPrepare z).1,(fairPrepare z).2)
def fairCore : Algorithm Retained.output := ⟨Retained.plan.kernel,Retained.work,Retained.solves⟩
def fairPlan : Algorithm fairStage := ((fairCore.first FairSaved).prepare fairPrepare).map finish

def output (x : Input) : Output := fairStage (reduceStage (buildStage x))
def plan : Algorithm output := (buildPlan.thenDo reducePlan).thenDo fairPlan

def fairRequest (x : Input) : Retained.Input := (fairPrepare (reduceStage (buildStage x))).1

-- Sketch: Each region restores precisely the retained source arrays.
-- Only the temporary capacity cells are consumed by the fair solver.
theorem output_eq (x : Input) : output x=(x,Packed.output (Retained.request (fairRequest x))) := rfl

def work (x : Input) := NaturalCapsWords.work x.1+NaturalCapsWords.capWork (NaturalCapsWords.output x.1)+Retained.work (fairRequest x)+3

-- Sketch: The three framing actions add their exact charge to the
-- three independently checked calls.
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := by
  apply plan.correct.bound
  intro x
  change NaturalCapsWords.work x.1+(1+NaturalCapsWords.capWork (NaturalCapsWords.output x.1))+(1+Retained.work (fairRequest x)+1)≤_
  unfold work
  omega

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 65536

noncomputable def buildTree : InvariantProgram buildPlan.kernel := InvariantProgram.retain NaturalCapsWords.keepCode NaturalCapsWords.keepTree (Retained.Shared × Retained.Controls)
noncomputable def reduceTree : InvariantProgram reducePlan.kernel := .thenDo (.infer _) (InvariantProgram.retain NaturalCapsWords.capCode NaturalCapsWords.capTree Saved)
noncomputable def fairTree : InvariantProgram fairPlan.kernel := .thenDo (.thenDo (.infer _) (InvariantProgram.retain Retained.code Retained.tree FairSaved)) (.infer _)
noncomputable def tree : InvariantProgram plan.kernel := .thenDo (.thenDo buildTree reduceTree) fairTree

noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.CMGGame.LocalFairWords
