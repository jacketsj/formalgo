import Engine.Library.CutIndices
import Engine.Library.SegmentTranspose

/-! # Rebuild the extended row family from a mask

Retain the input for the next round. Only the two newly extended
tables are consumed. The shared transpose returns the forward and
inverse memberships for the solver.
-/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library MachineKit.Control
open PrependSegment (Table)

abbrev Tables := Table × Table
abbrev Raw := CutIndices.Input × Tables
abbrev Heads := PrependSegment.Input × PrependSegment.Input
abbrev Extracted := Heads × CutIndices.Input
abbrev Pair := PrependSegment.Input × Table
abbrev Both := (Pair × Pair) × CutIndices.Input
abbrev Saved := Raw × Table
abbrev Stage := FamilyTranspose.Input × Saved
abbrev Output := Tables × Saved

def extract (x : Raw) : Extracted :=
  (((0,CutIndices.vertices x.1,x.2.1),(x.1.2.length,CutIndices.boundary x.1,x.2.2)),x.1)

def extractPlan : Algorithm extract :=
  (CutIndices.plan.first Tables).map (fun z =>
    (((0,z.1.2.1,z.2.1),(z.1.1.2.length,z.1.2.2,z.2.2)),z.1.1))

def put (x : Extracted) : Both :=
  (((x.1.1,PrependSegment.table x.1.1),(x.1.2,PrependSegment.table x.1.2)),x.2)

def putPlan : Algorithm put :=
  ((PrependSegment.plan.first PrependSegment.Input).thenDo
    (PrependSegment.plan.second Pair)).first CutIndices.Input

def rearrange (x : Both) : Table × Saved :=
  (x.1.1.2,(x.2,x.1.1.1.2.2,x.1.2.1.2.2),x.1.2.2)

def position (x : SegmentLayout.CSR × Saved) : Stage :=
  ((x.2.1.1.1.length,x.1.1.length,x.1),x.2)

def organize (x : Both) : Stage :=
  let z := rearrange x
  position (SegmentLayout.csr z.1,z.2)

def organizePlan : Algorithm organize :=
  ((SegmentLayout.csrPlan.first Saved).prepare rearrange).map position

def prepare (x : Raw) := organize (put (extract x))

def prepPlan : Algorithm prepare := (extractPlan.thenDo putPlan).thenDo organizePlan

def output (x : Raw) : Output := (SegmentTranspose.output (prepare x).1,(prepare x).2)

def program : Algorithm output :=
  prepPlan.thenDo (SegmentTranspose.plan.first Saved)

noncomputable def prepTree : InvariantProgram prepPlan.kernel := .infer _

set_option maxHeartbeats 10000000 in
-- Two compactions and two independent relocated header passes.
set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def prepCode := compile_invariant_region(prepTree)

end BlockFlow.Impl.Fair.ProgressWords
