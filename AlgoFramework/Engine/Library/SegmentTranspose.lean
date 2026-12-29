import Engine.Library.SegmentLayoutExact
import Engine.Library.FamilyTranspose
import Engine.SegmentPackingBounds

/-! # Convert a sparse vertex family to its two solver orientations

The transpose retains the input family in cumulative form. The
final two scans construct explicit start-length pairs for both
directions without duplicating their payloads.
-/

namespace Engine.Library.SegmentTranspose
open Engine MachineKit.Control
open PrependSegment (Table)
open SegmentLayout (CSR unpack unpackPlan)
open FamilyTranspose (Input Transposed)

def views (x : Transposed) : Table × Table := (unpack x.1.2.2,unpack x.2)

def viewPlan : Algorithm views :=
  ((unpackPlan.first CSR).thenDo (unpackPlan.second Table)).prepare
    (fun x : Transposed => (x.1.2.2,x.2))

def output (x : Input) := views (FamilyTranspose.output x)

def core : Algorithm FamilyTranspose.output :=
  ⟨FamilyTranspose.plan.kernel,FamilyTranspose.work,FamilyTranspose.solves⟩

def plan : Algorithm output := core.thenDo viewPlan

def work (x : Input) := FamilyTranspose.work x + (3*(x.2.2.1.length+x.1)+11)

theorem count (x : Input) : (FamilyTranspose.output x).2.1.length = x.1 := by
  unfold FamilyTranspose.output FlatRuns.CSR.output Segments.pack
  dsimp only [FlatRuns.CSR.counted]
  rw [Segments.prefixEnds_length,FlatRuns.counts_length]
  rfl

theorem price (x : Input) : plan.cost x = work x := by
  change FamilyTranspose.work x + (1+(unpackPlan.cost x.2.2 +
    unpackPlan.cost (FamilyTranspose.output x).2)) = _
  rw [SegmentLayout.unpack_price,SegmentLayout.unpack_price,count]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (price x).le

instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.cached FamilyTranspose.code FamilyTranspose.tree) (.infer _)

set_option maxHeartbeats 3000000 in
-- Use the shared radix transpose and compile only the header passes.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.SegmentTranspose
