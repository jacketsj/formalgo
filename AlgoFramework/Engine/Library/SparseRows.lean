import Engine.Library.FlatRuns.CSRCorrect
import Engine.Library.Compression.Canonical
import Engine.SegmentPacking
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch
import MachineKit.QuoteInvariantProgram

/-! # CSR of the nonempty rows of sparse labeled keys

The original row universe can be global. Sort and coalesce
the composite keys, then compress their encountered row labels.
Count only the compressed rows and emit the ordered payload.
No table of size equal to the original row universe is allocated.
-/

namespace Engine.Library.SparseRows

open Engine Engine.Library MachineKit.Control

/-- Positive payload radix, largest row label, encoded cells. -/
abbrev Input := Nat × Nat × List Nat
abbrev Table := List Nat × List Nat

def radix (x : Input) : Nat := x.1
def bound (x : Input) : Nat := x.2.1
def cells (x : Input) : List Nat := x.2.2
def cellCount (x : Input) : Nat := (cells x).length

def sortInput (x : Input) : FlatRuns.Input := (bound x*radix x+radix x,cells x)
def sorted (x : Input) : Input := (radix x,bound x,(FlatRuns.output (sortInput x)).map Prod.fst)

def sortPlan : Algorithm sorted :=
  let a := (FlatRuns.plan.first (Nat × Nat)).prepare (fun x : Input =>
    (sortInput x,radix x,bound x))
  let b := (Algorithm.mapItems Prod.fst (Algorithm.act (fun z : Nat × Nat => z.1))).first (Nat × Nat)
  (a.thenDo b).map (fun z => (z.2.1,z.2.2,z.1))

def label (x : Input) (i : Nat) : Nat := Coordinates.read (cells x) i/radix x

def ranked (x : Input) : Input × Compression.Table :=
  (x,Compression.compress cellCount bound label x)

def rankPlan : Algorithm ranked := Compression.plan cellCount bound label

def counted (z : Input × Compression.Table) : Table :=
  (FlatRuns.counts (z.2.1.1,z.2.2),(cells z.1).map (fun a => a%radix z.1))

-- Sketch: The immutable sorted cell list is retained during
-- the histogram over the compressed row ranks.
def countPlan : Algorithm (fun z : Input × Compression.Table =>
    (z.1,FlatRuns.counts (z.2.1.1,z.2.2))) :=
  ((FlatRuns.countsPlan.first Input).prepare (fun z : Input × Compression.Table =>
    ((z.2.1.1,z.2.2),z.1))).map Prod.swap

def payloadPlan : Algorithm (fun x : Input => (cells x).map (fun a => a%radix x)) :=
  (Algorithm.mapCaptured (fun B (a : Nat) => a%B)
    (Algorithm.act (fun z : Nat × Nat => z.2%z.1))).prepare
      (fun x : Input => (cells x,radix x))

def countedPlan : Algorithm counted :=
  (countPlan.thenDo (payloadPlan.first (List Nat))).map Prod.swap

def output (x : Input) : Table := Segments.pack (counted (ranked (sorted x)))

def plan : Algorithm output :=
  ((sortPlan.thenDo rankPlan).thenDo countedPlan).thenDo (Segments.packPlan Nat)

-- Sketch: Both sorts depend on the sparse input length; the
-- dictionary size and rank histogram are bounded by that length.
theorem plan_cost (x : Input) :
    plan.cost x ≤ FlatRuns.work (sortInput x)+Radix.work cellCount bound (sorted x)+
      14*cellCount x+32 := by
  have hs : cellCount (sorted x) ≤ cellCount x := by
    simpa [cellCount,sorted,cells,sortInput] using FlatRuns.output_length_le (sortInput x)
  let y := sorted x
  have hsize := Compression.compress_size cellCount bound label y
  have hr : (ranked y).2.1.1 ≤ cellCount y := hsize.1
  have hlen : (ranked y).2.2.length = cellCount y := hsize.2.2
  have hcounts : (counted (ranked y)).1.length = (ranked y).2.1.1 :=
    FlatRuns.counts_length _
  have hsort := FlatRuns.plan_cost_le (sortInput x)
  change (1+FlatRuns.plan.cost (sortInput x)+
      (((FlatRuns.output (sortInput x)).map (fun _ => 1+1)).sum+3)+1)+
    (Compression.plan cellCount bound label).cost y+
    ((1+FlatRuns.countsPlan.cost ((ranked y).2.1.1,(ranked y).2.2)+1)+
      (1+(((cells y).map (fun _ => 1+3)).sum+2))+1)+
    (Segments.packPlan Nat).cost (counted (ranked y)) ≤ _
  rw [Compression.plan_cost,FlatRuns.countsPlan_cost,Segments.packPlan_cost,hcounts,hlen]
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  unfold Compression.work
  change FlatRuns.plan.cost (sortInput x) ≤ FlatRuns.work (sortInput x) at hsort
  have h' : (FlatRuns.output (sortInput x)).length = cellCount y := by simp [y,sorted,cellCount,cells]
  rw [h']
  have h'' : (cells y).length = cellCount y := rfl
  rw [h'']
  have hcell : (cells y).length ≤ cellCount x := hs
  have hrw : Radix.work cellCount bound y = Radix.work cellCount bound (sorted x) := rfl
  rw [hrw]
  exact by omega

def work (x : Input) : Nat := FlatRuns.work (sortInput x)+
  ((bound x).log2+1)*(5*cellCount x+18)+3*cellCount x+11+14*cellCount x+32

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  have h := plan_cost x
  have hs : cellCount (sorted x) ≤ cellCount x := by
    simpa [cellCount,sorted,cells,sortInput] using FlatRuns.output_length_le (sortInput x)
  have hb : bound (sorted x) = bound x := rfl
  unfold Radix.work Radix.bits at h
  rw [hb] at h
  unfold work
  have hm := Nat.mul_le_mul_left ((bound x).log2+1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hs) 18)
  omega

set_option synthInstance.maxHeartbeats 200000 in
-- Growth search follows the retained source tuple.
instance : Growth work := by
  unfold work FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len sortInput
    bound radix cellCount cells
  dsimp only
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 8000000 in
-- Compile the two sparse rankings, local histogram, and payload pass.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.SparseRows
