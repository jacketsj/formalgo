import Engine.Library.SparseRows
import Engine.Library.FlatRuns.ExpandKeep
import Engine.Library.FlatRuns.ExpandCorrect
import Engine.PlanAllocation

/-! # Restrict a sparse represented cut family to one parent

The global inverse membership CSR is retained. A query for each
active vertex gathers only its occupied memberships, labeling
records by the compact local rank. Sorting the swapped keys and
compressing only their encountered cut IDs produces the local
nonempty rows, with duplicates suppressed and original cut order
preserved. No global family-sized table is created per parent.
-/

namespace Engine.NaturalParentCuts

open Engine Engine.Library MachineKit.Control

abbrev Table := List Nat × List Nat
/-- Original cut count, local vertex size, parent vertices, inverse rows. -/
abbrev Input := Nat × Nat × List Nat × Table
abbrev Expanded := Input × List Nat
abbrev Output := Input × Table

def cutCount (x : Input) : Nat := x.1
def size (x : Input) : Nat := x.2.1
def vertices (x : Input) : List Nat := x.2.2.1
def members (x : Input) : Table := x.2.2.2
def active (x : Input) : Nat := (vertices x).length
def base (x : Input) : Nat := cutCount x+1
def radix (x : Input) : Nat := size x+3

def query (x : Input) (i : Nat) : Nat × Nat := (i,Coordinates.read (vertices x) i)
def queries (x : Input) : List (Nat × Nat) := (List.range (active x)).map (query x)
def expandInput (x : Input) : FlatRuns.Expand.Input := (base x,members x,queries x)
def expanded (x : Input) : Expanded := (x,FlatRuns.Expand.output (expandInput x))

def queryPlan : Algorithm (fun x : Input => (x,queries x)) := Algorithm.fillRows active query

def expandPrepare (z : Input × List (Nat × Nat)) : FlatRuns.Expand.Input × (Nat × Nat × List Nat) :=
  ((base z.1,members z.1,z.2),cutCount z.1,size z.1,vertices z.1)

def expandFinish (z : (FlatRuns.Expand.Input × List Nat) × (Nat × Nat × List Nat)) : Expanded :=
  ((z.2.1,z.2.2.1,z.2.2.2,z.1.1.2.1),z.1.2)

def expandPlan : Algorithm expanded :=
  ((queryPlan.thenDo ((FlatRuns.Expand.keepPlan.first (Nat × Nat × List Nat)).prepare expandPrepare)).map
    expandFinish)

def swap (x : Input) (z : Nat) : Nat := (z%base x)*radix x+z/base x

def swapped (z : Expanded) : Expanded := (z.1,z.2.map (swap z.1))

def swapPlan : Algorithm swapped :=
  let a := Algorithm.mapCaptured (fun (t : Nat × Nat) (z : Nat) => (z%t.1)*t.2+z/t.1)
    (Algorithm.act (fun z : (Nat × Nat) × Nat => (z.2%z.1.1)*z.1.2+z.2/z.1.1))
  ((a.first Input).prepare (fun z : Expanded => ((z.2,base z.1,radix z.1),z.1))).map Prod.swap

def sparseInput (z : Expanded) : SparseRows.Input := (radix z.1,cutCount z.1,z.2)

def grouped (x : Input) : Output :=
  let z := swapped (expanded x)
  (z.1,SparseRows.output (sparseInput z))

def groupPlan : Algorithm (fun z : Expanded => (z.1,SparseRows.output (sparseInput z))) :=
  ((SparseRows.plan.first Input).prepare (fun z : Expanded => (sparseInput z,z.1))).map Prod.swap

set_option maxHeartbeats 12000000 in
-- Retained source layout is shared across all three sparse passes.
def plan : Algorithm grouped := (expandPlan.thenDo swapPlan).thenDo groupPlan

def volume (x : Input) : Nat := FlatRuns.Expand.volume (expandInput x)

theorem expanded_length (x : Input) : (expanded x).2.length = volume x := by
  unfold expanded volume
  rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length]
  rfl

-- Sketch: The cost of the local query and swap passes is linear
-- in the active list and actual membership volume. The remaining
-- charge is precisely the sparse row grouping work.
set_option maxHeartbeats 12000000 in
theorem plan_cost (x : Input) : plan.cost x ≤
    SparseRows.work (sparseInput (swapped (expanded x)))+7*volume x+14*active x+23 := by
  have he := FlatRuns.Expand.keepPlan_cost (expandInput x)
  have hl : FlatRuns.Expand.len (expandInput x) = active x := by simp [FlatRuns.Expand.len,expandInput,queries]
  have hsg (z : SparseRows.Input) : SparseRows.plan.cost z ≤ SparseRows.work z := by
    have h := SparseRows.plan_cost z
    have hs : SparseRows.cellCount (SparseRows.sorted z) ≤ SparseRows.cellCount z := by
      simpa [SparseRows.cellCount,SparseRows.sorted,SparseRows.cells,SparseRows.sortInput] using
        FlatRuns.output_length_le (SparseRows.sortInput z)
    have hb : SparseRows.bound (SparseRows.sorted z) = SparseRows.bound z := rfl
    unfold Radix.work Radix.bits at h
    rw [hb] at h
    unfold SparseRows.work
    have hm := Nat.mul_le_mul_left ((SparseRows.bound z).log2+1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hs) 18)
    omega
  change (active x+1+(2*active x+3))+
    (1+FlatRuns.Expand.keepPlan.cost (expandInput x))+1+
    (1+(((expanded x).2.map (fun _ => 1+3)).sum+2)+1)+
    (1+SparseRows.plan.cost (sparseInput (swapped (expanded x)))+1) ≤ _
  have hgroup := hsg (sparseInput (swapped (expanded x)))
  simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id,expanded_length]
  unfold FlatRuns.Expand.work at he
  rw [hl] at he
  change FlatRuns.Expand.keepPlan.cost (expandInput x) ≤ 3*volume x+11*active x+11 at he
  omega

def keyBound (x : Input) : Nat := cutCount x*radix x+radix x

def work (x : Input) : Nat := ((keyBound x).log2+1)*(5*volume x+18)+
  ((cutCount x).log2+1)*(5*volume x+18)+36*volume x+14*active x+100

-- Sketch: Both dictionaries are bounded by the expanded
-- local incidence count. The radix bounds retain only the
-- logarithm of the original row universe.
set_option maxHeartbeats 8000000 in
theorem solves : plan.kernel.Solves (fun x y => y = grouped x) work := by
  apply plan.correct.bound
  intro x
  have h := plan_cost x
  unfold SparseRows.work FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len at h
  change plan.cost x ≤ ((keyBound x).log2+1)*(5*((expanded x).2.map (swap x)).length+18)+
    3*((expanded x).2.map (swap x)).length+11+(4*((expanded x).2.map (swap x)).length+8)+
    5*((expanded x).2.map (swap x)).length+12+
    ((cutCount x).log2+1)*(5*((expanded x).2.map (swap x)).length+18)+
    3*((expanded x).2.map (swap x)).length+11+14*((expanded x).2.map (swap x)).length+32+
    7*volume x+14*active x+23 at h
  simp only [List.length_map,expanded_length] at h
  unfold work
  omega

instance : Growth work := by
  let B (x : Input) := active x*(members x).2.length
  have hB (x : Input) : volume x ≤ B x := by
    simpa [volume,B,expandInput,FlatRuns.Expand.len,queries] using FlatRuns.Expand.volume_le (expandInput x)
  letI : Growth (fun x : Input => ((keyBound x).log2+1)*(5*B x+18)+
      ((cutCount x).log2+1)*(5*B x+18)+36*B x+14*active x+100) := by
    haveI : Growth B := by
      unfold B active vertices members
      infer_instance
    haveI : Growth keyBound := by
      unfold keyBound radix cutCount size
      infer_instance
    haveI : Growth cutCount := by
      unfold cutCount
      infer_instance
    haveI : Growth active := by
      unfold active vertices
      infer_instance
    infer_instance
  exact Growth.of_le (g := fun x : Input => ((keyBound x).log2+1)*(5*B x+18)+
      ((cutCount x).log2+1)*(5*B x+18)+36*B x+14*active x+100) (by
    intro x
    unfold work
    gcongr <;> exact hB x)

attribute [charge_atom] work

end Engine.NaturalParentCuts
