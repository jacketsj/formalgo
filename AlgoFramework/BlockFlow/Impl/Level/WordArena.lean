import Engine.RetainedFold
import Engine.PlanAllocation
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Local arena traversal for the recursive level

Pending parents occupy disjoint contiguous ranges of one vertex
arena. A local mask partitions a copied parent range stably, then
the child ranges share the same arena. Leaf labels are written
directly to original vertex positions. -/
namespace BlockFlow.Impl.Level.WordArena
open Engine MachineKit.Control

/-- Range start, size, remaining depth, label prefix, place value. -/
abbrev Frame := Nat × Nat × Nat × Nat × Nat
def start (f : Frame) := f.1
def len (f : Frame) := f.2.1
def depth (f : Frame) := f.2.2.1
def label (f : Frame) := f.2.2.2.1
def place (f : Frame) := f.2.2.2.2
abbrev Slice := Frame × List Nat
def cell (x : Slice) (i : Nat) := Coordinates.read x.2 (start x.1+i)
def read (x : Slice) := (List.range (len x.1)).map (cell x)
def readPlan : Algorithm (fun x : Slice => (x,read x)) := Algorithm.fillRows (fun x : Slice => len x.1) cell
def readWork (x : Slice) := 3*len x.1+4
theorem read_solves : readPlan.kernel.Solves (fun x y => y=(x,read x)) readWork := by
  apply readPlan.correct.bound; intro x; change len x.1+1+(2*len x.1+3)≤_; unfold readWork; omega

abbrev Leaf := (Frame × List Nat) × List Nat
def scatterStep (x : Slice) (s : List Nat) (i : Nat) := s.set (cell x i) (label x.1)
def scatter (x : Leaf) := (List.range (len x.1.1)).foldl (scatterStep x.1) x.2
def scatterPlan : Algorithm (fun x : Leaf => (x.1,scatter x)) := (Algorithm.rangeFoldKeeping scatterStep).prepare (fun x : Leaf => (len x.1.1,x.1,x.2))
def scatterWork (x : Leaf) := 2*len x.1.1+5
theorem scatter_solves : scatterPlan.kernel.Solves (fun x y => y=(x.1,scatter x)) scatterWork := by
  apply scatterPlan.correct.bound; intro x; change 1+(2*len x.1.1+3+1)≤_; unfold scatterWork; omega

/-- Original frame, copied local vertices, local mask. -/
abbrev Local := Frame × List Nat × List Nat
abbrev Input := Local × List Nat
abbrev Acc := Nat × Nat × List Nat
abbrev Counted := (Local × Nat) × List Nat
def left (x : Local) (i : Nat) := Coordinates.read x.2.2 i≠0
instance (x : Local) (i : Nat) : Decidable (left x i) := inferInstanceAs (Decidable (_ ≠ _))
def countStep (x : Local) (s i : Nat) := s+if left x i then 1 else 0
def count (x : Local) := (List.range (len x.1)).foldl (countStep x) 0
def countPlan : Algorithm (fun x : Local => (x,count x)) := (Algorithm.rangeFoldKeeping countStep).prepare (fun x : Local => (len x.1,x,0))
def countWork (x : Local) := 2*len x.1+5
theorem count_solves : countPlan.kernel.Solves (fun x y => y=(x,count x)) countWork := by
  apply countPlan.correct.bound; intro x; change 1+(2*len x.1+3+1)≤_; unfold countWork; omega

def step (x : Local) (s : Acc) (i : Nat) : Acc :=
  let v := Coordinates.read x.2.1 i
  if left x i then (s.1+1,s.2.1,s.2.2.set s.1 v) else (s.1,s.2.1+1,s.2.2.set s.2.1 v)
def written (z : Counted) : Acc := (List.range (len z.1.1.1)).foldl (step z.1.1) (start z.1.1.1,start z.1.1.1+z.1.2,z.2)
def writePlan : Algorithm (fun z : Counted => (z.1.1,z.1.2,written z)) :=
  (((Algorithm.rangeFoldKeeping step).first Nat).prepare (fun z : Counted => ((len z.1.1.1,z.1.1,(start z.1.1.1,start z.1.1.1+z.1.2,z.2)),z.1.2))).map (fun z => (z.1.1,z.2,z.1.2))
def partition (x : Input) : Local × Nat × List Nat := (x.1,count x.1,(written ((x.1,count x.1),x.2)).2.2)
def partitionPlan : Algorithm partition := ((countPlan.first (List Nat)).thenDo writePlan).map (fun z => (z.1,z.2.1,z.2.2.2.2))
def partitionWork (x : Input) := 4*len x.1.1+12

-- Sketch: A count and stable write scan visit each local source
-- position twice. The arena is moved through both scans.
theorem partition_solves : partitionPlan.kernel.Solves (fun x y => y=partition x) partitionWork := by
  apply partitionPlan.correct.bound; intro x
  change (1+(2*len x.1.1+3+1))+(1+(2*len x.1.1+3+1)+1)+1≤_
  unfold partitionWork; omega

-- Sketch: Counting one left bit per row cannot exceed source length.
theorem count_le (x : Local) : count x≤len x.1 := by
  have h (j : Nat) : (List.range j).foldl (countStep x) 0≤j := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,countStep]; split <;> omega
  exact h _

-- Sketch: Each branch replaces one arena cell, preserving allocation.
theorem write_length (z : Counted) : (written z).2.2.length=z.2.length := by
  have h (is : List Nat) (s : Acc) : (is.foldl (step z.1.1) s).2.2.length=s.2.2.length := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons,ih,step]; split <;> simp
  exact h ..

instance : Growth readWork := by unfold readWork len; infer_instance
instance : Growth scatterWork := by unfold scatterWork len; infer_instance
instance : Growth partitionWork := by unfold partitionWork len; infer_instance
noncomputable def readTree : InvariantProgram readPlan.kernel := .infer _
noncomputable def scatterTree : InvariantProgram scatterPlan.kernel := .infer _
noncomputable def partitionTree : InvariantProgram partitionPlan.kernel := .infer _
noncomputable def readCode := compile_invariant_region(readTree)
noncomputable def scatterCode := compile_invariant_region(scatterTree)
noncomputable def partitionCode := compile_invariant_region(partitionTree)
build_word readCompiled from (Mobile.certificate readCode read_solves)
build_word scatterCompiled from (Mobile.certificate scatterCode scatter_solves)
build_word partitionCompiled from (Mobile.certificate partitionCode partition_solves)
end BlockFlow.Impl.Level.WordArena
