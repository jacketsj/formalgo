import Engine.Library.Radix.Write
import Engine.Segments
import Engine.RetainedFold
import Engine.CallRange
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Expand sparse row queries into flat labeled records.
Every query chooses a source row in an offset/payload table.
A first pass counts the requested cells; one allocation and
nested indexed loops then emit exactly the chosen records.
No row is copied or reallocated during its traversal. -/

namespace Engine.Library.FlatRuns.Expand
open Engine Engine.Library MachineKit.Control

/-- Encoding base, source row ends and natural payload, and
actual queries (label, source row). -/
abbrev Input := ℕ × (List ℕ × List ℕ) × List (ℕ × ℕ)
abbrev Cursor := Nat × List Nat

def len (x : Input) := x.2.2.length
def query (x : Input) (i : ℕ) := Coordinates.read x.2.2 i

/-- Even an invalid offset table cannot request more than its
remaining physical payload. -/
def size (x : Input) (i : ℕ) : ℕ :=
  min (Segments.size x.2.1 (query x i).2)
    (x.2.1.2.length-Segments.start x.2.1 (query x i).2)

/-- Encode one labeled cell by its supplied common natural radix. -/
def entry (x : Input) (i j : ℕ) : ℕ :=
  (query x i).1*x.1+Coordinates.read x.2.1.2 (Segments.start x.2.1 (query x i).2+j)

/-- The actual number of requested payload cells. -/
def volume (x : Input) := ((List.range (len x)).map (size x)).sum

/-- First count the total output size without emitting any record. -/
def addSize (x : Input) (s i : ℕ) : ℕ := s+size x i

def volumePlan : Algorithm (fun x : Input => (x,volume x)) :=
  ((Algorithm.rangeFoldKeeping addSize).prepare (fun x : Input => (len x,x,0))).congr (fun x => by
    have h (is : List ℕ) (a : ℕ) :
        is.foldl (addSize x) a = a+(is.map (size x)).sum := by
      induction is generalizing a with
      | nil => simp
      | cons i is ih => simp [addSize,ih,Nat.add_assoc]
    simp [volume,h])

/-- Allocate precisely the counted number of output words. -/
def initial (x : Input) : Input × Cursor :=
  (x,0,List.replicate (volume x) 0)

def allocatePlan : Algorithm initial :=
  (volumePlan.thenDo (Algorithm.appendRowsNat Prod.snd (fun _ => 0))).map
    (fun z => (z.1.1,0,z.2))

/-- Write one encoded cell at the mutable output cursor. -/
def emit (z : Input × ℕ) (s : Cursor) (j : ℕ) : Cursor :=
  (s.1+1,s.2.set s.1 (entry z.1 z.2 j))

/-- The per-query pass carries the same output allocation. -/
def rowStep (x : Input) (s : Cursor) (i : ℕ) : Cursor :=
  (List.range (size x i)).foldl (emit (x,i)) s

def rowPlan : Algorithm (fun z : Input × Cursor × ℕ => rowStep z.1 z.2.1 z.2.2) :=
  ((Algorithm.rangeFoldKeeping emit).prepare
    (fun z : Input × Cursor × ℕ => (size z.1 z.2.2,(z.1,z.2.2),z.2.1))).map Prod.snd

-- Sketch: The inner loop pays fixed work per actual visited cell.
theorem rowPlan_cost (z : Input × Cursor × ℕ) :
    rowPlan.cost z = 2*size z.1 z.2.2+6 := by
  change 1+(2*size z.1 z.2.2+3+1)+1=_
  omega

/-- The complete expansion returns the one preallocated payload. -/
def output (x : Input) : List ℕ :=
  ((List.range (len x)).foldl (rowStep x) (initial x).2).2

def plan : Algorithm output :=
  (allocatePlan.thenDo (Algorithm.rangeCallsBounded len rowStep rowPlan
    (fun x i => 2*size x i+6) (fun z => (rowPlan_cost z).le))).map (fun z => z.2.2)

/-- Exact bound proportional to query count and visited source cells. -/
def work (x : Input) := 3*volume x+11*len x+11

-- Sketch: The count pass visits each query once. The second
-- pass pays one allocation plus each actual inner row visit.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change (1+(2*len x+3+1)+(volume x+1)+1)+
    (((List.range (len x)).map (fun i => 2*size x i+6+3)).sum+3)+1≤_
  have h (is : List ℕ) : ((is.map fun i => 2*size x i+6+3).sum) =
      2*(is.map (size x)).sum+9*is.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rw [h,List.length_range,show ((List.range (len x)).map (size x)).sum=volume x from rfl]
  unfold work
  omega

/-- Logical row expansion, in the actual query order. -/
def row (x : Input) (i : ℕ) : List ℕ := (List.range (size x i)).map (entry x i)

-- Sketch: Every requested cell has exactly one output record.
theorem row_length (x : Input) (i : ℕ) : (row x i).length=size x i := by simp [row]

-- Sketch: The global prefix count equals the sum of the selected
-- row lengths, including rows with no cells.
theorem expansion_length (x : Input) (is : List ℕ) :
    (is.flatMap (row x)).length=(is.map (size x)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [row_length,ih]

/-- The actual sparse output is the concatenation of requested
rows, in the exact query and source-row index order. -/
-- Sketch: Each row writes its entries into the unused portion
-- of a padded prefix. Concatenating the rows consumes exactly
-- the allocated output size.
theorem output_eq (x : Input) :
    output x=(List.range (len x)).flatMap (row x) := by
  have hrow (i : ℕ) (ys : List ℕ) (N : ℕ) (hfit : ys.length+size x i≤N) :
      rowStep x (Radix.padded N ys) i=Radix.padded N (ys++row x i) := by
    unfold rowStep
    have h := Radix.write_all (fun _ => true) N (row x i) ys (by simp [row_length]; exact hfit)
    simp only [List.filter_true] at h
    rw [row,List.foldl_map] at h
    exact h
  have hall (is ys : List ℕ) (N : ℕ) (hfit : ys.length+(is.map (size x)).sum≤N) :
      is.foldl (rowStep x) (Radix.padded N ys)=Radix.padded N (ys++is.flatMap (row x)) := by
    induction is generalizing ys with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons,hrow i ys N (by simp at hfit; omega),
        ih (ys++row x i) (by simp [row_length] at hfit ⊢ <;> omega)]
      simp [List.append_assoc]
  unfold output
  rw [show (initial x).2=Radix.padded (volume x) [] from by simp [initial,Radix.padded]]
  rw [hall _ [] _ (by simp [volume])]
  simp only [List.nil_append,Radix.padded]
  rw [expansion_length]
  simp [volume]

/-- The actual volume cannot exceed the product of query and
source payload lengths. This coarse bound is for machine
growth only; the runtime charge uses the actual volume. -/
-- Sketch: Each clipped query visits at most the physical payload.
theorem volume_le (x : Input) : volume x≤len x*x.2.1.2.length := by
  have h (is : List ℕ) : (is.map (size x)).sum≤ is.length*x.2.1.2.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have hs : size x i≤ x.2.1.2.length := (min_le_right _ _).trans (Nat.sub_le _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact (h (List.range (len x))).trans_eq (by rw [List.length_range])

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

attribute [charge_atom] work

instance : Growth work := by
  letI : Growth (fun x : Input => 3*(len x*x.2.1.2.length)+11*len x+11) := by
    unfold len
    infer_instance
  exact Growth.of_le (g:=fun x : Input => 3*(len x*x.2.1.2.length)+11*len x+11) (by
    intro x
    unfold work
    gcongr
    exact volume_le x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
build_word compiled from solves

end Engine.Library.FlatRuns.Expand
