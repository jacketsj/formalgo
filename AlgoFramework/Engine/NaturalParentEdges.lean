import Engine.Library.FlatRuns.ExpandKeep
import Engine.Library.FlatRuns.Correct
import Engine.RetainedFold
import Engine.Library.Radix.Write
import MachineKit.QuoteInvariantProgram
import MachineKit.WordDispatch

/-! # Materialize only the edges incident to a marked parent

A retained combined outgoing/incoming CSR table is queried twice
per listed vertex, in the parent's own order. Incoming edges
whose tails have a parent mark are skipped. The output is a
single packed cursor of encoded retained edge IDs. Its capacity
is the actual incidence volume, not the global edge count.
-/

namespace Engine.NaturalParentEdges

open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × Nat × List Nat × (List Nat × List Nat) × List Nat × List Nat
abbrev Saved := Nat × List Nat × List Nat × List Nat
abbrev Expanded := Input × List Nat
abbrev Output := Input × Radix.Cursor

def vertices (x : Input) : List Nat := x.2.2.1
def csr (x : Input) : List Nat × List Nat := x.2.2.2.1
def tails (x : Input) : List Nat := x.2.2.2.2.1
def marks (x : Input) : List Nat := x.2.2.2.2.2
def radix (x : Input) : Nat := x.2.1

def queryCount (x : Input) : Nat := 2*(vertices x).length

def query (x : Input) (i : Nat) : Nat × Nat :=
  (i%2,Coordinates.read (vertices x) (i/2)+(i%2)*x.1)

def queries (x : Input) : List (Nat × Nat) :=
  (List.range (queryCount x)).map (query x)

def expandInput (x : Input) : FlatRuns.Expand.Input := (radix x,csr x,queries x)

def expandPrepare (z : Input × List (Nat × Nat)) : FlatRuns.Expand.Input × Saved :=
  ((radix z.1,csr z.1,z.2),z.1.1,vertices z.1,tails z.1,marks z.1)

def expandFinish (z : (FlatRuns.Expand.Input × List Nat) × Saved) : Expanded :=
  ((z.2.1,z.1.1.1,z.2.2.1,z.1.1.2.1,z.2.2.2.1,z.2.2.2.2),z.1.2)

def expanded (x : Input) : Expanded := (x,FlatRuns.Expand.output (expandInput x))

def queryPlan : Algorithm (fun x : Input => (x,queries x)) :=
  Algorithm.fillRows queryCount query

def expandPlan : Algorithm expanded :=
  ((queryPlan.thenDo ((FlatRuns.Expand.keepPlan.first Saved).prepare expandPrepare)).map
    expandFinish)

def keep (x : Input) (z : Nat) : Bool :=
  decide (z/radix x = 0 ∨ Coordinates.read (marks x)
    (Coordinates.read (tails x) (z%radix x)) = 0)

def filterStep (z : Expanded) (s : Radix.Cursor) (i : Nat) : Radix.Cursor :=
  let a := Coordinates.read z.2 i
  if a/radix z.1 = 0 then (s.1+1,s.2.set s.1 a)
  else if Coordinates.read (marks z.1)
      (Coordinates.read (tails z.1) (a%radix z.1)) = 0 then (s.1+1,s.2.set s.1 a)
  else s

theorem filterStep_eq (z : Expanded) (s : Radix.Cursor) (i : Nat) :
    filterStep z s i = Radix.write (keep z.1) s (Coordinates.read z.2 i) := by
  by_cases h₀ : Coordinates.read z.2 i/radix z.1 = 0 <;>
    by_cases h₁ : Coordinates.read (marks z.1)
      (Coordinates.read (tails z.1) (Coordinates.read z.2 i%radix z.1)) = 0 <;>
    simp only [filterStep,Radix.write,keep,h₀,h₁,or_true,true_or,or_false,false_or,
      decide_true,decide_false,if_true,if_false,reduceCtorEq]

def filtered (z : Expanded) : Output :=
  (z.1,(List.range z.2.length).foldl (filterStep z) (0,List.replicate z.2.length 0))

def filterPlan : Algorithm filtered :=
  ((Algorithm.appendRowsNat (fun z : Expanded => z.2.length) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping filterStep).prepare (fun z : Expanded × List Nat =>
      (z.1.2.length,z.1,0,z.2)))).map (fun z => (z.1.1,z.2))

def output (x : Input) : Output := filtered (expanded x)

def plan : Algorithm output := expandPlan.thenDo filterPlan

/-- Active retained edge IDs in their original parent order. -/
def ids (x : Input) : List Nat :=
  ((output x).2.2.take (output x).2.1).map (fun z => z%radix x)

-- Sketch: The filter writes precisely the selected encoded
-- records, keeping their relative order in the allocated prefix.
theorem filter_exact (z : Expanded) :
    (filtered z).2 = Radix.padded z.2.length (z.2.filter (keep z.1)) := by
  unfold filtered
  dsimp only
  have he : filterStep z = fun s i => Radix.write (keep z.1) s (Coordinates.read z.2 i) :=
    funext (fun s => funext (filterStep_eq z s))
  rw [he]
  have h := Radix.write_all (keep z.1) z.2.length z.2 [] (by
    simpa using List.length_filter_le (p := keep z.1) z.2)
  rw [← List.foldl_map]
  rw [show (List.range z.2.length).map (Coordinates.read z.2) = z.2 from
    FlatRuns.read_range z.2]
  simpa [Radix.padded] using h

-- Sketch: The decoded prefix removes only the role label.
theorem ids_eq (x : Input) :
    ids x = ((FlatRuns.Expand.output (expandInput x)).filter (keep x)).map (fun z => z%radix x) := by
  unfold ids output
  rw [filter_exact]
  simp [expanded,Radix.padded]

def volume (x : Input) : Nat := FlatRuns.Expand.volume (expandInput x)

-- Sketch: Two queries per active vertex, one expansion of the
-- selected rows, then an allocated linear filter over those
-- occurrences. The global CSR size is not scanned per parent.
theorem plan_cost (x : Input) : plan.cost x ≤ 6*volume x+14*queryCount x+25 := by
  have he := FlatRuns.Expand.keepPlan_cost (expandInput x)
  have hv : (expanded x).2.length = volume x := by
    unfold expanded volume
    rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length]
    rfl
  have hl : FlatRuns.Expand.len (expandInput x) = queryCount x := by simp [FlatRuns.Expand.len,expandInput,queries]
  unfold FlatRuns.Expand.work at he
  rw [hl] at he
  change (queryCount x+1+(2*queryCount x+3))+
    (1+FlatRuns.Expand.keepPlan.cost (expandInput x))+1+
    (((expanded x).2.length+1)+(1+(2*(expanded x).2.length+3+1))+1) ≤ _
  rw [hv]
  exact by unfold volume; omega

def work (x : Input) : Nat := 6*volume x+14*queryCount x+25

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

end Engine.NaturalParentEdges
