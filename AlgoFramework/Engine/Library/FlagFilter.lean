import Engine.Library.Radix.Write
import Engine.Library.FlatRuns.Correct
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Retain indexed rows marked by a zero flag, in original order.
The output is compacted from a single allocated prefix. A missing
flag defaults to zero. No unpriced list filtering is performed. -/

namespace Engine.Library.FlagFilter
open Engine Engine.Library MachineKit.Control

abbrev Input := List Nat × List Nat

def keep (x : Input) (i : Nat) : Bool := decide (Coordinates.read x.2 i = 0)

def step (x : Input) (s : Radix.Cursor) (i : Nat) : Radix.Cursor :=
  if Coordinates.read x.2 i = 0 then (s.1+1,s.2.set s.1 i) else s

theorem step_eq (x : Input) (s : Radix.Cursor) (i : Nat) :
    step x s i = Radix.write (keep x) s i := by simp [step,keep,Radix.write]

def selected (x : Input) : Radix.Cursor :=
  (List.range x.1.length).foldl (step x) (0,List.replicate x.1.length 0)

def selectPlan : Algorithm (fun x : Input => (x,selected x)) :=
  (Algorithm.appendRowsNat (fun x : Input => x.1.length) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping step).prepare (fun z : Input × List Nat => (z.1.1.length,z.1,0,z.2)))

def entry (z : Input × Radix.Cursor) (i : Nat) : Nat :=
  Coordinates.read z.1.1 (Coordinates.read z.2.2 i)

def output (x : Input) : List Nat :=
  (List.range (selected x).1).map (entry (x,selected x))

def plan : Algorithm output :=
  selectPlan.thenDo (Algorithm.tabulateAction (fun z : Input × Radix.Cursor => z.2.1) entry)

theorem selected_eq (x : Input) :
    selected x = Radix.padded x.1.length ((List.range x.1.length).filter (keep x)) := by
  unfold selected
  rw [show step x = Radix.write (keep x) from funext (fun s => funext (step_eq x s))]
  simpa [Radix.padded] using Radix.write_all (keep x) x.1.length (List.range x.1.length) []
    (by simpa using List.length_filter_le (p := keep x) (List.range x.1.length))

theorem output_eq (x : Input) :
    output x = ((List.range x.1.length).filter (keep x)).map (Coordinates.read x.1) := by
  unfold output
  rw [selected_eq]
  apply List.ext_getElem
  · simp [Radix.padded]
  · intro i hi hj
    have hlt : i < ((List.range x.1.length).filter (keep x)).length := by simpa using hj
    simp [entry,Radix.padded,Coordinates.read,List.getElem?_append_left hlt,hlt]

theorem output_map (xs : List Nat) (p : Nat → Bool) :
    output (xs,xs.map (fun a => if p a then 0 else 1)) = xs.filter p := by
  rw [output_eq]
  have he : (List.range xs.length).filter (keep (xs,xs.map (fun a => if p a then 0 else 1))) =
      (List.range xs.length).filter (fun i => p (Coordinates.read xs i)) := by
    apply List.filter_congr
    intro i hi
    have hlt := List.mem_range.mp hi
    unfold keep
    simp [Coordinates.read,hlt]
  rw [he]
  change ((List.range xs.length).filter (p ∘ Coordinates.read xs)).map (Coordinates.read xs) = _
  rw [← List.filter_map,FlatRuns.read_range]

theorem output_length_le (x : Input) : (output x).length ≤ x.1.length := by
  rw [output_eq,List.length_map]
  simpa using List.length_filter_le (p := keep x) (List.range x.1.length)

def work (x : Input) : Nat := 6*x.1.length+11

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h : (selected x).1 ≤ x.1.length := by
    rw [selected_eq]
    exact (List.length_filter_le (p := keep x) (List.range x.1.length)).trans (by simp)
  change ((x.1.length+1)+(1+(2*x.1.length+3+1)))+
    ((selected x).1+1+(2*(selected x).1+3)+1) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

build_word compiled from solves

end Engine.Library.FlagFilter
