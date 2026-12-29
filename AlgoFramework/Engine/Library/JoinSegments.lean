import Engine.Library.IndexFilter
import Engine.Segments
import MachineKit.Retain

/-! # Concatenation of two cumulative-offset segment tables

Copy the left table and relocate the right endpoints by the
number of left payload cells. The same read supports unshifted
copies of the concatenated payload. Empty rows are retained.
-/

namespace Engine.Library.JoinSegments
open Engine MachineKit.Control

abbrev Table := List Nat × List Nat
abbrev Input := Table × Table

def cell (a b : List Nat) (shift i : Nat) : Nat :=
  if i < a.length then Coordinates.read a i
  else shift + Coordinates.read b (i-a.length)

-- Sketch: The branch point separates the two valid index
-- intervals. In the second interval subtract the left length.
theorem cell_eq (a b : List Nat) (shift : Nat) :
    (List.range (a.length+b.length)).map (cell a b shift) =
      a ++ b.map (shift + ·) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    have hi : i < a.length + b.length := by simpa using h
    rw [List.getElem_map,List.getElem_range,cell]
    split
    · next h => rw [List.getElem_append_left h]; simp [Coordinates.read,h]
    · next h =>
      rw [List.getElem_append_right (by omega),List.getElem_map]
      simp [Coordinates.read,show i-a.length < b.length by omega]

theorem concat_eq (a b : List Nat) :
    (List.range (a.length+b.length)).map (cell a b 0) = a ++ b := by
  simp [cell_eq]

def count (x : Input) := x.1.1.length+x.2.1.length
def volume (x : Input) := x.1.2.length+x.2.2.length

def output (x : Input) : Table :=
  ((List.range (count x)).map (cell x.1.1 x.2.1 x.1.2.length),
    (List.range (volume x)).map (cell x.1.2 x.2.2 0))

def plan : Algorithm output :=
  ((Algorithm.fillRows count (fun x => cell x.1.1 x.2.1 x.1.2.length)).thenDo
    (Algorithm.fillRows (fun z : Input × List Nat => volume z.1)
      (fun z => cell z.1.1.2 z.1.2.2 0))).map (fun z => (z.1.2,z.2))

def work (x : Input) := 3*(count x+volume x)+9

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change count x+1+(2*count x+3)+(volume x+1+(2*volume x+3))+1 ≤ _
  unfold work
  omega

instance : Growth work := by
  unfold work count volume
  infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)

-- Sketch: Changing the base translates every endpoint equally.
theorem translate (xs : List (List Nat)) (offset base : Nat) :
    Segments.endsFrom (offset+base) xs = (Segments.endsFrom base xs).map (offset + ·) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    simp only [Segments.endsFrom,List.map_cons,Nat.add_assoc,ih]

theorem ends (xs ys : List (List Nat)) (base : Nat) :
    Segments.endsFrom base (xs++ys) =
      Segments.endsFrom base xs ++ Segments.endsFrom (base+xs.flatten.length) ys := by
  induction xs generalizing base with
  | nil => simp [Segments.endsFrom]
  | cons x xs ih =>
    simp only [List.cons_append,Segments.endsFrom,ih,List.flatten_cons,List.length_append,
      Nat.add_assoc]

-- Sketch: The payload is an ordinary append. The translated
-- ends are the suffix of the cumulative ends of the combined list.
theorem exact_output (xs ys : List (List Nat)) :
    output (Segments.encode xs,Segments.encode ys) = Segments.encode (xs++ys) := by
  simp only [output,count,volume,Segments.encode,cell_eq,ends,List.flatten_append,
    Nat.zero_add]
  have h := translate ys xs.flatten.length 0
  simpa using h.symm

end Engine.Library.JoinSegments
