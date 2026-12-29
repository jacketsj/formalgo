import Engine.Library.PrependSegment

/-! # Prefixing a row preserves every segment address

The payload is an ordinary concatenation after relocating the
old keys. The new headers contain the exact shifted start offsets.
-/

namespace Engine.Library.PrependSegment
open Engine

def pack (xs : List (List Nat)) : Table :=
  (xs.flatten,xs.length,(List.range xs.length).map (fun i =>
    (Segments.start (Segments.encode xs) i, (Coordinates.read xs i).length)))

theorem payload (d : Nat) (a : List Nat) (t : Table) :
    (table (d,a,t)).1 = a ++ t.1.map (d+·) := by
  apply List.ext_getElem
  · simp [table,size]
  · intro i hi hj
    simp only [table,List.getElem_map,List.getElem_range,key]
    split
    · next ha =>
      simp [List.getElem_append_left ha,Coordinates.read,ha]
    · next ha =>
      have hb : i-a.length < t.1.length := by
        simp only [List.length_append,List.length_map] at hj
        omega
      rw [List.getElem_append_right (by omega),List.getElem_map]
      simp [Coordinates.read,hb]

def relocate (d : Nat) (xs : List (List Nat)) := xs.map (fun r => r.map (d+·))

theorem start (d : Nat) (a : List Nat) {xs : List (List Nat)} {i : Nat} (hi : i < xs.length) :
    Segments.start (Segments.encode (a :: relocate d xs)) (i+1) =
      a.length + Segments.start (Segments.encode xs) i := by
  rw [Segments.start_encode (by simp [relocate]; omega),Segments.start_encode hi.le]
  simp [relocate,Function.comp_def,List.length_flatten]

-- Sketch: Read the zeroth header directly and reduce each successor
-- index to the old header shifted by the new prefix length.
theorem table_pack (d : Nat) (a : List Nat) (xs : List (List Nat)) :
    table (d,a,pack xs) = pack (a :: relocate d xs) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [payload]
    simp [pack,relocate,List.map_flatten]
  · simp [table,rows,pack,relocate]
  · apply List.ext_getElem
    · simp [table,rows,pack,relocate]
    · intro i hi hj
      have h : i < xs.length+1 := by simpa [table,rows,pack] using hi
      cases i with
      | zero =>
        simp [table,pack,header,Coordinates.read,Segments.start]
      | succ i =>
        have hi' : i < xs.length := by omega
        simp only [table,pack,List.getElem_map,List.getElem_range,header,shift]
        rw [start d a hi']
        simp [Coordinates.read,relocate,hi']

end Engine.Library.PrependSegment
