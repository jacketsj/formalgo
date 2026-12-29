import Engine.Library.NaturalDirectedIncidence

/-! The two role ranges in the physical incidence table recover
the existing outgoing and incoming fiber rows exactly. A loop
appears once in each role range, independently of parallel edges. -/

namespace Engine.Library.NaturalIncidence.Directed

open Engine Engine.Library

variable {n m : Nat}

def outKey (f : Fin m → Fin n) (e : Fin m) : Fin (2*n) :=
  ⟨(f e).val,by have := (f e).isLt; omega⟩

def inKey (f : Fin m → Fin n) (e : Fin m) : Fin (2*n) :=
  ⟨n+(f e).val,by have := (f e).isLt; omega⟩

def outRow (v : Fin n) : Fin (2*n) := ⟨v.val,by have := v.isLt; omega⟩
def inRow (v : Fin n) : Fin (2*n) := ⟨n+v.val,by have := v.isLt; omega⟩

def finiteInput (f g : Fin m → Fin n) := Endpoint.finiteInput f g

def roleRows (f g : Fin m → Fin n) : List (List Nat) :=
  List.ofFn (fun v : Fin (2*n) =>
    ((List.finRange m).filter (fun e => decide (outKey f e = v ∨ inKey g e = v))).map Fin.val)

-- Sketch: The role translation changes just the second endpoint
-- label, independently of the original edge position.
theorem lifted_finite (f g : Fin m → Fin n) :
    lifted (finiteInput f g) = Endpoint.finiteInput (outKey f) (inKey g) := by
  simp [lifted,finiteInput,Endpoint.finiteInput,List.map_ofFn,Function.comp_def,outKey,inKey]

-- Sketch: Every outgoing role label is below n, and every
-- incoming role label is at least n.
theorem output_finite (f g : Fin m → Fin n) :
    output (finiteInput f g) = Segments.encode (roleRows f g) := by
  rw [output,lifted_finite,Endpoint.output_finite]
  · rfl
  · intro e h
    have h' := congrArg Fin.val h
    change (f e).val = n+(g e).val at h'
    have := (f e).isLt
    omega

-- Sketch: The low role slice selects only tails; its original
-- edge IDs remain in the exact order of the finite fiber.
theorem outgoing (f g : Fin m → Fin n) (v : Fin n) :
    Segments.slice (output (finiteInput f g)) v.val =
      ((List.finRange m).filter (fun e => f e = v)).map Fin.val := by
  have h : v.val < (roleRows f g).length := by
    simp only [roleRows,List.length_ofFn]
    have := v.isLt
    omega
  rw [output_finite,Segments.slice_encode h]
  simp only [roleRows,List.getElem_ofFn]
  congr 1
  apply List.filter_congr
  intro e he
  change decide (outKey f e = outRow v ∨ inKey g e = outRow v) = decide (f e = v)
  have hh : inKey g e ≠ outRow v := by
    intro h
    have h' := congrArg Fin.val h
    change n+(g e).val = v.val at h'
    have := v.isLt
    omega
  simp only [hh,or_false]
  simp [outKey,outRow,Fin.ext_iff]

-- Sketch: The high role slice selects only heads; the offset
-- row label is removed without changing its payload indices.
theorem incoming (f g : Fin m → Fin n) (v : Fin n) :
    Segments.slice (output (finiteInput f g)) (n+v.val) =
      ((List.finRange m).filter (fun e => g e = v)).map Fin.val := by
  have h : n+v.val < (roleRows f g).length := by
    simp only [roleRows,List.length_ofFn]
    have := v.isLt
    omega
  rw [output_finite,Segments.slice_encode h]
  simp only [roleRows,List.getElem_ofFn]
  congr 1
  apply List.filter_congr
  intro e he
  change decide (outKey f e = inRow v ∨ inKey g e = inRow v) = decide (g e = v)
  have hh : outKey f e ≠ inRow v := by
    intro h
    have h' := congrArg Fin.val h
    change (f e).val = n+v.val at h'
    have := (f e).isLt
    omega
  simp only [hh,false_or]
  simp [inKey,inRow,Fin.ext_iff]

end Engine.Library.NaturalIncidence.Directed
