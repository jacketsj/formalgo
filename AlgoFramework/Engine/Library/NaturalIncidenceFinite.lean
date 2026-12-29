import Engine.Library.NaturalIncidenceCorrect
import Engine.Library.Fibers

/-! # Exact packed encoding of finite-key fibers

The same CSR backend supplies outgoing, incoming and other
sparse inverse-index rows. Finite indices are encoded by their
natural values without relabeling any occurrence.
-/

namespace Engine.Library.NaturalIncidence

open Engine

variable {n m : Nat}

def finiteInput (f : Fin m → Fin n) : Input := (n,List.ofFn (fun e => (f e).val))

private theorem finRange_values (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_finRange]

private theorem label_finite (f : Fin m → Fin n) (i : Fin m) :
    label (finiteInput f) i.val = (f i).val := by
  simp [finiteInput,label,Coordinates.read,i.isLt]

theorem finite_valid (f : Fin m → Fin n) : Valid (finiteInput f) := by
  intro i hi
  have h : i < m := by simpa [finiteInput,len] using hi
  exact (label_finite f ⟨i,h⟩ ▸ (f ⟨i,h⟩).isLt : label (finiteInput f) i < n)

-- Sketch: Naturalizing the finite source positions preserves
-- their ascending order. The natural key test is equivalent
-- to equality of the original finite labels.
theorem row_finite (f : Fin m → Fin n) (v : Fin n) :
    row (finiteInput f) v.val = ((List.finRange m).filter (fun e => f e = v)).map Fin.val := by
  unfold row
  have hlen : len (finiteInput f) = m := by simp [finiteInput,len]
  rw [hlen,← finRange_values m,List.filter_map]
  congr 1
  apply List.filter_congr
  intro i hi
  change decide (label (finiteInput f) i.val = v.val) = decide (f i = v)
  rw [label_finite]
  simp [Fin.ext_iff]

theorem rows_finite (f : Fin m → Fin n) :
    rows (finiteInput f) =
      List.ofFn (fun v : Fin n => ((List.finRange m).filter (fun e => f e = v)).map Fin.val) := by
  apply List.ext_getElem
  · simp [rows,finiteInput]
  · intro i hi hj
    have h : i < n := by simpa using hj
    simp only [rows,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact row_finite f ⟨i,h⟩

-- Sketch: Apply the general physical CSR correctness and
-- identify every row with its original finite-key fiber.
theorem output_finite (f : Fin m → Fin n) :
    output (finiteInput f) =
      Segments.encode (List.ofFn (fun v : Fin n =>
        ((List.finRange m).filter (fun e => f e = v)).map Fin.val)) := by
  rw [output_eq _ (finite_valid f),rows_finite]

-- Sketch: The stronger row identity aligns directly with
-- the represented graph's existing Fibers.rows definition.
theorem output_fibers (f : Fin m → Fin n) :
    output (finiteInput f) =
      Segments.encode ((Fibers.rows f).toList.map (List.map Fin.val)) := by
  rw [output_finite]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < n := by simpa using hi
    have hf := Fibers.row_eq f ⟨i,h⟩
    simpa [Buckets.row] using congrArg (List.map Fin.val) hf.symm

end Engine.Library.NaturalIncidence
