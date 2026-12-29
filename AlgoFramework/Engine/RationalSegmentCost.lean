import Engine.RationalSegmentData
import Engine.WordMetricRows

/-!
# Exact sparse volume and encoding bills

The word compiler pays for all row headers, values and indices
at entry. During traversal the only incidence-dependent term
is the exact number of stored memberships times the scalar fee.
-/

namespace Engine.RationalWords.SegmentSums
open Formalgo Formalgo.Lib.IR MachineKit.Control

variable {n m : Nat} (r : Fin n → List (Fin m)) (f : Fin m → ℚ) (C : Nat)

def count := (List.ofFn (fun j => (r j).length)).sum

theorem payload : (data r).2.length = count r := by
  rw [data, Segments.encode_length, keys, List.map_ofFn]
  simp [count, Function.comp_def]

-- Sketch: Pair the list of clamped scan lengths with the
-- corresponding lengths before packing.
theorem volume :
    RowBatch.volume size view (RowBatch.allocated (pack r f C)) = count r := by
  unfold RowBatch.volume count
  congr 1
  apply List.ext_getElem
  · simp [RowBatch.allocated, pack]
  · intro i hi hj
    let j : Fin n := ⟨i,by simpa using hj⟩
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact row_size r f C j

theorem work_eq :
    work (pack r f C) =
      n + 1 + (count r * (Guard.work (C,0,zero,zero) + 4) +
        n * (Guard.work (C,0,zero,zero) + 8) + 3) := by
  rw [work, RowBatch.buildWork, RowBatch.work_eq, volume]
  rfl

-- Sketch: The three arrays have widths three, one and two.
-- Two scalar fields and three length fields complete the header.
theorem code_length :
    (Code.encode (Value := Nat) (pack r f C)).length = 3*m + count r + 2*n + 5 := by
  change ([C] ++ ((Code.encode (Value := Nat) (values f) ++
    Code.encode (Value := Nat) (data r).2) ++ ([n] ++
      Code.encode (Value := Nat) (List.ofFn (entry r))))).length = _
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [WordMetric.listLength (values f) (k := 3) (fun _ => rfl),
    WordMetric.listLength (data r).2 (k := 1) (fun _ => rfl),
    WordMetric.listLength (List.ofFn (entry r)) (k := 2) (fun _ => rfl),
    payload, values, List.length_ofFn, List.length_ofFn]
  omega

theorem total_eq :
    total work (pack r f C) =
      count r * (Guard.work (C,0,zero,zero) + 5) +
        n * (Guard.work (C,0,zero,zero) + 11) + 3*m + 10 := by
  change work (pack r f C) + (Code.encode (Value := Nat) (pack r f C)).length + 1 = _
  rw [work_eq, code_length]
  ring

end Engine.RationalWords.SegmentSums
