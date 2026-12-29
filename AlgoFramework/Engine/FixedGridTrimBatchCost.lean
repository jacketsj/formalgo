import Engine.FixedGridTrimBatchWord
import Engine.RangeWork

/-! Canonical segmented input sizes and exact word boundaries for the
batched trim. These facts apply to a mathematical collection of rows
regardless of the choice of numeric scales. -/

namespace Engine.FixedGridTrim.Batch

open Formalgo MachineKit.Control

/-- Every canonical row slice is visited once per batch pass. -/
theorem canonical_visits (S nb : Nat) (loads : List Nat) (table : List FixedGridFraction.Row)
    (members : List (List Nat)) (h : loads.length = members.length) :
    visits (S,nb,loads,table,Segments.encode members) = members.flatten.length := by
  change ((List.range loads.length).map (Segments.rowLength (Segments.encode members))).sum = _
  rw [h, Segments.total_rowLengths_length]

private theorem natListWords (xs : List Nat) : (words xs).length = xs.length + 1 := by
  change ([xs.length] ++ xs.flatMap (fun x => [x])).length = xs.length + 1
  simp

private theorem rowListWords (xs : List FixedGridFraction.Row) :
    (words xs).length = 2 * xs.length + 1 := by
  change ([xs.length] ++ xs.flatMap (fun r => [r.1] ++ [r.2])).length = 2 * xs.length + 1
  have h : (xs.flatMap (fun r => [r.1] ++ [r.2])).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons row rest ih => simp; omega
  rw [List.length_append, List.length_singleton, h]
  omega

/-- The finite input stores one word per load, two per edge-table row,
one per group offset and one per member index, plus the six header words. -/
theorem words_length (x : Input) : (words x).length =
    x.2.2.1.length + 2 * x.2.2.2.1.length + x.2.2.2.2.1.length + x.2.2.2.2.2.length + 6 := by
  change ([x.1] ++ ([x.2.1] ++ (words x.2.2.1 ++ (words x.2.2.2.1 ++
    (words x.2.2.2.2.1 ++ words x.2.2.2.2.2))))).length = _
  simp only [List.length_append, List.length_singleton, natListWords, rowListWords]
  omega

end Engine.FixedGridTrim.Batch
