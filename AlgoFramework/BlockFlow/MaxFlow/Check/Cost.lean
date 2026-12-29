import BlockFlow.MaxFlow.Check.Word
import BlockFlow.MaxFlow.Normalize

/-!
# Input length and certificate checking time

The compiled time includes the full request encoding. On the
normalized graph a certificate with the specified shape needs at
most 16m+31 units of the machine theorem's linear time parameter.
This does not require the numerical values to be valid.
-/

namespace BlockFlow.MaxFlow.Check

open MachineKit.Control

private theorem nat_words (l : List Nat) : (words l).length = l.length + 1 := by
  change ([l.length] ++ l.flatMap (fun v => [v])).length = _
  simp

private theorem edge_words (l : List Edge) : (words l).length = 3 * l.length + 1 := by
  change ([l.length] ++ l.flatMap (fun e => [e.1] ++ ([e.2.1] ++ [e.2.2]))).length = _
  simp [List.length_flatMap, Nat.mul_comm]

-- Sketch: Four scalar fields and three length words accompany the
-- data tables, each edge using three words.
theorem words_length (x : Request) :
    (words x).length = 3 * x.1.2.2.2.length + x.2.2.1.length + x.2.2.2.length + 7 := by
  change (([x.1.1] ++ ([x.1.2.1] ++ ([x.1.2.2.1] ++ words x.1.2.2.2))) ++
    ([x.2.1] ++ (words x.2.2.1 ++ words x.2.2.2))).length = _
  simp only [List.length_append, List.length_singleton, nat_words, edge_words]
  omega

-- Sketch: Add the program price and the input term.
theorem total_eq (x : Request) :
    total work x =
      5 * x.1.2.2.2.length + x.2.2.1.length + 5 * x.2.2.2.length + 21 := by
  rw [total, work, words_length]
  omega

variable (P : Input)

-- Sketch: Well-shaped candidates have exactly m flows and n marks.
theorem total_sized {y : Candidate} (h : Sized P y) :
    total work (graph P, y) = 6 * P.m + 5 * P.n + 21 := by
  rw [total_eq]
  simp only [graph, List.length_ofFn, h.1, h.2]
  omega

-- Sketch: Use the bound on the number of active vertex labels.
theorem total_normalized {y : Candidate} (h : Sized P.normalized y) :
    total work (graph P.normalized, y) ≤ 16 * P.m + 31 := by
  rw [total_sized _ h]
  change 6 * P.m + 5 * P.normalized.n + 21 ≤ _
  have := P.normalized_size
  omega

end BlockFlow.MaxFlow.Check
