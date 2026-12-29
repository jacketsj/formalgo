import BlockFlow.Gen.ForestRoute.Words.Advance
import BlockFlow.Gen.ForestRoute.Discovery.Output
import Engine.Library.ForestWords.Plan

/-! Exact physical traversal correspondence at all prefixes and
its completed forest representation. The final reverse-order list
is already stored in forward postorder in the completion buffer. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery Engine.Library.ForestWords

variable {n m : ℕ}

/-- Every bounded prefix of the physical traversal represents
the same bounded prefix of the source discovery. -/
-- Sketch: Induct using the source invariant and the exact local
-- simulation; both iterations count the same original tick.
theorem run_rep (x : Euler.Input n m) (k : ℕ) :
    Rep x (Discovery.run x k) ((ForestWords.advance (source x))^[k] (ForestWords.start (source x))) := by
  induction k with
  | zero => exact start_rep x
  | succ k ih =>
    rw [Discovery.run_succ,Function.iterate_succ_apply']
    exact ih.advance (Discovery.run_valid x k)

/-- Encode a represented parent table and vertex enumeration. -/
def postorderWords (p : Postorder n m) : List ℕ × List ℕ :=
  (List.ofFn (fun v => parentCode (p.parent v)),p.vertices.map Fin.val)

/-- Final primitive arrays are exactly the represented discovery
parent table and postorder, without any additional graph scan. -/
-- Sketch: At the public tick bound every vertex is completed.
-- The parent table is already pointwise represented. The
-- completion view is the reversal of its entire live array.
theorem source_output (x : Euler.Input n m) :
    ForestWords.output (source x)=postorderWords (Discovery.represent x) := by
  let k := Discovery.ticks n m
  let s := Discovery.run x k
  let z := ForestWords.run (source x)
  have he : ForestWords.ticks (source x)=k := rfl
  have hz : z=(ForestWords.advance (source x))^[k] (ForestWords.start (source x)) := by
    unfold z ForestWords.run
    rw [he]
  have h : Rep x s z := hz ▸ run_rep x k
  have hv := Discovery.run_valid x k
  obtain ⟨hr,hs⟩ := hv.finished_of_more_false (Discovery.run_finished x)
  have hd := hv.done_length hr hs
  change (parents z,(done z).2)=
    (List.ofFn (fun v : Fin n => parentCode (s.parent v)),s.doneRev.reverse.map Fin.val)
  congr 1
  · apply Coordinates.ext h.parents_len (by simp)
    funext v
    change Coordinates.read (parents z) v.val=_
    rw [h.parent_eq]
    simp [Coordinates.vector,Coordinates.read,v.isLt]
  · have hc : (done z).1=(done z).2.length := by
      rw [h.done_len,h.done_count]
      exact hd
    have hh := h.done_eq
    unfold BoundedStack.view at hh
    rw [hc,List.take_length] at hh
    have hh' := congrArg List.reverse hh
    simpa [←List.map_reverse] using hh'

/-- Actual endpoint-array input to the composite physical graph
program produces the same represented postorder words. -/
-- Sketch: Its explicit incidence preparation returns the exact
-- source packed table, so reuse the completed traversal theorem.
theorem graph_output (x : Euler.Input n m) :
    graphOutput (sourceGraph x)=postorderWords (Discovery.represent x) :=
  source_output x

end BlockFlow.Gen.ForestRoute.Words
