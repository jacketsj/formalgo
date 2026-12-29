import BlockFlow.Impl.CMGSelector.ThresholdAssemble
import Engine.Library.Radix.MappedWrite

/-! The materialized cut cursors contain precisely the selected
vertices in reverse active order. Their active prefixes are
fully typed mathematical lists; the unused allocated padding
is not part of the result. -/

namespace BlockFlow.Impl.CMGSelector.ThresholdAssemble

open Engine Engine.Library Engine.RationalWords

-- Sketch: Project the two independent cursor updates from
-- each accumulator step, then use the exact mapped-write
-- padded prefix theorem on the complete indexed traversal.
theorem cursors_exact (z : Env) :
    (assembled z).2.2.1 = Radix.padded (count z)
      (((List.range (count z)).filter (fun i => decide (left z (read z i)))).map (vertex z)) ∧
    (assembled z).2.2.2 = Radix.padded (count z)
      (((List.range (count z)).filter (fun i => decide (right z (read z i)))).map (vertex z)) := by
  have hleft (is : List Nat) (s : Cursors) : (is.foldl (step z) s).2.1 =
      is.foldl (Radix.writeMapped (fun i => decide (left z (read z i))) (vertex z)) s.2.1 := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => simp only [List.foldl_cons,ih]; simp [step,Radix.writeMapped,append]
  have hright (is : List Nat) (s : Cursors) : (is.foldl (step z) s).2.2 =
      is.foldl (Radix.writeMapped (fun i => decide (right z (read z i))) (vertex z)) s.2.2 := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => simp only [List.foldl_cons,ih]; simp [step,Radix.writeMapped,append]
  change ((List.range (count z)).foldl (step z) (seed z)).2.1 = _ ∧
    ((List.range (count z)).foldl (step z) (seed z)).2.2 = _
  rw [hleft,hright]
  have hl : ((List.range (count z)).filter (fun i => decide (left z (read z i)))).length ≤ count z :=
    (List.length_filter_le _ _).trans_eq List.length_range
  have hr : ((List.range (count z)).filter (fun i => decide (right z (read z i)))).length ≤ count z :=
    (List.length_filter_le _ _).trans_eq List.length_range
  change (List.range (count z)).foldl _ (Radix.padded (count z) []) = _ ∧
    (List.range (count z)).foldl _ (Radix.padded (count z) []) = _
  rw [Radix.writeMapped_all _ _ _ _ [] (by simpa using hl),
    Radix.writeMapped_all _ _ _ _ [] (by simpa using hr)]
  simp

-- Sketch: If all visited row circuits and the near-mass
-- accumulator succeeded, taking their flag minima retains one.
theorem flag_exact (z : Env) (hseed : (seed z).1 = 1)
    (hrows : ∀ i < count z, (read z i).1 = 1) : (assembled z).2.1 = 1 := by
  have h (is : List Nat) (s : Cursors) (hs : s.1 = 1) (hi : ∀ i ∈ is,i < count z) :
      (is.foldl (step z) s).1 = 1 := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      rw [List.foldl_cons]
      apply ih
      · change min s.1 (read z i).1 = 1
        rw [hs,hrows i (hi i (by simp))]
        rfl
      · intro j hj
        exact hi j (List.mem_cons_of_mem _ hj)
  exact h _ _ hseed (fun i hi => List.mem_range.mp hi)

end BlockFlow.Impl.CMGSelector.ThresholdAssemble
