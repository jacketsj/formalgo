import Engine.RationalHistoryStore

/-! Prefix representation of the flat allocated history.
A committed matching fills only its own stride, with the
actual clipped record count. Earlier rows and the degree
array are untouched. Both arena lengths are invariant. -/

namespace Engine.RationalWords.HistoryReplay

open Engine

theorem commit_shape (x : CommitInput) :
    (counts (commit x)).length=(counts x.1).length ∧ (history (commit x)).length=(history x.1).length := by
  refine ⟨List.length_set,?_⟩
  have aux (j : Nat) : ((List.range j).foldl (writeStep (stride x.1*rounds x.1,x.2)) (history x.1)).length=(history x.1).length := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,writeStep,List.length_set]; exact ih
  exact aux _

-- Sketch: The first k writes occupy exactly the contiguous
-- prefix starting at the committed round's stride offset.
-- Every other row retains its previous value.
theorem write_read (x : CommitInput) (hcap : stride x.1*rounds x.1+commitLength x  ≤  (history x.1).length) (i : Nat) :
    Coordinates.read (writeOutput x) i =
      if stride x.1*rounds x.1 ≤ i ∧ i < stride x.1*rounds x.1+commitLength x then Coordinates.read x.2 (i-stride x.1*rounds x.1)
      else Coordinates.read (history x.1) i := by
  let offset := stride x.1*rounds x.1
  let s (j : Nat) := (List.range j).foldl (writeStep (offset,x.2)) (history x.1)
  have hlen (j : Nat) : (s j).length=(history x.1).length := by
    induction j with
    | zero => rfl
    | succ j ih => unfold s; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,writeStep,List.length_set]; exact ih
  have aux (j : Nat) (hj : j ≤ commitLength x) : Coordinates.read (s j) i =
      if offset ≤ i ∧ i < offset+j then Coordinates.read x.2 (i-offset) else Coordinates.read (history x.1) i := by
    induction j with
    | zero => simp [s]
    | succ j ih =>
      have he : s (j+1)=(s j).set (offset+j) (Coordinates.read x.2 j) := by unfold s; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]; rfl
      rw [he]
      by_cases hi : i=offset+j
      · subst i
        have hb : offset+j < (s j).length := by rw [hlen]; change offset+commitLength x ≤ _ at hcap; omega
        rw [Coordinates.read,List.getElem?_set_self (by exact hb)]
        simp only [Option.getD_some,if_pos (show offset ≤ offset+j ∧ offset+j < offset+(j+1) by omega),Nat.add_sub_cancel_left]
      · unfold Coordinates.read at *
        rw [List.getElem?_set_ne (by omega : offset+j ≠ i),ih (by omega)]
        by_cases h : offset ≤ i ∧ i < offset+j <;> simp [h] <;> omega
  exact aux _ le_rfl

-- Sketch: Distinct earlier stride intervals are disjoint
-- from the newly written prefix. The count header and each
-- read in them therefore remain identical.
theorem commit_old (x : CommitInput) (hcap : stride x.1*rounds x.1+commitLength x  ≤  (history x.1).length)
    (j : Nat) (hj : j < rounds x.1) : rows (commit x) j=rows x.1 j := by
  have hc : Coordinates.read (counts (commit x)) j=Coordinates.read (counts x.1) j := by
    unfold Coordinates.read
    change ((counts x.1).set (rounds x.1) (commitLength x))[j]?.getD _ = _
    rw [List.getElem?_set_ne (by omega : rounds x.1 ≠ j)]
  have hcount : length (commit x) j=length x.1 j := by unfold length; rw [hc]; rfl
  unfold rows
  rw [hcount]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  have hbound : stride x.1*j+i < stride x.1*rounds x.1 := by
    have hmul := Nat.mul_le_mul_left (stride x.1) (show j+1 ≤ rounds x.1 by omega)
    rw [Nat.mul_succ] at hmul
    have hil : i < stride x.1 := hi.trans_le (min_le_left _ _)
    omega
  change Coordinates.read (writeOutput x) (stride x.1*j+i)=_
  rw [write_read x hcap,if_neg (fun h => (not_le_of_gt hbound) h.1)]
  rfl

-- Sketch: The new header records exactly the clipped
-- length, and every visited row equals the corresponding
-- source entry in the newly committed interval.
theorem commit_new (x : CommitInput) (hcap : stride x.1*rounds x.1+commitLength x  ≤  (history x.1).length)
    (hcount : rounds x.1 < (counts x.1).length) : rows (commit x) (rounds x.1)=x.2.take (stride x.1) := by
  have hc : Coordinates.read (counts (commit x)) (rounds x.1)=commitLength x := by
    unfold Coordinates.read
    change ((counts x.1).set (rounds x.1) (commitLength x))[rounds x.1]?.getD _ = _
    rw [List.getElem?_set_self hcount]; rfl
  have hl : length (commit x) (rounds x.1)=commitLength x := by unfold length; rw [hc]; exact min_eq_right (min_le_left _ _)
  unfold rows; rw [hl]
  apply List.ext_getElem
  · simp [commitLength,min_comm]
  · intro i hi hj
    have hi' : i < commitLength x := by simpa using hi
    have hi'' : i < x.2.length := hi'.trans_le (min_le_right _ _)
    simp only [List.getElem_map,List.getElem_range,List.getElem_take]
    change Coordinates.read (writeOutput x) (stride x.1*rounds x.1+i)=_
    rw [write_read x hcap,if_pos (by omega : stride x.1*rounds x.1 ≤ stride x.1*rounds x.1+i ∧ stride x.1*rounds x.1+i < stride x.1*rounds x.1+commitLength x),Nat.add_sub_cancel_left]
    simp [Coordinates.read,hi'']

end Engine.RationalWords.HistoryReplay
