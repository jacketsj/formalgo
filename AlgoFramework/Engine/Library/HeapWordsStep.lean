import Engine.Library.HeapWordsArena

/-! The bounded physical pointer steps commute with the
existing growing-store leftist recursion. This preserves its
precise tie-breaking order and stored ranks, not only the
minimum-key queue property. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap

def key (s : Item) : Nat := s.2

def pairView (z : Down) : PairState Item := ((left z.1,right z.1),rows (arena z.1))
def downFrames (z : Down) : List Frame := ((frames z.1).take z.2).reverse

def rootView (z : Up) : RootState Item := (z.1,rows z.2.1)
def upFrames (z : Up) : List Frame := (z.2.2.1.take z.2.2.2).reverse

-- Sketch: The next row inserted in the frame prefix is the
-- exact saved left child of the logical recursion, while the
-- roots advance to the same right-spine arguments.
theorem down_eq (z : Down) (i : Nat) (hm : ¬ stop z.1) (hf : z.2 < (frames z.1).length) :
    pairView (downStep z i) = (concreteMerge key).child (pairView z) ∧
    downFrames (downStep z i) = (concreteMerge key).save (pairView z) :: downFrames z ∧
    (downStep z i).2 = z.2+1 ∧ arena (downStep z i).1 = arena z.1 ∧
    (frames (downStep z i).1).length = (frames z.1).length := by
  have hleft : left z.1 ≠ 0 := fun h => hm (Or.inl h)
  have hright : right z.1 ≠ 0 := fun h => hm (Or.inr h)
  unfold downStep
  dsimp only
  rw [if_neg hleft,if_neg hright,if_pos hf]
  unfold choose
  split
  · rename_i hq
    have he : key (Engine.Heap.read (rows (arena z.1)) (left z.1)).1.2 ≤
        key (Engine.Heap.read (rows (arena z.1)) (right z.1)).1.2 := by
      rw [← read_eq,← read_eq]
      exact hq
    simp only [pairView,concreteMerge,he,if_true,downFrames,arena,frames,left,right,List.length_set]
    simp only [read_eq]
    have he' : key (Engine.Heap.read (rows z.1.2.2.2.1) z.1.2.1).1.2 ≤
        key (Engine.Heap.read (rows z.1.2.2.2.1) z.1.2.2.1).1.2 := he
    simp [he',List.reverse_append]
    exact take_set_succ _ _ _ hf
  · rename_i hq
    have he : ¬ key (Engine.Heap.read (rows (arena z.1)) (left z.1)).1.2 ≤
        key (Engine.Heap.read (rows (arena z.1)) (right z.1)).1.2 := by
      rw [← read_eq,← read_eq]
      exact hq
    simp only [pairView,concreteMerge,he,if_false,downFrames,arena,frames,left,right,List.length_set]
    simp only [read_eq]
    have he' : ¬ key (Engine.Heap.read (rows z.1.2.2.2.1) z.1.2.1).1.2 ≤
        key (Engine.Heap.read (rows z.1.2.2.2.1) z.1.2.2.1).1.2 := he
    simp [he',List.reverse_append]
    exact take_set_succ _ _ _ hf

-- Sketch: The null-child test stops the bounded descent;
-- subsequent unused depth iterations do not change the state.
theorem down_stop (z : Down) (i : Nat) (h : stop z.1) : downStep z i = z := by
  unfold downStep
  rcases h with h | h
  · simp [h]
  · simp [h]

-- Sketch: The end-of-descent root and reusable frame prefix
-- are exactly the corresponding logical base and stack.
theorem base_eq (z : Down) : rootView (base z) = (concreteMerge key).base (pairView z) ∧
    upFrames (base z) = downFrames z := ⟨rfl,rfl⟩

-- Sketch: Read the last occupied frame, which is the head
-- of its reversed active prefix. A single physical allocation
-- appends the reconstructed logical node and preserves the
-- previously occupied arena and remaining frame prefix.
theorem up_eq (z : Up) (i : Nat) (hf : 0 < z.2.2.2) (hframe : z.2.2.2 ≤ z.2.2.1.length)
    (ha : z.2.1.1 < z.2.1.2.length) :
    rootView (upStep z i) = combine ((upFrames z).headD default) (rootView z) ∧
    upFrames (upStep z i) = (upFrames z).tail ∧
    (upStep z i).2.1.1 = z.2.1.1+1 ∧ (upStep z i).2.1.2.length = z.2.1.2.length ∧
    (upStep z i).2.2.1 = z.2.2.1 ∧ (upStep z i).2.2.2 = z.2.2.2-1 := by
  let f := Coordinates.read z.2.2.1 (z.2.2.2-1)
  have hi : z.2.2.2-1 < z.2.2.1.length := by omega
  have htake : z.2.2.1.take z.2.2.2 = z.2.2.1.take (z.2.2.2-1)++[f] := by
    rw [show z.2.2.2 = z.2.2.2-1+1 by omega,List.take_succ_eq_append_getElem hi]
    simp [f,Coordinates.read,List.getElem?_eq_getElem hi]
  have hstack : upFrames z = f :: (z.2.2.1.take (z.2.2.2-1)).reverse := by
    unfold upFrames
    rw [htake]
    simp
  unfold upStep
  dsimp only
  rw [if_neg hf.ne',hstack]
  unfold combine
  simp only [rootView,List.headD_cons,List.tail_cons]
  rw [← read_eq,← read_eq]
  by_cases hc : (read z.2.1 z.1).1.1 ≤ (read z.2.1 f.2).1.1
  · have hcond : (read z.2.1 z.1).1.1 ≤ (read z.2.1 (Coordinates.read z.2.2.1 (z.2.2.2-1)).2).1.1 := hc
    simp only [hc,hcond,if_true,rootView,upFrames]
    have ha' := allocate_eq z.2.1 (((read z.2.1 z.1).1.1+1,f.1),f.2,z.1) ha
    refine ⟨ha',trivial,allocate_count _ _ ha,allocate_length _ _,trivial,trivial⟩
  · have hcond : ¬ (read z.2.1 z.1).1.1 ≤ (read z.2.1 (Coordinates.read z.2.2.1 (z.2.2.2-1)).2).1.1 := hc
    simp only [hc,hcond,if_false,rootView,upFrames]
    have ha' := allocate_eq z.2.1 (((read z.2.1 f.2).1.1+1,f.1),z.1,f.2) ha
    refine ⟨ha',trivial,allocate_count _ _ ha,allocate_length _ _,trivial,trivial⟩

end Engine.Library.HeapWords
