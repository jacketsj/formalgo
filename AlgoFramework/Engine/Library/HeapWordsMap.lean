import Engine.Library.HeapQueueWordsExact

/-! Leftist merge commutes with replacing vertex labels by
numeric addresses, while keeping the degree key. This
proves the exact tie-breaking and comparison count for the
packed shortcut controller with arbitrary original labels. -/

namespace Engine.Library.HeapWords

open Engine Priority.Leftist

variable {V : Type}

def item (idx : V → Nat) (x : V × Nat) : Item := (idx x.1,x.2)

def indexHeap (idx : V → Nat) : Heap (V × Nat) → H
  | .empty => .empty
  | .node r x l s => .node r (item idx x) (indexHeap idx l) (indexHeap idx s)

-- Sketch: The stored rank and contents count do not depend
-- on the address representation of a vertex.
theorem index_rank (idx : V → Nat) (h : Heap (V × Nat)) : rank (indexHeap idx h) = rank h := by cases h <;> rfl

theorem index_contents (idx : V → Nat) (h : Heap (V × Nat)) : contents (indexHeap idx h) = (contents h).map (item idx) := by
  induction h with
  | empty => rfl
  | node r x l s hl hs => simp [contents,indexHeap,hl,hs,List.map_append]

-- Sketch: All heap order comparisons inspect only the degree
-- key. The right-spine rank and child invariants are unchanged.
theorem index_valid (idx : V → Nat) (h : Heap (V × Nat)) (hv : Valid Prod.snd h) : Valid key (indexHeap idx h) := by
  induction h with
  | empty => trivial
  | node r x l s hl hs =>
    obtain ⟨hr,hord,hvl,hvs,hmin⟩ := hv
    refine ⟨?_,?_,hl hvl,hs hvs,?_⟩
    · change r = rank (indexHeap idx s)+1; rw [index_rank]; exact hr
    · change rank (indexHeap idx s) ≤ rank (indexHeap idx l); simpa only [index_rank] using hord
    · intro z hz
      rw [index_contents,index_contents,← List.map_append] at hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact hmin y hy

-- Sketch: Both sides choose their next spine using the
-- identical degree comparison, then reconstruct with identical
-- rank comparison. Induct using the original merge termination
-- measure, preserving the returned comparison counter too.
theorem index_merge (idx : V → Nat) (l r : Heap (V × Nat)) :
    merge key (indexHeap idx l) (indexHeap idx r) = ((indexHeap idx (merge Prod.snd l r).1),(merge Prod.snd l r).2) := by
  cases l with
  | empty => simp [merge,indexHeap]
  | node a x ll lr =>
    cases r with
    | empty => simp [merge,indexHeap]
    | node b y rl rr =>
      by_cases h : x.2 ≤ y.2
      · simp only [indexHeap,merge,key,item,h,if_true]
        have he := index_merge idx lr (.node b y rl rr)
        change merge key (indexHeap idx lr) (.node b (idx y.1,y.2) (indexHeap idx rl) (indexHeap idx rr)) = _ at he
        rw [he]
        change (Engine.Heap.assemble (idx x.1,x.2) (indexHeap idx ll) (indexHeap idx (merge Prod.snd lr (.node b y rl rr)).1),_) = (indexHeap idx (Engine.Heap.assemble x ll (merge Prod.snd lr (.node b y rl rr)).1),_)
        simp [Engine.Heap.assemble,indexHeap,index_rank,item]
        split <;> rfl
      · simp only [indexHeap,merge,key,item,h,if_false]
        have he := index_merge idx (.node a x ll lr) rr
        change merge key (.node a (idx x.1,x.2) (indexHeap idx ll) (indexHeap idx lr)) (indexHeap idx rr) = _ at he
        rw [he]
        change (Engine.Heap.assemble (idx y.1,y.2) (indexHeap idx rl) (indexHeap idx (merge Prod.snd (.node a x ll lr) rr).1),_) = (indexHeap idx (Engine.Heap.assemble y rl (merge Prod.snd (.node a x ll lr) rr).1),_)
        simp [Engine.Heap.assemble,indexHeap,index_rank,item]
        split <;> rfl
termination_by sizeOf l+sizeOf r

theorem index_push (idx : V → Nat) (a : V × Nat) (h : Heap (V × Nat)) :
    pushCount key (item idx a) (indexHeap idx h) = (indexHeap idx (pushCount Prod.snd a h).1,(pushCount Prod.snd a h).2) :=
  index_merge idx (.node 1 a .empty .empty) h

-- Sketch: The root snapshot is mapped by its vertex address,
-- and both child heaps are merged in their original order.
theorem index_pop (idx : V → Nat) (h : Heap (V × Nat)) :
    popCount key (indexHeap idx h) = (popCount Prod.snd h).map (fun z => (item idx z.1,indexHeap idx z.2.1,z.2.2)) := by
  cases h with
  | empty => rfl
  | node a x l r =>
    simp only [indexHeap,popCount,index_merge,Option.map_some]

end Engine.Library.HeapWords
