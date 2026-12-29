import Engine.Library.HeapQueueWords

/-! The persistent queue preserves the exact logical leftist
heap, including tie-breaking and its key-comparison count.
The arena cursor measures consumption of previously reserved
storage, while rank bounds determine the fixed merge depth. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap Priority.Leftist

def QueueRep (q : QueueState) (h : H) : Prop :=
  Engine.Heap.Output (q.2.1,rows q.2.2.1) h ∧ fits q.2.2.1 ∧ q.1 ≤ q.2.2.2.length

def room (q : QueueState) (k : Nat) : Prop := q.2.2.1.1+k ≤ q.2.2.1.2.length

-- Sketch: Leftist rank is logarithmic in the number of
-- entries, so a shared queue length bound supplies the merge
-- depth without inspecting the tree.
theorem rank_le {h : H} (hv : Valid key h) (N : Nat) (hn : (contents h).length ≤ N) :
    rank h ≤ (N+1).log2 := by
  apply (Nat.le_log2 (by omega)).mpr
  exact (rank_bound key _ hv).trans (by omega)

-- Sketch: The allocated singleton and all old nodes are
-- simultaneously represented in the next active prefix.
-- Merge reconstructs the exact persistent logical result.
theorem push_exact (q : QueueState) (a : Item) {h : H} (hq : QueueRep q h)
    (hv : Valid key h) (hd : 1+rank h ≤ q.1) (hc : room q (1+q.1)) :
    let z := pushResult (q,a)
    QueueRep z.1 (pushCount key a h).1 ∧ z.2 = (pushCount key a h).2 ∧
      z.1.2.2.1.1 ≤ q.2.2.1.1+1+q.1 ∧ z.1.2.2.1.2.length = q.2.2.1.2.length ∧
      z.1.2.2.2.length = q.2.2.2.length ∧ z.1.1 = q.1 := by
  let b : H := .node 1 a .empty .empty
  let r : Node := ((1,a),0,0)
  let x := pushPrepare (q,a)
  let t := allocate q.2.2.1 r
  have hcap : q.2.2.1.1 < q.2.2.1.2.length := by unfold room at hc; omega
  have he := allocate_eq q.2.2.1 r hcap
  have hb : Engine.Heap.Output (t.1,rows t.2) b := by
    change Engine.Heap.Output ((allocate q.2.2.1 r).1,rows (allocate q.2.2.1 r).2) b
    rw [he]
    exact allocate_ok hq.1.1 (Rep.empty _) (Rep.empty _)
  have hh : Rep (rows t.2) q.2.1 h := by
    have he' := congrArg Prod.snd he
    change rows t.2 = rows q.2.2.1++[r] at he'
    rw [he']
    exact hq.1.2.extend _
  have hin : Engine.Heap.Input (pairView (x,0)) (b,h) := ⟨hb.1,hb.2,hh⟩
  have hbv : Valid key b := by simp [b,Valid,rank,contents]
  have hdepth : ranks (b,h) ≤ depth x := hd
  have hframes : depth x ≤ (frames x).length := hq.2.2
  have hcursor : (arena x).1 = q.2.2.1.1+1 := allocate_count _ _ hcap
  have hlen : (arena x).2.length = q.2.2.1.2.length := allocate_length _ _
  have hroom : (arena x).1+depth x ≤ (arena x).2.length := by
    rw [hcursor,hlen]; change q.2.2.1.1+1+q.1 ≤ _; unfold room at hc; omega
  obtain ⟨hout,_,hu,hl,hfl⟩ := merge_exact x hin hbv hv hdepth hframes hroom
  have hcmp := descended_count x hin hbv hv hdepth hframes
  change QueueRep (q.1,output x) (merged (b,h)) ∧ (descended x).2 = comparisons (b,h) ∧ _
  rw [hcursor] at hu
  rw [hlen] at hl
  refine ⟨⟨hout,?_,?_⟩,hcmp,hu,hl,hfl,rfl⟩
  · unfold fits
    change (output x).2.1.1 ≤ (output x).2.1.2.length
    rw [hl]; unfold room at hc; change _ ≤ _ at hu; omega
  · change q.1 ≤ (output x).2.2.length
    rw [hfl]; exact hq.2.2

-- Sketch: Inspecting a nonempty root identifies both exact
-- represented children and the returned snapshot. Their
-- merge retains the original heap's pop order.
theorem pop_exact (q : QueueState) {k : Nat} {a : Item} {l r : H} (hq : QueueRep q (.node k a l r))
    (hv : Valid key (.node k a l r)) (hd : rank l+rank r ≤ q.1) (hc : room q q.1) :
    let z := popResult q
    QueueRep z.1 (merge key l r).1 ∧ z.2.1 = a ∧ z.2.2 = (merge key l r).2 ∧
      z.1.2.2.1.1 ≤ q.2.2.1.1+q.1 ∧ z.1.2.2.1.2.length = q.2.2.1.2.length ∧
      z.1.2.2.2.length = q.2.2.2.length ∧ z.1.1 = q.1 := by
  have hread := read_node hq.1.1 hq.1.2
  rw [← read_eq] at hread
  let x := (popPrepare q).1
  have hin : Engine.Heap.Input (pairView (x,0)) (l,r) := ⟨hq.1.1,hread.2.1,hread.2.2⟩
  have hvl := hv.2.2.1
  have hvr := hv.2.2.2.1
  obtain ⟨hout,_,hu,hl,hfl⟩ := merge_exact x hin hvl hvr hd hq.2.2 hc
  have hcmp := descended_count x hin hvl hvr hd hq.2.2
  change QueueRep (q.1,output x) (merged (l,r)) ∧ (read q.2.2.1 q.2.1).1.2 = a ∧ (descended x).2 = comparisons (l,r) ∧ _
  refine ⟨⟨hout,?_,?_⟩,congrArg Prod.snd hread.1,hcmp,hu,hl,hfl,rfl⟩
  · unfold fits
    change (output x).2.1.1 ≤ (output x).2.1.2.length
    rw [hl]; exact hu.trans hc
  · change q.1 ≤ (output x).2.2.length
    rw [hfl]; exact hq.2.2

end Engine.Library.HeapWords
