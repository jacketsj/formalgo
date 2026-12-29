import Engine.Library.ShortcutControlWords
import Engine.Library.HeapWordsMap
import BlockFlow.Impl.Shortcut.StoreWordsRep
import BlockFlow.Gen.Shortcut.Store.GlobalState

/-! # Exact snapshots in the physical microstep controller

The heap's integer vertex addresses encode the reference
snapshot labels. Push and pop preserve the exact leftist
heap shape, including equal-degree tie order, and thread the
same comparison count into the controller's counters. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Priority Engine.Library Engine.Library.ShortcutControlWords BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k : Nat}

def heapRep (idx : V ↪ Fin k) (x : State) (h : Leftist.Heap (V × Nat)) : Prop :=
  HeapWords.QueueRep x.1 (HeapWords.indexHeap (fun v => (idx v).val) h)

def activeRep (idx : V ↪ Fin k) (x : State) (f : V → Bool) : Prop :=
  ∀ v, activeAt x (idx v).val ↔ f v=true

-- Sketch: The physical reference is the logical root of
-- the mapped heap. Zero is exactly its empty constructor.
theorem heap_empty {idx : V ↪ Fin k} {x : State} {h : Leftist.Heap (V × Nat)} (hh : heapRep idx x h) :
    x.1.2.1 = 0 ↔ h = .empty := by
  rw [hh.1.2.empty_iff]
  cases h <;> simp [HeapWords.indexHeap]

-- Sketch: The encoded integer snapshot has the same degree
-- key as its source label. The protected push uses precisely
-- the original singleton-before-old-root merge and counter.
theorem push_exact {idx : V ↪ Fin k} {x : State} {h : Leftist.Heap (V × Nat)} (hh : heapRep idx x h)
    (hv : Leftist.Valid Prod.snd h) (a : V × Nat)
    (ha : (pushPrepare x).1.2 = HeapWords.item (fun v => (idx v).val) a)
    (hd : 1+Leftist.rank h ≤ x.1.1) (hc : HeapWords.room x.1 (1+x.1.1)) :
    heapRep idx (pushStep x) (Leftist.pushCount Prod.snd a h).1 ∧
      comparisons (pushStep x) = comparisons x + (Leftist.pushCount Prod.snd a h).2 ∧
      (pushStep x).1.2.2.1.1 ≤ x.1.2.2.1.1+1+x.1.1 ∧
      (pushStep x).1.2.2.1.2.length = x.1.2.2.1.2.length ∧
      (pushStep x).1.2.2.2.length = x.1.2.2.2.length ∧ (pushStep x).1.1 = x.1.1 := by
  let f := fun v => (idx v).val
  have hp := HeapWords.push_exact x.1 (HeapWords.item f a) hh (HeapWords.index_valid f h hv)
    (by simpa only [HeapWords.index_rank] using hd) hc
  obtain ⟨hr,hcomp,hcur,hlen,hfr,hdepth⟩ := hp
  have he : (pushPrepare x).1 = (x.1,HeapWords.item f a) := Prod.ext rfl ha
  have hmap := HeapWords.index_push f a h
  rw [hmap] at hr hcomp
  unfold pushStep
  rw [he]
  exact ⟨hr,by change comparisons x + (HeapWords.pushResult (x.1,HeapWords.item f a)).2 = _; rw [hcomp],hcur,hlen,hfr,hdepth⟩

-- Sketch: A nonempty mapped heap returns the same original
-- vertex and degree, since pop merges its left then right
-- original child. Both meter and occupied-prefix bounds agree.
theorem pop_exact {idx : V ↪ Fin k} {x : State} {j : Nat} {a : V × Nat} {l r : Leftist.Heap (V × Nat)}
    (hh : heapRep idx x (.node j a l r)) (hv : Leftist.Valid Prod.snd (.node j a l r))
    (hd : Leftist.rank l+Leftist.rank r ≤ x.1.1) (hc : HeapWords.room x.1 x.1.1) :
    heapRep idx (popStep x) (Leftist.merge Prod.snd l r).1 ∧
      (HeapWords.popResult x.1).2.1 = HeapWords.item (fun v => (idx v).val) a ∧
      comparisons (popStep x) = comparisons x + (Leftist.merge Prod.snd l r).2 ∧
      (popStep x).1.2.2.1.1 ≤ x.1.2.2.1.1+x.1.1 ∧
      (popStep x).1.2.2.1.2.length = x.1.2.2.1.2.length ∧
      (popStep x).1.2.2.2.length = x.1.2.2.2.length ∧ (popStep x).1.1 = x.1.1 := by
  let f := fun v => (idx v).val
  obtain ⟨hr,ha,hcomp,hcur,hlen,hfr,hdepth⟩ := HeapWords.pop_exact x.1 hh (HeapWords.index_valid f _ hv)
    (by simpa only [HeapWords.index_rank] using hd) hc
  have hmap := HeapWords.index_merge f l r
  rw [hmap] at hr hcomp
  exact ⟨hr,ha,by change comparisons x + (HeapWords.popResult x.1).2.2 = _; rw [hcomp],hcur,hlen,hfr,hdepth⟩

end BlockFlow.Impl.Shortcut.StoreWords
