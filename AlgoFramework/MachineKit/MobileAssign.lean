import MachineKit.Mobile

/-! Parallel assignment of scalar fields and block handles. Scalars are
computed from the original state before the live blocks are selected. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout Handles

variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

/-- A map of distinct, in-range indices describes a valid block selection. -/
theorem Handles.Selection.of_map (f : A → B) (order : List Nat)
    (nodup : order.Nodup) (valid : ∀ i ∈ order, i < count (A := A))
    (eq : ∀ x, arrays (f x) = order.map (fun i => ((arrays x)[i]?).getD #[])) :
    ∀ x, Selection order (arrays x) (arrays (f x)) := by
  intro x
  refine ⟨nodup, fun i hi => by simpa using valid i hi, ?_, ?_⟩
  · rw [eq x, List.length_map]
  · intro j hj
    have hi : order[j] < (arrays x).length := by
      simpa using valid _ (List.getElem_mem hj)
    rw [eq x, List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hi]
    simp [List.getElem?_eq_getElem hi]

/-- The intermediate layout contains the new fields and the old heap. -/
private structure Pending (A B : Type) where
  old : A
  next : B

private instance : Layout (Pending A B) where
  width := width (A := B)
  fields x := fields x.next
  length x := length x.next
  count := count (A := A)
  arrays x := arrays x.old
  blocks x := blocks x.old

/-- Evaluate all scalar terms, then update the routing table to retain
the designated blocks in order, retiring any blocks not selected. -/
def Mobile.assign {f : A → B} (t : Terms (ready A limit) f)
    (order : List Nat) (sel : ∀ x, Selection order (arrays x) (arrays (f x))) :
    Mobile (Kernel.act f) limit :=
  let terms : Terms (ready A limit) (fun x => Pending.mk x (f x)) :=
    ⟨t.exprs, t.sound⟩
  let body := Mobile.lift (terms.assign (fun _ => rfl)).toPass
  {
    stmt := .seq body.stmt (shuffle (count (A := A)) (count (A := A)) order)
    formed := ⟨body.formed, shuffle_formed ..⟩
    factor := body.factor + (2 * order.length + 3)
    range := .stable
    sound := by
      intro W x y k st h hr
      change y = f x ∧ k = 1 at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨mid, steps, run, hm, cost⟩ :=
        body.sound (x := x) (y := Pending.mk x (f x)) (k := 1) ⟨rfl, rfl⟩ hr
      have hh : mid.heap = arrays x := hm.heap
      have pick : Selection order mid.heap (arrays (f x)) := hh.symm ▸ sel x
      have len : mid.heap.length = count (A := A) := by rw [hh, blocks]
      have rear := Run.select (W := W) (s := mid) pick len
      refine ⟨{mid with heap := arrays (f x)}, _, run.seq rear, ?_, ?_⟩
      · refine ⟨hm.room, hm.input, hm.output, rfl, ?_, ?_, hm.fits, hm.values⟩
        · exact pick.le.trans_lt hm.space
        · intro a ha n hn
          obtain ⟨i, hi, hread⟩ := List.mem_iff_getElem.mp ha
          have hi' : i < order.length := by rw [← pick.length]; exact hi
          have member : mid.heap[order[i]]? = some a := by
            rw [← pick.read i hi', List.getElem?_eq_getElem hi, hread]
          exact hm.bounded a (List.mem_of_getElem? member) n hn
      · simpa only [Nat.mul_one] using Nat.add_le_add_right cost (2 * order.length + 3)
  }

end MachineKit.Control
