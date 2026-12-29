import MachineKit.Handles

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

variable {n : Nat} {s t : State}

/-- Each named prefix block lies below the consecutive suffix of the physical heap. -/
theorem View.prefix_lt (h : View n s t) {i : Nat} (hi : i < n) :
    t.env (ptr i) < n + t.env gap := by
  by_contra! hge
  let b := t.env (ptr i) - t.env gap
  have hb : n ≤ b := by dsimp [b]; omega
  have heq : address n t.env i = address n t.env b := by
    simp [address, hi, Nat.not_lt.mpr hb, b]
    omega
  have := h.unique heq
  omega

/-- Appending a logical block also appends its physical representative. -/
theorem View.append (h : View n s t) (cell : Array Nat) :
    View n {s with heap := s.heap ++ [cell]} {t with heap := t.heap ++ [cell]} := by
  refine ⟨h.vars, h.input, h.output, ?_, ?_, h.unique, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    exact Nat.le_trans h.base (Nat.le_add_right ..)
  · simp only [List.length_append, List.length_singleton]
    have := h.size
    omega
  · intro b
    change (t.heap ++ [cell])[address n t.env b]? = (s.heap ++ [cell])[b]?
    by_cases hb : b < s.heap.length
    · rw [List.getElem?_append_left (h.address_lt hb), List.getElem?_append_left hb]
      exact h.block b
    · have hbase := h.base
      have hb' : s.heap.length ≤ b := by omega
      have haddr : address n t.env b = b + t.env gap := if_neg (by omega)
      have ht' : t.heap.length ≤ address n t.env b := by rw [haddr, h.size]; omega
      rw [List.getElem?_append_right ht', List.getElem?_append_right hb']
      rw [haddr, h.size, Nat.add_sub_add_right]

/-- Updating a visible block updates just its translated physical address. -/
theorem View.store (h : View n s t) {b : Nat} (hb : b < s.heap.length) (cell : Array Nat) :
    View n {s with heap := s.heap.set b cell}
      {t with heap := t.heap.set (address n t.env b) cell} := by
  refine ⟨h.vars, h.input, h.output, ?_, ?_, h.unique, ?_⟩
  · simpa only [List.length_set] using h.base
  · simpa only [List.length_set] using h.size
  · intro i
    change (t.heap.set (address n t.env b) cell)[address n t.env i]? = (s.heap.set b cell)[i]?
    rw [List.getElem?_set, List.getElem?_set]
    by_cases hbi : b = i
    · subst i
      simp [h.address_lt hb, hb]
    · simp [hbi, h.unique.ne hbi, h.block]

/-- Retiring allocations preserves the view of the original heap if its addresses are framed. -/
theorem View.arena (h : View n s t) {s' t' : State} (last : View n s' t')
    (frame : Frame t t') (grow : s.heap.length ≤ s'.heap.length) :
    View n {s' with heap := s'.heap.take s.heap.length}
      {t' with heap := t'.heap.take t.heap.length} := by
  have physicalGrow : t.heap.length ≤ t'.heap.length := by
    rw [h.size, last.size, frame.offset]
    omega
  refine ⟨last.vars, last.input, last.output, ?_, ?_, last.unique, ?_⟩
  · simpa only [List.length_take, min_eq_left grow] using h.base
  · simpa only [List.length_take, min_eq_left grow, min_eq_left physicalGrow, frame.offset]
      using h.size
  · intro b
    change (t'.heap.take t.heap.length)[address n t'.env b]? =
      (s'.heap.take s.heap.length)[b]?
    rw [List.getElem?_take, List.getElem?_take]
    by_cases hb : b < s.heap.length
    · have ht : address n t'.env b < t.heap.length := by
        rw [frame.same]
        exact h.address_lt hb
      simp only [ht, hb, if_true]
      exact last.block b
    · have hbase := h.base
      have ht : ¬ address n t'.env b < t.heap.length := by
        rw [frame.same, address, if_neg (by omega), h.size]
        omega
      simp [ht, hb]

end MachineKit.Control.Handles
