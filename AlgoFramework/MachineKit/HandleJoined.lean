import MachineKit.HandleBridge

/-! # Final view of a nested execution

Connect the link and the scalar return to the new logical heap.
The address map consists of the two live ranges followed by a
fresh contiguous suffix for later allocations.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def joined (s u r : State) (d D e n : Nat) : State :=
  {u with
    heap := u.heap ++ s.heap.drop n
    env := restored s u r d D e}

namespace Bridge
variable {d D e n m q : Nat} {s t u r w z : State}
    (h : Bridge d e n m q s t u r w) (l : Linked n m (d+e) q r w z)
include h l

theorem size : z.heap.length = m+q+z.env gap := by
  rw [l.heap,h.outer.size,h.inner.size,h.after,l.offset,h.gap_eq]
  omega

theorem injective : Function.Injective (address (m+q) z.env) := by
  intro i j he
  have hi (a : Nat) (ha : a < m+q) : combined n m w r a < m+q+z.env gap := by
    rw [← h.size l,l.heap]
    exact h.combined_lt ha
  unfold address at he
  split at he <;> split at he
  · next a b =>
    rw [l.ptrs i a,l.ptrs j b] at he
    exact h.combined_inj a b he
  · next a b =>
    rw [l.ptrs i a] at he
    have := hi _ a
    omega
  · next a b =>
    rw [l.ptrs j b] at he
    have := hi _ b
    omega
  · omega

theorem view : View (m+q) (joined s u r d D e n) (returned s u z d D e) := by
  have hl : (joined s u r d D e n).heap.length = m+q := by
    simp [joined,h.after,h.before]
  have hf : Frame z (returned s u z d D e) := returned_frame
  refine ⟨returned_vars (fun i => (l.vars i).trans (h.outer.vars i)),?_,?_,by omega,?_,?_,?_⟩
  · exact l.input.trans (h.outer.input.trans h.inner.input)
  · exact l.output.trans (h.outer.output.trans h.inner.output)
  · rw [hl,hf.offset]
    exact h.size l
  · rw [hf.same]
    exact h.injective l
  · intro i
    rw [hf.same]
    change z.heap[address (m+q) z.env i]? = _
    unfold address
    split
    · next hi =>
      rw [l.ptrs i hi,l.heap]
      exact h.combined_get hi
    · rw [List.getElem?_eq_none (by rw [h.size l]; omega),
        List.getElem?_eq_none (by omega)]

end Bridge

end MachineKit.Control.Handles.Isolation
