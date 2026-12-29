import MachineKit.HandleRestore

/-! # Disjointness of returned block addresses

Output blocks of the inner program are drawn from the address
image of the isolated scope. Retained blocks lie outside it.
The combined live addresses are injective, including when the
inner program allocates and retires blocks.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

structure Bridge (d e n m q : Nat) (s t u r w : State) : Prop where
  start : View (n+q) s t
  before : s.heap.length = n+q
  inner : View m u r
  after : u.heap.length = m
  outer : View n r w
  fixed : PreservedFrame n (entered s t d e n q) w

namespace Bridge
variable {d e n m q : Nat} {s t u r w : State}
  (h : Bridge d e n m q s t u r w)
include h

theorem gap_eq : w.env gap = t.env gap + q := by
  rw [h.fixed.offset]
  simp [entered]

theorem ptr_eq (i : Nat) : w.env (ptr i) = t.env (ptr i) := by
  rw [h.fixed.pointers]
  simp [entered,Env.set,show ptr i ≠ gap by change 4*i+1 ≠ 3; omega,staged_ptr]

theorem saved {i : Nat} (hi : i < e) : w.env (tmp (d+i)) = s.env (d+i) := by
  rw [h.fixed.saved]
  simp [entered,Env.set,(gap_ne_tmp (d+i)).symm,staged_tmp (d := d) (e := e)
    (show d+i < d+e by omega)]

theorem heap_le : t.heap.length ≤ w.heap.length := by
  rw [h.start.size,h.before,h.outer.size,h.gap_eq]
  have := h.outer.base
  omega

theorem cold_addr {i : Nat} (hi : i < q) :
    w.env (ptr (n+i)) = address (n+q) t.env (n+i) := by
  rw [h.ptr_eq,address,if_pos (by omega)]

theorem cold_lt {i : Nat} (hi : i < q) :
    w.env (ptr (n+i)) < w.heap.length := by
  rw [h.cold_addr hi]
  exact Nat.lt_of_lt_of_le (h.start.address_lt (by rw [h.before]; omega)) h.heap_le

theorem separate {i : Nat} (hi : i < q) (j : Nat) :
    ref n w r j ≠ w.env (ptr (n+i)) := by
  rw [ref,h.fixed.toFrame.same,h.cold_addr hi]
  exact hidden h.start hi _

theorem ref_addr {i : Nat} (hi : i < m) :
    ref n w r i = address n w.env (address m r.env i) := by
  exact congrArg (address n w.env) (show r.env (ptr i) = address m r.env i by
    rw [address,if_pos hi])

theorem combined_inj {i j : Nat} (hi : i < m+q) (hj : j < m+q)
    (he : combined n m w r i = combined n m w r j) : i = j := by
  unfold combined at he
  split at he <;> split at he
  · next a b =>
    rw [h.ref_addr a,h.ref_addr b] at he
    exact h.inner.unique (h.outer.unique he)
  · exact False.elim (h.separate (i := j-m) (by omega) i he)
  · exact False.elim (h.separate (i := i-m) (by omega) j he.symm)
  · rw [h.cold_addr (show i-m < q by omega),h.cold_addr (show j-m < q by omega)] at he
    have := h.start.unique he
    omega

theorem combined_lt {i : Nat} (hi : i < m+q) : combined n m w r i < w.heap.length := by
  unfold combined
  split
  · exact ref_lt h.outer h.inner h.after (by assumption)
  · exact h.cold_lt (by omega)

theorem combined_get {i : Nat} (hi : i < m+q) :
    w.heap[combined n m w r i]? = (u.heap ++ s.heap.drop n)[i]? := by
  unfold combined
  split
  · next ha =>
    rw [h.ref_addr ha,h.outer.block,h.inner.block,
      List.getElem?_append_left (by rw [h.after]; omega)]
  · have hq : i-m < q := by omega
    have hn := h.start.address_lt (show n+(i-m) < s.heap.length by rw [h.before]; omega)
    rw [h.cold_addr hq,List.getElem?_append_right (by rw [h.after]; omega),
      h.after,List.getElem?_drop]
    exact (h.fixed.hidden _ hn (hidden h.start hq)).trans (h.start.block _)

end Bridge

end MachineKit.Control.Handles.Isolation
