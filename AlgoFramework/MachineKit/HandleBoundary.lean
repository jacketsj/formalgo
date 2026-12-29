import MachineKit.HandleRun
import MachineKit.HandleSelection
import MachineKit.HandleShuffle

/-! At an interface, only block names cross the boundary. Replacing a
block is independent of its length. A raw body may also allocate new
blocks. Its consecutive suffix becomes available to subsequent bodies. -/

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

variable {W n m k : Nat} {p : Stmt} {s u t : State} {ys : FullHeap} {order : List Nat}

private theorem install (h : Selection order s.heap ys) (v : View n s t)
    (room : t.heap.length < W) :
    ∃ a j, Exec [] W (shuffle n s.heap.length order) t a j ∧
      View ys.length {s with heap := ys} a ∧
      a.heap.length = t.heap.length ∧ j ≤ 2 * order.length + 3 := by
  have short : order.length ≤ s.heap.length := h.length ▸ h.le
  have fits : ∀ i ∈ order, address n t.env i < W :=
    fun i hi => Nat.lt_trans (v.address_lt (h.valid i hi)) room
  obtain ⟨e,j,run,vars,off,ptrs,ct⟩ :=
    shuffle_exec v.base (v.size ▸ room) short h.valid fits
  have a := h.view v vars off ptrs
  rw [← h.length] at a
  exact ⟨_,j,run,a,rfl,ct⟩

theorem Run.select (h : Selection order s.heap ys) (len : s.heap.length = n) :
    Run W (shuffle n n order) s {s with heap := ys} (2 * order.length + 3) where
  words := Nat.le_trans h.words (Nat.le_add_right _ _)
  exec := by
    intro V t _ _ v room
    subst n
    obtain ⟨a,j,run,w,space,ct⟩ := install h v (W := V) (by omega)
    exact ⟨a,j,run,w,by omega,ct⟩

/-- A direct implementation can serve a client using block references.
When the set of live blocks is unchanged the routing table is unchanged. -/
def adapt (n m : Nat) (p : Stmt) : Stmt :=
  if n = m then route n p
  else .seq (route n p) (shuffle n m (List.range m))

theorem adapt_formed (n m : Nat) (p : Stmt) : (adapt n m p).wfCalls [] := by
  unfold adapt
  split <;> simp [Stmt.wfCalls, route_formed, shuffle_formed]

def overhead (n m : Nat) := n + 2 + (2*m+3)

theorem overhead_pos (n m : Nat) : 1 ≤ overhead n m := by unfold overhead; omega

theorem Run.direct (h : Exec [] W p s u k)
    (input : s.heap.length = n) (output : u.heap.length = m) :
    Run W (adapt n m p) s u (overhead n m * k) where
  words := by
    have := Nat.mul_le_mul_right k (overhead_pos n m)
    rw [Nat.one_mul] at this
    exact Nat.le_trans h.heapWords_le (Nat.add_le_add_left this _)
  exec := by
    intro V t one le v room
    subst n m
    have ct : (s.heap.length+2)*k + (2*u.heap.length+3) ≤
        overhead s.heap.length u.heap.length * k := by
      unfold overhead
      rw [Nat.add_mul (s.heap.length+2) (2*u.heap.length+3)]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h.steps_pos) _
    have small : k ≤ (s.heap.length+2)*k := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨r,j,run,vr,fr,bound⟩ := route_exec (widen_exec h le) one v (by omega)
    have size : r.heap.length ≤ t.heap.length + k := by
      rw [vr.size, v.size, fr.offset]
      have := (heap_length h).2
      omega
    unfold adapt
    split
    · rename_i he
      rw [he] at vr
      exact ⟨r,j,run,vr,by omega,by omega⟩
    · obtain ⟨a,l,exit,last,eq,work⟩ :=
        install (Selection.identity u.heap) vr (W := V) (by omega)
      rw [List.length_range] at work
      exact ⟨_,_,.seq run exit,last,by omega,by omega⟩

end MachineKit.Control.Handles
