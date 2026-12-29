import MachineKit.HandleJoined

/-! # The concrete return from an isolated body

Restore all arrays and scalar fields under the same ambient cap.
Execution time is bounded by the static input and output shapes.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def leave (d D e n m q : Nat) : Stmt :=
  .seq (link n m (d+e) q) (restore d D e)

def leavePrice (D e n m q : Nat) := linkPrice n m q + restorePrice D e

theorem leave_formed (d D e n m q : Nat) : (leave d D e n m q).wfCalls [] := by
  simp [leave,Stmt.wfCalls,link_formed,restore_formed]

variable {d D e n m q V : Nat} {s t u r w : State}

-- Sketch: Physical output addresses are strictly below the region
-- limit. The caller suffix and result fields fit by their own bounds.
theorem Bridge.leave_exec (h : Bridge d e n m q s t u r w)
    (one : 1 < V) (room : w.heap.length < V)
    (hu : ∀ i, i < D → u.env i < V) (hs : ∀ i, i < d+e → s.env i < V) :
    ∃ a j, Exec [] V (leave d D e n m q) w a j ∧ View (m+q) (joined s u r d D e n) a ∧
      a.heap = w.heap ∧ j ≤ leavePrice D e n m q := by
  obtain ⟨z,j,run,l,bj⟩ := link_exec h.outer h.inner h.after one room
    (q := q) (by rw [h.gap_eq]; omega)
    (fun _ hi => Nat.lt_trans (h.cold_lt hi) room) (d+e)
  have hz (i : Nat) : z.env (reg (reg i)) = u.env i := by
    rw [l.vars,h.outer.vars,h.inner.vars]
  have ht (i : Nat) (hi : i < e) : z.env (tmp (d+i)) = s.env (d+i) := by
    rw [l.saved _ (by omega),h.saved hi]
  exact ⟨_,_,.seq run (restore_exec hz ht hu (fun i hi => hs _ (by omega))),
    h.view l,l.heap,Nat.add_le_add bj (Nat.le_refl _)⟩

end MachineKit.Control.Handles.Isolation
