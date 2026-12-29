import MachineKit.HandlePublish

/-! # Reconnect live blocks after an isolated call

The physical gap loses the preserved suffix and gains the retired
inner blocks. The register bank remains untouched for the last
scalar transfer.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

structure Linked (n m b q : Nat) (r w z : State) : Prop where
  ptrs : ∀ i, i < m+q → z.env (ptr i) = combined n m w r i
  offset : z.env gap = w.env gap - q + r.env gap
  vars : ∀ i, z.env (reg i) = w.env (reg i)
  saved : ∀ i, i < b → z.env (tmp i) = w.env (tmp i)
  heap : z.heap = w.heap
  input : z.inStream = w.inStream
  output : z.outStream = w.outStream

def link (n m b q : Nat) : Stmt :=
  .seq (.seq (.seq (collect n b m) (cache n m b q)) (publish b m q))
    (.setVar gap (.bin .add (.bin .sub (.var gap) (.lit q)) (.var (reg gap))))

theorem link_formed (n m b q : Nat) : (link n m b q).wfCalls [] := by
  simp [link,cache,publish,Stmt.wfCalls,moves_formed,collect_formed]

def linkPrice (n m q : Nat) := 1+m*(n+2)+(q+1)+(m+q+1)+1

variable {n m b q V : Nat} {u r w z : State}

def linked (n m b q : Nat) (w r z : State) : State :=
  let a := published n m b q w r z
  {a with env := a.env.set gap (w.env gap-q+r.env gap)}

theorem linked_ok (h : Collected n b m r w z) : Linked n m b q r w (linked n m b q w r z) := by
  refine ⟨?_,by simp [linked],?_,?_,h.heap,h.input,h.output⟩
  · intro i hi
    simp [linked,Env.set,show ptr i ≠ gap by change 4*i+1 ≠ 3; omega,pub_ptr hi]
  · intro i
    simp [linked,Env.set,(gap_ne_reg i).symm,pub_reg h]
  · intro i hi
    simp [linked,Env.set,(gap_ne_tmp i).symm,pub_saved h hi]

-- Sketch: Resolve every output pointer before overwriting the old
-- pointers. Both active and retained addresses fit the ambient cap.
theorem link_exec (hv : View n r w) (hu : View m u r) (hm : u.heap.length = m)
    (one : 1 < V) (room : w.heap.length < V) (hq : q ≤ w.env gap)
    (hc : ∀ i, i < q → w.env (ptr (n+i)) < V) (b : Nat) :
    ∃ z j, Exec [] V (link n m b q) w z j ∧ Linked n m b q r w z ∧ j ≤ linkPrice n m q := by
  have fit (i : Nat) (hi : i < m+q) : combined n m w r i < V := by
    unfold combined
    split
    · next h => exact Nat.lt_trans (ref_lt hv hu hm h) room
    · exact hc _ (by omega)
  obtain ⟨z,j,hz,ha,hj⟩ := collect_exec hv hu hm one room (le_refl m) b
  refine ⟨_,_,.seq (.seq (.seq hz (cache_exec ha hc)) (publish_exec ha fit))
    (.setVar _ ?_),linked_ok ha,?_⟩
  · have hs := hv.size
    have ht := hu.size
    simp [evalExpr,evalBinOp,pub_reg ha,pub_gap ha,hv.vars,hq,
      show w.env gap < V by omega,show q < V by omega,show r.env gap < V by omega,
      show w.env gap-q+r.env gap < V by omega]
  · unfold linkPrice
    omega

end MachineKit.Control.Handles.Isolation
