import MachineKit.HandleEnter

/-! # Resolve and save the live block addresses on return

A private call may have left arbitrary unused blocks in the heap.
Resolve each live handle separately into its physical location.
The original pointers stay live until the last lookup is done.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def collect (n b : Nat) : Nat → Stmt
  | 0 => .skip
  | k+1 => .seq (collect n b k) (.seq (resolve n (.var (reg (ptr k))))
    (.setVar (tmp (b+k)) (.var scratch)))

theorem collect_formed (n b k : Nat) : (collect n b k).wfCalls [] := by
  induction k <;> simp_all [collect,Stmt.wfCalls,resolve_formed]

def ref (n : Nat) (w r : State) (i : Nat) := address n w.env (r.env (ptr i))

structure Collected (n b k : Nat) (r w z : State) : Prop extends Frame w z where
  vars : ∀ i, z.env (reg i) = w.env (reg i)
  saved : ∀ i, i < b → z.env (tmp i) = w.env (tmp i)
  entry : ∀ i, i < k → z.env (tmp (b+i)) = ref n w r i
  heap : z.heap = w.heap
  input : z.inStream = w.inStream
  output : z.outStream = w.outStream

variable {n b k m V : Nat} {u r w z : State}

theorem ref_lt (hv : View n r w) (hu : View m u r) (hm : u.heap.length = m)
    {i : Nat} (hi : i < m) : ref n w r i < w.heap.length := by
  have h := hu.address_lt (show i < u.heap.length by omega)
  rw [address,if_pos hi] at h
  exact hv.address_lt h

theorem collect_step (h : Collected n b k r w z) :
    Collected n b (k+1) r w
      {z with env := (z.env.set scratch (ref n w r k)).set (tmp (b+k)) (ref n w r k)} := by
  have a := h.toFrame.trans (Frame.setScratch z (ref n w r k))
  refine ⟨⟨?_,?_⟩,?_,?_,?_,h.heap,h.input,h.output⟩
  · simpa only [Env.set_ne _ _ (gap_ne_tmp (b+k))] using a.offset
  · intro i
    simp only [Env.set_ne _ _ (ptr_ne_tmp i (b+k))]
    exact a.pointers i
  · intro i
    simp only [Env.set_ne _ _ (tmp_ne_reg (b+k) i).symm,
      Env.set_ne _ _ (show reg i ≠ scratch by change 4*i ≠ 7; omega),h.vars]
  · intro i hi
    have hn : tmp i ≠ tmp (b+k) := fun h => by have := tmp_inj h; omega
    simp only [Env.set_ne _ _ hn,
      Env.set_ne _ _ (show tmp i ≠ scratch by change 4*i+2 ≠ 7; omega),h.saved i hi]
  · intro i hi
    by_cases he : i = k
    · subst i
      simp
    · have hn : tmp (b+i) ≠ tmp (b+k) := fun h => by have := tmp_inj h; omega
      simp only [Env.set_ne _ _ hn,Env.set_ne _ _
        (show tmp (b+i) ≠ scratch by change 4*(b+i)+2 ≠ 7; omega),h.entry i (by omega)]

-- Sketch: The outer handle resolves the inner block number.
-- No output assignment overwrites a pointer needed by a later lookup.
theorem collect_exec (hv : View n r w) (hu : View m u r) (hm : u.heap.length = m)
    (one : 1 < V) (room : w.heap.length < V) (hk : k ≤ m) (b : Nat) :
    ∃ z j, Exec [] V (collect n b k) w z j ∧ Collected n b k r w z ∧
      j ≤ 1+k*(n+2) := by
  induction k with
  | zero =>
    exact ⟨w,1,.skip _,⟨.refl _,fun _ => rfl,fun _ _ => rfl,by simp,rfl,rfl,rfl⟩,by simp⟩
  | succ k ih =>
    obtain ⟨z,j,run,h,cost⟩ := ih (by omega)
    have hi : k < m := hk
    have hp := hu.address_lt (show k < u.heap.length by omega)
    rw [address,if_pos hi] at hp
    have hb := hv.size
    have ha := hv.base
    have hr := Nat.lt_trans (ref_lt hv hu hm hi) room
    have he : evalExpr V z.env (.var (reg (ptr k))) = some (r.env (ptr k)) := by
      simp [evalExpr,h.vars,hv.vars,show r.env (ptr k) < V by omega]
    have hs : address n z.env = address n w.env := h.toFrame.same n
    obtain ⟨p,hp',hc⟩ := resolve_exec (n := n) (t := z) one (by omega) he
      (by rw [hs]; exact hr)
    rw [hs] at hp'
    refine ⟨_,_,.seq run (.seq hp' (.setVar _ ?_)),collect_step h,?_⟩
    · simp [evalExpr,ref] at hr ⊢
      exact hr
    · rw [Nat.succ_mul]
      omega

end MachineKit.Control.Handles.Isolation
