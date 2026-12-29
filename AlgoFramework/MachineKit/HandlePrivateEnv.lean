import MachineKit.HandleTransfers

/-! # Canonical environment for a nested block program

All outer fields live at multiples of four. Move the active fields
one level deeper, install identity handles in that private namespace
and leave the other logical registers at their inherited values.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

theorem reg_inj : Function.Injective reg := by
  intro i j h
  change 4*i = 4*j at h
  omega

theorem tmp_inj : Function.Injective tmp := by
  intro i j h
  change 4*i+2 = 4*j+2 at h
  omega

theorem ptr_inj : Function.Injective ptr := by
  intro i j h
  change 4*i+1 = 4*j+1 at h
  omega

def inherits (e : Env) (d : Nat) : Env := fun i => if i < d then e i else e (reg i)

def privateEnv (e : Env) (d n : Nat) : Env :=
  (overlay (overlay e reg e d) ptr id n).set gap 0

theorem private_regs (e : Env) (d n i : Nat) :
    privateEnv e d n (reg i) = inherits e d i := by
  unfold privateEnv inherits
  rw [Env.set_ne _ _ (show reg i ≠ gap by change 4*i ≠ 3; omega)]
  rw [outside (fun j _ => show reg i ≠ ptr j by change 4*i ≠ 4*j+1; omega)]
  split
  · exact inside reg_inj (by assumption)
  · rename_i hn
    exact outside (k := d) (dst := reg) (fun j hj h => hn ((reg_inj h).symm ▸ hj))

theorem private_address (e : Env) (d n i : Nat) :
    address n (privateEnv e d n) i = i := by
  unfold address privateEnv
  split
  · rw [Env.set_ne _ _ (show ptr i ≠ gap by change 4*i+1 ≠ 3; omega)]
    exact inside ptr_inj (by assumption)
  · simp

-- Sketch: Parallel register moves lift through the register renaming.
theorem overlay_lift {e f : Env} (h : ∀ i, f (reg i) = e i)
    (dst val : Nat → Nat) (k i : Nat) :
    overlay f (reg ∘ dst) val k (reg i) = overlay e dst val k i := by
  induction k with
  | zero => exact h i
  | succ k ih => simp [overlay,Env.set,reg_inj.eq_iff,ih]

def virtual (s : State) (d n : Nat) : State :=
  {s with env := privateEnv s.env d n, heap := s.heap.take n}

def localState (s : State) (d n : Nat) : State :=
  {s with env := inherits s.env d, heap := s.heap.take n}

theorem virtual_view (s : State) (d n : Nat) (hn : n ≤ s.heap.length) :
    View n (localState s d n) (virtual s d n) := by
  refine ⟨private_regs s.env d n,rfl,rfl,?_,?_,?_,?_⟩
  · simp [localState,hn]
  · simp [localState,virtual,privateEnv]
  · intro i j h
    simpa only [virtual,private_address] using h
  · intro i
    simp only [virtual,private_address,localState]

end MachineKit.Control.Handles.Isolation
