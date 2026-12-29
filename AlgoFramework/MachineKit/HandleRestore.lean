import MachineKit.HandleLink

/-! # Return the scalar part of a nested call

First snapshot the active result outside the saved caller slots.
Publish those results and then the retained suffix. The result may
have a different number of fields from the original argument.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def restored (s u r : State) (d D e : Nat) : Env :=
  overlay (overlay r.env id u.env D) (D+·) (fun i => s.env (d+i)) e

def restore (d D e : Nat) : Stmt :=
  .seq (.seq
    (moves (fun i => tmp (d+e+i)) (fun i => .var (reg (reg i))) D)
    (moves reg (fun i => .var (tmp (d+e+i))) D))
    (moves (reg ∘ (D+·)) (fun i => .var (tmp (d+i))) e)

def restorePrice (D e : Nat) := D+1+(D+1)+(e+1)

theorem restore_formed (d D e : Nat) : (restore d D e).wfCalls [] := by
  simp [restore,Stmt.wfCalls,moves_formed]

def savedOut (u z : State) (d D e : Nat) : Env :=
  overlay z.env (fun i => tmp (d+e+i)) u.env D

def wroteOut (u z : State) (d D e : Nat) : Env :=
  overlay (savedOut u z d D e) reg u.env D

def returned (s u z : State) (d D e : Nat) : State :=
  {z with env := overlay (wroteOut u z d D e) (reg ∘ (D+·)) (fun i => s.env (d+i)) e}

variable {u r s z : State} {d D e V : Nat}

theorem returned_other {v : Var} (hr : ∀ i, v ≠ reg i) (ht : ∀ i, v ≠ tmp i) :
    (returned s u z d D e).env v = z.env v := by
  dsimp only [returned,wroteOut,savedOut]
  rw [outside (dst := reg ∘ (D+·)) (fun j _ => hr _),
    outside (dst := reg) (fun j _ => hr _),
    outside (dst := fun i => tmp (d+e+i)) (fun j _ => ht _)]

theorem returned_frame : Frame z (returned s u z d D e) :=
  ⟨returned_other gap_ne_reg gap_ne_tmp,fun i => returned_other (ptr_ne_reg i) (ptr_ne_tmp i)⟩

theorem returned_vars (hz : ∀ i, z.env (reg i) = r.env i) (i : Nat) :
    (returned s u z d D e).env (reg i) = restored s u r d D e i := by
  have hs (j : Nat) : savedOut u z d D e (reg j) = r.env j := by
    unfold savedOut
    rw [outside (dst := fun i => tmp (d+e+i)) (fun k _ => (tmp_ne_reg _ j).symm),hz]
  exact overlay_lift (overlay_lift hs id u.env D) (D+·) (fun i => s.env (d+i)) e i

theorem wrote_saved (hs : ∀ i, i < e → z.env (tmp (d+i)) = s.env (d+i))
    {i : Nat} (hi : i < e) : wroteOut u z d D e (tmp (d+i)) = s.env (d+i) := by
  unfold wroteOut savedOut
  rw [outside (dst := reg) (fun j _ => tmp_ne_reg _ j)]
  refine (outside ?_).trans (hs _ hi)
  intro j _ h
  have := tmp_inj h
  omega

-- Sketch: The two source ranges occupy disjoint temporary slots.
-- Repeated writes target only the result register class.
theorem restore_exec (hz : ∀ i, z.env (reg (reg i)) = u.env i)
    (hs : ∀ i, i < e → z.env (tmp (d+i)) = s.env (d+i))
    (hu : ∀ i, i < D → u.env i < V)
    (hf : ∀ i, i < e → s.env (d+i) < V) :
    Exec [] V (restore d D e) z (returned s u z d D e) (restorePrice D e) := by
  have a := copy_exec (src := reg ∘ reg) (dst := fun i => tmp (d+e+i)) (t := z)
    (fun i j _ _ => (tmp_ne_reg _ _).symm) (fun i _ => hz i) hu
  have b := copy_exec (src := fun i => tmp (d+e+i)) (dst := reg)
    (t := {z with env := savedOut u z d D e})
    (fun i j _ _ => tmp_ne_reg _ _) (fun i hi => inside (tmp_offset _) hi) hu
  have c := copy_exec (src := fun i => tmp (d+i)) (dst := reg ∘ (D+·))
    (t := {z with env := wroteOut u z d D e}) (val := fun i => s.env (d+i))
    (fun i j _ _ => tmp_ne_reg _ _) (fun i hi => wrote_saved hs hi) hf
  exact .seq (.seq a b) c

end MachineKit.Control.Handles.Isolation
