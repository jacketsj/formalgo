import MachineKit.HandlePrivateEnv

/-! # A private register bank for a nested program

The bank is installed in three disjoint classes of registers. The
temporary slots hold the complete incoming prefix, even if the
inner program changes its own shape or drops blocks.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def bank (d e n : Nat) : Stmt :=
  .seq (.seq (.seq
    (moves tmp (fun i => .var (reg i)) (d+e))
    (moves (reg ∘ reg) (fun i => .var (tmp i)) d))
    (moves (reg ∘ ptr) (fun i => .lit i) n))
    (.setVar (reg gap) (.lit 0))

theorem bank_formed (d e n : Nat) : (bank d e n).wfCalls [] := by
  simp [bank,Stmt.wfCalls,moves_formed]

def staged (f s : Env) (d e n : Nat) : Env :=
  let a := overlay f tmp s (d+e)
  let b := overlay a (reg ∘ reg) s d
  (overlay b (reg ∘ ptr) id n).set (reg gap) 0

variable {f s : Env} {d e n : Nat}

theorem tmp_ne_reg (i j : Nat) : tmp i ≠ reg j := by change 4*i+2 ≠ 4*j; omega
theorem ptr_ne_reg (i j : Nat) : ptr i ≠ reg j := by change 4*i+1 ≠ 4*j; omega
theorem gap_ne_reg (j : Nat) : gap ≠ reg j := by change 3 ≠ 4*j; omega
theorem gap_ne_tmp (j : Nat) : gap ≠ tmp j := by change 3 ≠ 4*j+2; omega
theorem ptr_ne_tmp (i j : Nat) : ptr i ≠ tmp j := by change 4*i+1 ≠ 4*j+2; omega

theorem staged_other {v : Var} (hr : ∀ i, v ≠ reg i) :
    staged f s d e n v = overlay f tmp s (d+e) v := by
  unfold staged
  rw [Env.set_ne _ _ (hr gap)]
  rw [outside (dst := reg ∘ ptr) (fun j _ => hr (ptr j)),
    outside (dst := reg ∘ reg) (fun j _ => hr (reg j))]

theorem staged_tmp {i : Nat} (hi : i < d+e) :
    staged f s d e n (tmp i) = s i := by
  rw [staged_other (tmp_ne_reg i)]
  exact inside tmp_inj hi

theorem staged_ptr (i : Nat) :
    staged f s d e n (ptr i) = f (ptr i) := by
  rw [staged_other (ptr_ne_reg i)]
  exact outside fun j _ => ptr_ne_tmp i j

theorem staged_gap : staged f s d e n gap = f gap := by
  rw [staged_other gap_ne_reg]
  exact outside fun j _ => gap_ne_tmp j

theorem staged_regs (h : ∀ i, f (reg i) = s i) (i : Nat) :
    staged f s d e n (reg i) = privateEnv s d n i := by
  have ht (i : Nat) : overlay f tmp s (d+e) (reg i) = s i :=
    (outside (fun j _ => (tmp_ne_reg j i).symm)).trans (h i)
  have hr := overlay_lift ht reg s d
  have hp := overlay_lift hr ptr id n
  simp only [staged,privateEnv,Env.set,reg_inj.eq_iff,hp]

def bankPrice (d e n : Nat) := (d+e+1)+(d+1)+(n+1)+1

-- Sketch: Save every live field before writing the inner slots.
-- The inner pointers are the identity permutation.
theorem bank_exec {V : Nat} {t : State} (h : ∀ i, t.env (reg i) = s i)
    (hv : ∀ i, i < d+e → s i < V) (hn : n < V) :
    Exec [] V (bank d e n) t {t with env := staged t.env s d e n} (bankPrice d e n) := by
  have h₁ := copy_exec (k := d+e) (src := reg) (dst := tmp)
    (t := t) (fun i j _ _ => (tmp_ne_reg j i).symm) (fun i _ => h i) hv
  let a := overlay t.env tmp s (d+e)
  have h₂ := copy_exec (k := d) (src := tmp) (dst := reg ∘ reg)
    (t := {t with env := a}) (val := s) (W := V)
    (fun i j _ _ => tmp_ne_reg i (reg j))
    (fun _ hi => inside tmp_inj (by omega)) (fun _ hi => hv _ (by omega))
  let b := overlay a (reg ∘ reg) s d
  have h₃ := moves_exec (k := n) (rhs := fun i => .lit i) (dst := reg ∘ ptr)
    (t := {t with env := b}) (val := id) (W := V)
    (fun i hi => by simp [evalExpr,show i < V by omega])
  exact .seq (.seq (.seq h₁ h₂) h₃) (.setVar _ (by simp [evalExpr,show 0 < V by omega]))

end MachineKit.Control.Handles.Isolation
