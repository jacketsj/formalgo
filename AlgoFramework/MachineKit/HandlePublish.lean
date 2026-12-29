import MachineKit.HandleCollect

/-! # Prepare a combined table of active and retained block pointers

Only the resolved outputs of the callee and the untouched caller
suffix are published. None of the intermediate blocks is copied.
-/

namespace MachineKit.Control.Handles.Isolation
open Formalgo.Lib.IR

def combined (n m : Nat) (w r : State) (i : Nat) :=
  if i < m then ref n w r i else w.env (ptr (n+(i-m)))

variable {n m b q V : Nat} {r w z : State}

theorem tmp_offset (b : Nat) : Function.Injective (fun i => tmp (b+i)) := by
  intro i j h
  exact Nat.add_left_cancel (tmp_inj h)

def cache (n m b q : Nat) : Stmt :=
  moves (fun i => tmp (b+(m+i))) (fun i => .var (ptr (n+i))) q

def cached (n m b q : Nat) (w z : State) : State :=
  {z with
    env := overlay z.env (fun i => tmp (b+(m+i))) (fun i => w.env (ptr (n+i))) q}

theorem cache_exec (h : Collected n b m r w z) (bound : ∀ i, i < q → w.env (ptr (n+i)) < V) :
    Exec [] V (cache n m b q) z (cached n m b q w z) (q+1) := by
  exact copy_exec (src := fun i => ptr (n+i)) (t := z)
    (dst := fun i => tmp (b+(m+i))) (fun i j _ _ => ptr_ne_tmp _ _)
    (fun i _ => h.pointers _) bound

theorem cached_visible {i : Nat} (hi : i < b+m) :
    (cached n m b q w z).env (tmp i) = z.env (tmp i) := by
  apply outside
  intro j _ he
  have := tmp_inj he
  omega

theorem cached_entry (h : Collected n b m r w z) {i : Nat} (hi : i < m+q) :
    (cached n m b q w z).env (tmp (b+i)) = combined n m w r i := by
  unfold combined
  split
  · next hm =>
    rw [cached_visible (by omega),h.entry i hm]
  · next hm =>
    have he := inside (e := z.env) (val := fun j => w.env (ptr (n+j)))
      ((tmp_offset b).comp (show Function.Injective (fun j => m+j) from
        fun _ _ => Nat.add_left_cancel)) (show i-m < q by omega)
    simpa only [cached,Function.comp_def,Nat.add_sub_of_le (show m ≤ i by omega)] using he

def publish (b m q : Nat) : Stmt :=
  moves ptr (fun i => .var (tmp (b+i))) (m+q)

def published (n m b q : Nat) (w r z : State) : State :=
  let a := cached n m b q w z
  {a with env := overlay a.env ptr (combined n m w r) (m+q)}

theorem publish_exec (h : Collected n b m r w z)
    (fit : ∀ i, i < m+q → combined n m w r i < V) :
    Exec [] V (publish b m q) (cached n m b q w z) (published n m b q w r z) (m+q+1) :=
  copy_exec (src := fun i => tmp (b+i)) (dst := ptr) (t := cached n m b q w z)
    (fun i j _ _ => (ptr_ne_tmp _ _).symm) (fun i hi => cached_entry h hi) fit

theorem pub_ptr {i : Nat} (hi : i < m+q) :
    (published n m b q w r z).env (ptr i) = combined n m w r i :=
  inside ptr_inj hi

theorem pub_reg (h : Collected n b m r w z) (i : Nat) :
    (published n m b q w r z).env (reg i) = w.env (reg i) := by
  dsimp only [published,cached]
  rw [outside (dst := ptr) (fun j _ => (ptr_ne_reg j i).symm),
    outside (dst := fun j => tmp (b+(m+j))) (fun j _ => (tmp_ne_reg _ i).symm),h.vars]

theorem pub_saved (h : Collected n b m r w z) {i : Nat} (hi : i < b) :
    (published n m b q w r z).env (tmp i) = w.env (tmp i) := by
  dsimp only [published]
  rw [outside (dst := ptr) (fun j _ => (ptr_ne_tmp j i).symm),
    cached_visible (by omega),h.saved _ hi]

theorem pub_gap (h : Collected n b m r w z) :
    (published n m b q w r z).env gap = w.env gap := by
  dsimp only [published,cached]
  rw [outside (dst := ptr) (fun j _ => show gap ≠ ptr j by change 3 ≠ 4*j+1; omega),
    outside (dst := fun j => tmp (b+(m+j))) (fun j _ => gap_ne_tmp _),h.offset]

end MachineKit.Control.Handles.Isolation
