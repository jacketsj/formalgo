import Engine.Wide.Indexed

/-! # A bounded instruction trace from the portable compiler

All logical bank addresses fit the supplied two ranges and
all register values fit the supplied binary width. The
terminal instruction counts as one tick, just as in NatRun.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR

inductive Trace (L T : Nat) (q : List Nat) : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Prop
  | stop {pc pc' f g} : Effect L T (fetch q pc) f 1 pc' g → Trace L T q pc f g 1
  | next {pc pc' f g z k} : Effect L T (fetch q pc) f 0 pc' g →
      Trace L T q pc' g z k → Trace L T q pc f z (k+1)

variable {p : NatProg} {W M N L T k : Nat} {x y : NatState}

theorem Trace.final_fits {q : List Nat} {pc : Nat} {f g : Nat → Nat}
    (tr : Trace L T q pc f g k) (hf : Fits L f) : Fits L g := by
  induction tr with
  | stop h => exact h.fits hf
  | next h _ ih => exact ih (h.fits hf)

private theorem continue_run {i : NatInstr} {z : NatState}
    (hi : p[x.pc]? = some i) (h : Moves T L x i y)
    (ih : Fits L (image T y) → Trace L T (table p) y.pc (image T y) (image T z) k)
    (hf : Fits L (image T x)) :
    Trace L T (table p) x.pc (image T x) (image T z) (k+1) :=
  .next (by rw [fetch_table hi]; exact h) (ih (Effect.fits h hf))

-- Sketch: Follow the derivation instruction by instruction.
-- Each write maintains the live width for the suffix.
theorem interpret (h : NatRun p W M N x y k) (hw : W ≤ 2^L)
    (hm : M ≤ T) (hn : N ≤ T) (hf : Fits L (image T x)) :
    Trace L T (table p) x.pc (image T x) (image T y) k := by
  induction h with
  | halt s hi =>
    exact .stop (pc' := s.pc) (by rw [fetch_table hi]; exact halt s hf)
  | @const d v s _ _ hi hv _ ih =>
    exact continue_run hi (constant s T d (hv.trans_le hw)) ih hf
  | @copy d b s _ _ hi _ ih =>
    exact continue_run hi (copy s hf d b) ih hf
  | @bin op d a b v s _ _ hi he _ ih =>
    exact continue_run hi (binary s T d a b hw he) ih hf
  | @loadMem d a s _ _ hi hp _ _ ih =>
    exact continue_run hi (load_mem s hf d a (hp.trans_le hm)) ih hf
  | @storeMem a b s _ _ hi hp _ ih =>
    exact continue_run hi (store_mem s hf a b (hp.trans_le hm)) ih hf
  | @loadTape d a s _ _ hi hp _ _ ih =>
    exact continue_run hi (load_tape s hf d a (hp.trans_le hn)) ih hf
  | @storeTape a b s _ _ hi _ hp _ ih =>
    exact continue_run hi (store_tape s hf a b (hp.trans_le hn)) ih hf
  | @branchTrue a b t f s _ _ hi he _ ih =>
    have hh := branch s hf a b t f
    rw [if_pos he] at hh
    exact continue_run hi hh ih hf
  | @branchFalse a b t f s _ _ hi he _ ih =>
    have hh := branch s hf a b t f
    rw [if_neg he] at hh
    exact continue_run hi hh ih hf
  | @jump t s _ _ hi _ ih =>
    exact continue_run hi (jump s hf t) ih hf

end Engine.Wide.VM
