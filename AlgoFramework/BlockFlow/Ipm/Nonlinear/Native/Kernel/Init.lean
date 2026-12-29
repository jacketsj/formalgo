import BlockFlow.Ipm.Nonlinear.Native.Kernel.Basic

/-! # Initialize the register bank and grow its initial search width -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

def init : Lines :=
  [.literal 15 0, .literal 2 1, .literal 3 2,
   .binary 4 .less 0 15, .binary 4 .mul 3 4, .binary 4 .sub 2 4,
   .binary 5 .mul 4 0, .binary 5 .add 5 2,
   .move 6 2, .move 7 15, .move 8 2, .move 9 15]

theorem read_step (i : Step 16) (s : State) (j : Fin 16) :
    i.run s j = if j = i.target then i.value s else s j := by
  simp [Step.run,Function.update_apply]

theorem initialized (s : State) (x : ℝ) (f : ℕ) (hx : s 0 = x) (hf : s 1 = f) :
    Ready (run init s) x f 0 1 ∧ run init s 9 = 0 := by
  have hs : 1 - (if x < 0 then 2 else 0 : ℝ) = sign x := by
    unfold sign
    split <;> norm_num
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp +decide [init,read_step,Step.target,Step.value,NativeReal.evalOp,hx,hf,hs,sign_mul]

def grow : Lines := [.binary 9 .add 9 2, .binary 6 .add 6 6]

def widen : LocalCode.Block := loop (9 : Fin 16) 1 (emit grow)

variable {s : State} {x : ℝ} {f i : ℕ}

theorem grow_step (h : Ready s x f 0 (2^i)) (hc : s 9 = i) :
    Ready (run grow s) x f 0 (2^(i+1)) ∧ run grow s 9 = ↑(i+1 : ℕ) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp +decide [grow,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.input,h.fuel,h.one,h.two,h.polarity,h.shifted,h.width,h.index,h.power,h.zero,hc,
      pow_succ,mul_two]

-- Sketch: the counter reaches the supplied fuel in exactly f iterations.
theorem widen_runs (d : ℕ) (hd : i+d = f) (h : Ready s x f 0 (2^i)) (hc : s 9 = i) :
    ∃ t, Runs widen s t (3*d+1) ∧ Ready t x f 0 (2^f) := by
  induction d generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst i
    exact ⟨s,stop _ _ _ (hc.trans h.fuel.symm),h⟩
  | succ d ih =>
    obtain ⟨hr,hn⟩ := grow_step h hc
    obtain ⟨t,ht,hout⟩ := ih (i := i+1) (by omega) hr hn
    have he : s 9 ≠ s 1 := by rw [hc,h.fuel]; exact_mod_cast (show i ≠ f by omega)
    rw [show 3*(d+1)+1 = 2+(3*d+1)+1 by omega]
    exact ⟨t,more he (emit_runs grow s) ht,hout⟩

end BlockFlow.Ipm.Nonlinear.Native.Kernel
