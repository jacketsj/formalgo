import BlockFlow.Ipm.Nonlinear.Native.Kernel.Init

/-! # Compute the next trial power by repeated squaring -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

def halve : Lines := [.binary 6 .div 6 3, .move 9 2, .move 10 3]
def square : Lines := [.binary 9 .add 9 9, .binary 10 .mul 10 10]
def squares : LocalCode.Block := loop (9 : Fin 16) 6 (emit square)

variable {s : State} {x : ℝ} {f i j k : ℕ}

structure Pair (s : State) (i : ℕ) : Prop where
  width : s 9 = 2^i
  power : s 10 = 2^(2^i : ℕ)

theorem halve_step (h : Ready s x f k (2^(j+1))) :
    Ready (run halve s) x f k (2^j) ∧ Pair (run halve s) 0 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp +decide [halve,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.input,h.fuel,h.one,h.two,h.polarity,h.shifted,h.width,h.index,h.power,h.zero,pow_succ]

theorem square_step (h : Ready s x f k (2^j)) (p : Pair s i) :
    Ready (run square s) x f k (2^j) ∧ Pair (run square s) (i+1) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp +decide [square,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.input,h.fuel,h.one,h.two,h.polarity,h.shifted,h.width,h.index,h.power,h.zero,
      p.width,p.power,pow_succ,mul_two,pow_add]

-- Sketch: doubling and squaring advance in lockstep until the
-- doubled counter equals the new interval width.
theorem squares_runs (d : ℕ) (hd : i+d = j) (h : Ready s x f k (2^j)) (p : Pair s i) :
    ∃ t, Runs squares s t (3*d+1) ∧ Ready t x f k (2^j) ∧ Pair t j := by
  induction d generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hd
    subst i
    exact ⟨s,stop _ _ _ (p.width.trans h.width.symm),h,p⟩
  | succ d ih =>
    obtain ⟨hr,hn⟩ := square_step h p
    obtain ⟨t,ht,hout,hpair⟩ := ih (i := i+1) (by omega) hr hn
    have he : s 9 ≠ s 6 := by
      rw [p.width,h.width]
      exact ne_of_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
    rw [show 3*(d+1)+1 = 2+(3*d+1)+1 by omega]
    exact ⟨t,more he (emit_runs square s) ht,hout,hpair⟩

end BlockFlow.Ipm.Nonlinear.Native.Kernel
