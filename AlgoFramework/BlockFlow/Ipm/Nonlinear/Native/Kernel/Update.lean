import BlockFlow.Ipm.Nonlinear.Native.Kernel.Squares

/-! # Branchless update of the exponent and its power -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

def trial (m : Mode) : Lines :=
  [.binary 11 .mul 8 10, .binary 12 .add 7 6, .binary 13 .add 12 2,
   .binary 13 .less (match m with | .forward => 11 | .inverse => 13) 5]

def select : Lines :=
  [.binary 12 .mul 6 13, .binary 7 .add 7 12, .binary 11 .sub 11 8,
   .binary 11 .mul 11 13, .binary 8 .add 8 11]

variable {s : State} {x : ℝ} {f j k : ℕ}

theorem trial_step (m : Mode) (h : Ready s x f k (2^j)) (p : Pair s j) :
    let t := run (trial m) s
    Ready t x f k (2^j) ∧ t 11 = 2^(k+2^j) ∧
      t 13 = if k+2^j < target m x then 1 else 0 := by
  simp only [← test_iff]
  cases m <;>
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp +decide [trial,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.input,h.fuel,h.one,h.two,h.polarity,h.shifted,h.width,h.index,h.power,h.zero,
      p.power,testValue,pow_add]

noncomputable def next (k j a : ℕ) : ℕ :=
  if k + 2^j < a then k + 2^j else k

theorem select_step {a : ℕ} (h : Ready s x f k (2^j))
    (hp : s 11 = 2^(k+2^j)) (hb : s 13 = if k+2^j < a then 1 else 0) :
    Ready (run select s) x f (next k j a) (2^j) := by
  by_cases he : k+2^j < a <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [select,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.input,h.fuel,h.one,h.two,h.polarity,h.shifted,h.width,h.index,h.power,h.zero,
      hp,hb,next,he]

def Brackets (k j a : ℕ) : Prop := k ≤ a-1 ∧ a-1 < k + 2^j

theorem brackets_next {a : ℕ} (h : Brackets k (j+1) a) :
    Brackets (next k j a) j a := by
  unfold Brackets at *
  rw [pow_succ] at h
  unfold next
  have hpos : 0 < (2:ℕ)^j := by positivity
  split <;> omega

end BlockFlow.Ipm.Nonlinear.Native.Kernel
