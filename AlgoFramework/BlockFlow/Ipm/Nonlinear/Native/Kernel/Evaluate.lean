import BlockFlow.Ipm.Nonlinear.Native.Kernel.Search

/-! # Evaluate the affine piece and restore the input sign -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

def finish (m : Mode) : Lines :=
  match m with
  | .forward => [.binary 14 .div 5 8, .binary 14 .add 14 7,
                 .binary 14 .sub 14 2, .binary 14 .mul 4 14]
  | .inverse => [.binary 14 .sub 5 7, .binary 14 .mul 8 14,
                 .binary 14 .sub 14 2, .binary 14 .mul 4 14]

noncomputable def answer (m : Mode) (x : ℝ) : ℝ :=
  match m with
  | .forward => H x
  | .inverse => Hinv x

theorem restore (m : Mode) (x : ℝ) : sign x * answer m |x| = answer m x := by
  by_cases hx : x < 0
  · cases m <;> simp [sign,hx,abs_of_neg hx,answer,H_neg,BregGrid.Hinv_odd]
  · simp [sign,hx,abs_of_nonneg (le_of_not_gt hx)]

variable {s : State} {x : ℝ} {f : ℕ}

theorem finish_step (m : Mode) (h : Ready s x f (target m x - 1) 1) :
    let t := run (finish m) s
    t 0 = x ∧ t 1 = f ∧ t 14 = answer m x := by
  rw [← restore m x]
  have hx := abs_nonneg x
  have hh := BregGrid.H_affine _ hx (dyadic_branch hx).1 (dyadic_branch hx).2
  have hi := BregGrid.Hinv_affine _ hx (inverse_branch hx).1 (inverse_branch hx).2
  cases m <;>
    simp +decide [finish,read_step,Step.value,NativeReal.evalOp,h.input,h.fuel,h.one,
      h.polarity,h.shifted,h.index,h.power,target,answer,hh,hi]

def code (m : Mode) : LocalCode.Block :=
  seq (seq (seq (emit init) widen) (search m)) (emit (finish m))

def steps (f : ℕ) := 12 + (3*f+1) + cost f + 4

theorem steps_le (f : ℕ) : steps f ≤ 2 * fee f := by
  unfold steps fee positiveFee
  nlinarith [cost_bound f]

-- Sketch: initialize the bank at any offset, widen, bisect, and
-- apply the affine formula. Neither input is consumed.
theorem code_runs (m : Mode) (hx : s 0 = x) (hf : s 1 = f) (hc : Supported m x f) :
    ∃ t, Runs (code m) s t (steps f) ∧ t 0 = x ∧ t 1 = f ∧ t 14 = answer m x := by
  obtain ⟨hr,hn⟩ := initialized s x f hx hf
  obtain ⟨u,hu,hu'⟩ := widen_runs (f := f) (s := run init s) (x := x) (i := 0) f (by omega) (by simpa using hr) (by simpa using hn)
  have hb : Brackets 0 f (target m x) := by
    have := target_le hc
    have hp : 0 < (2:ℕ)^f := by positivity
    unfold Brackets
    omega
  obtain ⟨v,hv,hv'⟩ := search_runs m hu' hb
  have hh := (((emit_runs init s).seq hu).seq hv).seq (emit_runs (finish m) v)
  rw [show (finish m).length = 4 by cases m <;> rfl] at hh
  exact ⟨_,hh,finish_step m hv'⟩

end BlockFlow.Ipm.Nonlinear.Native.Kernel
