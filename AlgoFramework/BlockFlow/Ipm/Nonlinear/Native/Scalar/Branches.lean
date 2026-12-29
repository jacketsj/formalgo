import BlockFlow.Ipm.Nonlinear.Native.Scalar.Layout

/-! # Certified scalar branches including totalized division and comparison -/

namespace BlockFlow.Ipm.Nonlinear.Native.Scalar

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer

def simple : ℕ → Kernel.Lines
  | 0 => [.move 14 0]
  | 1 => [.binary 14 .add 0 2]
  | 2 => [.binary 14 .sub 0 2]
  | 3 => [.binary 14 .mul 0 2]
  | 4 => [.binary 14 .div 0 2]
  | 5 => [.literal 3 0, .literal 4 1, .literal 5 2,
          .binary 14 .less 0 3, .binary 14 .mul 5 14,
          .binary 14 .sub 4 14, .binary 14 .mul 14 0]
  | 6 => [.literal 3 1, .binary 14 .less 2 0, .binary 14 .sub 3 14]
  | _ => []

def body : ℕ → LocalCode.Block
  | 7 => Kernel.code .forward
  | 8 => Kernel.code .inverse
  | j => emit (simple j)

def charge (f j : ℕ) : ℕ :=
  if j = 7 ∨ j = 8 then Kernel.steps f else (simple j).length

theorem charge_le (f : ℕ) (q : OpQ ℝ) : charge f (tag q) ≤ 2 * fee f := by
  have he : 7 ≤ 2 * fee f := by unfold fee; omega
  have hk := Kernel.steps_le f
  cases q <;> simp [charge,tag,simple] <;> omega

private theorem abs_formula (x : ℝ) :
    (1 - (if x < 0 then 2 else 0)) * x = |x| := by
  by_cases h : x < 0
  · rw [if_pos h,abs_of_neg h]; ring
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

private theorem le_formula (x y : ℝ) :
    1 - (if y < x then 1 else 0 : ℝ) = if x ≤ y then 1 else 0 := by
  by_cases h : x ≤ y
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem branch_runs (q : OpQ ℝ) {f : ℕ} (h : Supported f q)
    (s : Kernel.State) (hx : s 0 = left q) (hf : s 1 = f) (hy : s 2 = right q) :
    ∃ t, Runs (body (tag q)) s t (charge f (tag q)) ∧
      t 0 = left q ∧ t 1 = f ∧ t 14 = value q := by
  cases q with
  | H a => exact Kernel.code_runs .forward hx hf h
  | Hinv a => exact Kernel.code_runs .inverse hx hf h
  | _ =>
    simp only [tag,body,charge] <;>
      refine ⟨_,emit_runs _ s,?_⟩ <;>
      simp +decide [left,right] at hx hy <;>
      simp +decide [simple,tag,Kernel.read_step,Step.value,NativeReal.evalOp,
        hx,hf,hy,left,value,abs_formula,le_formula]

end BlockFlow.Ipm.Nonlinear.Native.Scalar
