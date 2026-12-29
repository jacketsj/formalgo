import Engine.NativeRealLocal
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Scalar

/-! # The search interval shared by both native regularizer programs -/

namespace BlockFlow.Ipm.Nonlinear.Native.Kernel

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode
open Execution.Regularizer Gen Parameters

inductive Mode
  | forward
  | inverse

noncomputable def target (m : Mode) (x : ℝ) : ℕ :=
  match m with
  | .forward => scaleBits (|x| + 1)
  | .inverse => ⌈|x|⌉₊

def Supported (m : Mode) (x : ℝ) (f : ℕ) : Prop :=
  match m with
  | .forward => |x| + 1 ≤ (2 : ℝ) ^ exponentCap f
  | .inverse => |x| ≤ (exponentCap f : ℝ)

theorem target_le {m : Mode} {x : ℝ} {f : ℕ} (h : Supported m x f) :
    target m x ≤ 2^f := by
  cases m with
  | forward => exact (scaleBits_le_iff _ _).mpr h
  | inverse => exact Nat.ceil_le.mpr h

noncomputable def testValue (m : Mode) (i : ℕ) : ℝ :=
  match m with
  | .forward => 2^i
  | .inverse => (i : ℝ) + 1

theorem test_iff (m : Mode) (x : ℝ) (i : ℕ) :
    testValue m i < |x| + 1 ↔ i < target m x := by
  rw [lt_iff_not_ge,lt_iff_not_ge (a := i)]
  cases m with
  | forward => exact not_congr (scaleBits_le_iff _ _).symm
  | inverse => simp [testValue,target,Nat.ceil_le]

abbrev State := Bank 16
abbrev Lines := Program 16

noncomputable def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- The persistent part of the register bank. The six scratch slots
9 through 14 are free between steps. -/
structure Ready (s : State) (x : ℝ) (f k : ℕ) (w : ℝ) : Prop where
  input : s 0 = x
  fuel : s 1 = f
  one : s 2 = 1
  two : s 3 = 2
  polarity : s 4 = sign x
  shifted : s 5 = |x| + 1
  width : s 6 = w
  index : s 7 = k
  power : s 8 = 2^k
  zero : s 15 = 0

theorem sign_mul (x : ℝ) : sign x * x = |x| := by
  by_cases h : x < 0
  · simp [sign,h,abs_of_neg h]
  · simp [sign,h,abs_of_nonneg (le_of_not_gt h)]

end BlockFlow.Ipm.Nonlinear.Native.Kernel
