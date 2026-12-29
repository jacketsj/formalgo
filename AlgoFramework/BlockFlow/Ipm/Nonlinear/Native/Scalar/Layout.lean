import BlockFlow.Ipm.Nonlinear.Native.Kernel.Evaluate
import BlockFlow.Ipm.Nonlinear.Execution.Field.Trace

/-! # Nine scalar requests in a single register layout -/

namespace BlockFlow.Ipm.Nonlinear.Native.Scalar

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer

/-- The left operand (or a literal), precision, right operand and
tag occupy slots 0, 1, 2 and 16. The returned number is in slot 14.
Slots 2–15 can be reused on each invocation. -/
def tag : OpQ ℝ → ℕ
  | .const _ => 0
  | .add _ _ => 1
  | .sub _ _ => 2
  | .mul _ _ => 3
  | .div _ _ => 4
  | .abs _ => 5
  | .le _ _ => 6
  | .H _ => 7
  | .Hinv _ => 8

noncomputable def left : OpQ ℝ → ℝ
  | .const c => c
  | .add a _ => a
  | .sub a _ => a
  | .mul a _ => a
  | .div a _ => a
  | .abs a => a
  | .le a _ => a
  | .H a => a
  | .Hinv a => a

def right : OpQ ℝ → ℝ
  | .const _ => 0
  | .add _ b => b
  | .sub _ b => b
  | .mul _ b => b
  | .div _ b => b
  | .abs _ => 0
  | .le _ b => b
  | .H _ => 0
  | .Hinv _ => 0

noncomputable def value : OpQ ℝ → ℝ
  | .const c => c
  | .add a b => a + b
  | .sub a b => a - b
  | .mul a b => a * b
  | .div a b => a / b
  | .abs a => |a|
  | .le a b => if a ≤ b then 1 else 0
  | .H a => H a
  | .Hinv a => Hinv a

noncomputable def encode : (q : OpQ ℝ) → OpR q → ℝ
  | .const _, z => z.val
  | .add _ _, z => z.val
  | .sub _ _, z => z.val
  | .mul _ _, z => z.val
  | .div _ _, z => z.val
  | .abs _, z => z.val
  | .le _ _, z => if z.val then 1 else 0
  | .H _, z => z.val
  | .Hinv _, z => z.val

theorem encode_eq (q : OpQ ℝ) (z : OpR q) : encode q z = value q := by
  cases q <;> rcases z with ⟨_,rfl⟩ <;> simp [encode,value]

structure Input (t : Memory) (r f : ℕ) (q : OpQ ℝ) : Prop where
  arg : t.read r = left q
  fuel : t.read (r+1) = f
  rhs : t.read (r+2) = right q
  kind : t.read (r+16) = tag q

def scratch (r i : ℕ) := r+2 ≤ i ∧ i < r+16

end BlockFlow.Ipm.Nonlinear.Native.Scalar
