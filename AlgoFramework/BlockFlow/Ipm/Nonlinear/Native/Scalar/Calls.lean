import BlockFlow.Ipm.Nonlinear.Native.Scalar.Service

/-! # Pay for the physical execution of every scalar call -/

namespace BlockFlow.Ipm.Nonlinear.Native.Scalar

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer

variable {A : Type}

/-- Each invocation may take place at a fresh offset with arbitrary
surrounding memory. The caller supplies the operation and operands,
including literal constants. The budget covers native dispatch and
evaluation. Preparing the input cells and running the caller's
continuation are separate obligations. -/
def Serves (f : ℕ) : Execution.Code A → ℕ → Prop
  | .done _, _ => True
  | .call q k, b =>
    ∀ (r : ℕ) (t : Memory), Input t r f q →
      ∃ u n, n ≤ b ∧ (service r).Runs sem t u n ∧
        PreservesOutside t u (scratch r) ∧
        ∃ z : OpR q, u.read (r+14) = encode q z ∧ Serves f (k z) (b-n)

-- Sketch: split the original unit fee from the budget. Each
-- continuation is funded after paying the actual native run time.
theorem serves {f n b : ℕ} {p : Execution.Code A}
    (hs : Execution.Field.Safe (Supported f) p) (hw : p.Within (opFee 1) n)
    (hb : 3 * (n * fee f) ≤ b) : Serves f p b := by
  induction p generalizing n b with
  | done => trivial
  | call q k ih =>
    obtain ⟨hn,hk⟩ := Execution.Field.split_bill hw
    have he : opFee 1 q = 1 := by cases q <;> rfl
    rw [he] at hn hk
    intro r t ht
    obtain ⟨u,j,hj,hu,hv,hframe⟩ := runs hs.1 ht
    have hf : 18 ≤ fee f := by unfold fee positiveFee; nlinarith
    have hb' : 3 * ((n-1) * fee f) + j ≤ b := by
      rw [Nat.sub_mul,one_mul]
      have hm : fee f ≤ n * fee f := Nat.le_mul_of_pos_left _ hn
      omega
    have hz : Nonempty (OpR q) := by cases q <;> exact ⟨⟨_,rfl⟩⟩
    obtain ⟨z⟩ := hz
    exact ⟨u,j,by omega,hu,hframe,z,hv.trans (encode_eq q z).symm,
      ih z (hs.2 z) (hk z) (by omega)⟩

end BlockFlow.Ipm.Nonlinear.Native.Scalar
