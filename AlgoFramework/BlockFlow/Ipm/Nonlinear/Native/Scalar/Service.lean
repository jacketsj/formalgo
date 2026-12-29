import BlockFlow.Ipm.Nonlinear.Native.Scalar.Branches
import Engine.NativeRealProgram.Dispatch

/-! # One native program with a runtime operation tag -/

namespace BlockFlow.Ipm.Nonlinear.Native.Scalar

open Engine NativeReal NativeReal.RegisterProgram NativeReal.LocalCode Spec
open Execution.Regularizer

def table (r : ℕ) : List Dispatch.Branch :=
  [(0,body 0 r),
   (1,body 1 r),
   (2,body 2 r),
   (3,body 3 r),
   (4,body 4 r),
   (5,body 5 r),
   (6,body 6 r),
   (7,body 7 r),
   (8,body 8 r)]

def service (r : ℕ) : NativeReal.Code :=
  Dispatch.code (r+16) (r+15) (table r)

theorem lookup (r : ℕ) (q : OpQ ℝ) :
    Dispatch.lookup (tag q) (table r) = some (body (tag q) r) := by
  cases q <;> rfl

variable {r f : ℕ} {q : OpQ ℝ} {t : Memory}

-- Sketch: only slot 15 is modified during dispatch. The selected
-- branch preserves both the input and fuel. All other writes lie in
-- the scratch interval independent of the branch and precision.
theorem runs (h : Supported f q) (hi : Input t r f q) :
    ∃ u k, k ≤ 18 + 2 * fee f ∧ (service r).Runs sem t u k ∧
      u.read (r+14) = value q ∧ PreservesOutside t u (scratch r) := by
  obtain ⟨v,n,hn,hv,cont⟩ := Dispatch.route (r+16) (r+15) _ _ _ t
    (by omega) hi.kind (lookup r q)
  let s : Kernel.State := fun j => v.read (r+j.val)
  have h0 : s 0 = left q := (hv r (by omega)).trans hi.arg
  have h1 : s 1 = f := (hv (r+1) (by omega)).trans hi.fuel
  have h2 : s 2 = right q := (hv (r+2) (by omega)).trans hi.rhs
  obtain ⟨w,hw,hx,hf,ho⟩ := branch_runs q h s h0 h1 h2
  obtain ⟨u,hu,rep,frame⟩ := hw r v (fun _ => rfl)
  refine ⟨u,n+charge f (tag q),?_,cont hu,(rep (14 : Fin 16)).trans ho,?_⟩
  · exact Nat.add_le_add hn (charge_le f q)
  intro i hi'
  by_cases he : i = r
  · subst i
    exact (rep (0 : Fin 16)).trans (hx.trans hi.arg.symm)
  by_cases he' : i = r+1
  · subst i
    exact (rep (1 : Fin 16)).trans (hf.trans hi.fuel.symm)
  unfold scratch at hi'
  apply (frame i ?_).trans (hv i (by omega))
  change ¬ (r ≤ i ∧ i < r + 16)
  omega

end BlockFlow.Ipm.Nonlinear.Native.Scalar
