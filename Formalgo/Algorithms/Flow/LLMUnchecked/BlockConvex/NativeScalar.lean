import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Statement
import BlockFlow.Ipm.Nonlinear.Native.Scalar.Calls

set_option linter.all false

/-! # Real RAM cost of the scalar calls in the block solver

One fixed program serves all nine operations. The caller places
the operands, operation number and precision into registers. The
instruction count includes dispatch, regularizer searches and the
arithmetic itself. It excludes the caller's work to set up each
request, access arrays and execute its own control flow. -/

namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Engine BlockFlow.Spec Ipm.Nonlinear Adaptive
open Execution.Regularizer Native.Scalar

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

noncomputable def precision (h : Valid I f₀ L ε δ) (a : ℕ) :=
  if hm : 1 ≤ I.m then publicFuel (h.problem hm) a else 0

private theorem return_map {A B : Type} {n f b : ℕ} {p : Execution.Code A}
    (g : A → B) (hs : Execution.Field.Safe (Supported f) p) (hw : p.Within (opFee 1) n)
    (hb : n * fee f ≤ b) :
    Serves f (do let x ← p; pure (g x)) (3 * b) :=
  serves (hs.bind (Execution.Field.Safe.pure _))
    (hw.bind (m := 0) (fun _ => Method.within_pure _ _)) (Nat.mul_le_mul_left 3 hb)

/-- All scalar calls combined, on every tape including rejection. -/
theorem nativeScalarCalls (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}
        (h : Valid I f₀ L ε δ) (c : Costs I) (T : ℕ) (_ : ∀ u, c.Priced u T),
      ∀ bits : List Bool, bits.length = bitBudget h a →
        Serves (precision h a) (program h a c bits) (3 * allowance C p I f₀ L ε δ T) := by
  obtain ⟨C,hC,p,hp⟩ := totalFee_le a
  refine ⟨C,hC,p,?_⟩
  intro I f₀ L ε δ h c T hc bits hb
  by_cases hm : 1 ≤ I.m
  · rw [precision,dif_pos hm,program,dif_pos hm]
    let d := h.problem hm
    have hl : (bits.map Bool.toNat).length = Tape.Installed.installedBudget a d := by
      rw [List.length_map,hb]
      exact dif_pos hm
    have hs := Execution.Field.solve_safe d a (joinedCosts f₀ c) (T := T) hc I.n
      (inputScale h hm c) (bits.map Bool.toNat)
    have hw := Execution.Field.solve_unit d a (joinedCosts f₀ c) (T := T) hc I.n
      (inputScale h hm c) (bits.map Bool.toNat)
    rw [hl] at hw
    exact return_map (fun z => (z.1.map (I.restore f₀),z.2)) hs hw (Nat.le_floor (hp d T))
  · rw [program,dif_neg hm]
    exact True.intro

end Formalgo.Algorithms.BlockConvexFlow
