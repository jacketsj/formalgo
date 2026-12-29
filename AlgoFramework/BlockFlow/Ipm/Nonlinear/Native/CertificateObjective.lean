import BlockFlow.Ipm.Nonlinear.Native.CertificateRun
import BlockFlow.Ipm.Nonlinear.Native.Objective

/-! # Reuse the native objective service's gradient bank in place

The gradient coordinates follow the inputs, forward values and
adjoints in the circuit bank. The certificate scan's gradient base
pointer addresses that existing subarray directly.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Certificate

open Engine NativeReal
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J)

/-- First cell of the shared circuit's gradient array. -/
def gradientBase (objectiveBase : ℕ) : ℕ := objectiveBase+I.J+2*c.size

theorem gradientCell_eq (objectiveBase : ℕ) (j : Fin I.J) :
    Objective.gradientCell I c objectiveBase j = gradientBase I c objectiveBase+j.val := by
  change objectiveBase+(I.J+2*c.size+j.val) = objectiveBase+I.J+2*c.size+j.val
  omega

/-- A read-only gradient column from the existing native objective
result. No copy or materialization of the gradient is involved. -/
theorem gradientColumn (r base objectiveBase : ℕ) (t : Memory) (g : Fin I.J → ℝ)
    (hptr : t.read (r+10) = gradientBase I c objectiveBase)
    (hreg : ¬(plan r).writeSet (output base) (r+10))
    (hsep : ∀ j, ¬(plan r).writeSet (output base) (Objective.gradientCell I c objectiveBase j))
    (hg : ∀ j, t.read (Objective.gradientCell I c objectiveBase j) = g j) :
    Column (plan r) (output base) t (r+10) g := by
  refine ⟨hreg,gradientBase I c objectiveBase,hptr,fun j => ?_⟩
  rw [← gradientCell_eq I c objectiveBase j]
  exact ⟨hsep j,hg j⟩

end BlockFlow.Ipm.Nonlinear.Native.Certificate
