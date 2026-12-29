import BlockFlow.Applications.Circuit.Local.Prepared
import BlockFlow.Ipm.Nonlinear.CostTable.ExitTest

/-! # Sparse certificate evaluation with prepared local circuits

Pass the reusable full value-gradient provider directly to the
existing computed exit test. The candidate's positive group
loads suffice for exact evaluation of the original objective
and gradient, and the bound uses the total original gate count. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Spec Gen.Curvature Finset
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Concrete BlockFlow.Ipm.Nonlinear.CostTable

variable {n m J K : Nat} (P : Partition m J K) (N : Network n m) (C : ∀ B,BlockCost P.block B)
    (p : Prepared P.block C)

local notation "I₀" => problem P N C

-- Sketch: The already proved local provider evaluation at the
-- positive candidate loads is exactly the function required by
-- the exit test's single full cost-gradient query.
theorem preparedTest_passes (out : ExitResult I₀) (ε δ : ℝ) (hx : ∀ j,0 < (I₀).load out.flow j) :
    evalExact (testM (I₀).G (I₀).group (I₀).lower (I₀).upper (I₀).coeff out.flow out.price (p.fullM id) ε δ)=true ↔
      Passes (costGrad (I₀).totalCost) ε δ out :=
  testM_passes_at (p.fullM id) out ε δ (p.full_correct P N C _ hx)

-- Sketch: Substitute the same prepared provider's total
-- allowance. This includes all local input-gradient tables.
theorem preparedTest_within (out : ExitResult I₀) (ε δ : ℝ) (hCost : Nat) :
    (testM (I₀).G (I₀).group (I₀).lower (I₀).upper (I₀).coeff out.flow out.price (p.fullM id) ε δ).Within (opFee hCost)
      (7+13*m+(12*J+13*K+26*(∑ B,(C B).circuit.size)+3)) :=
  testM_within _ _ _ _ _ _ _ _ _ _ hCost _ (fun x=>p.full_within id x hCost)

end BlockFlow.Applications.Circuit.Local
