import BlockFlow.Rbcd.BlockSolver.Inexact.Margin
import BlockFlow.Rbcd.BlockSolver.Arithmetic.DomainExact

namespace BlockFlow.Rbcd.BlockSolver.Inexact
open Engine BlockFlow.Spec Arithmetic Ellipsoid.Solver.Dense

-- Sketch: shifting each lower threshold by ρ selects exactly the
-- same violated coordinate as translating the query by -ρ.
theorem domain_guarded (S : SaddleSystem) (i : Fin S.q) (ρ : ℝ) (x : Space S i) :
    evalExact (domainM (axisIndex S i) (fun c => S.lo c.val + ρ)
      (coordinates (basis S i) x)) =
      (guarded ρ x).map (coordinates (basis S i)) := by
  let y : Space S i := x - WithLp.toLp 2 (fun _ => ρ)
  have hscan (js : List (Fin (dim S i))) :
      evalExact (scanM (axisIndex S i) (fun c => S.lo c.val + ρ)
        (coordinates (basis S i) x) js) =
      evalExact (scanM (axisIndex S i) (fun c => S.lo c.val)
        (coordinates (basis S i) y) js) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [scanM,scanM,evalExact_bind,evalExact_bind,ih]
      cases he : (axisIndex S i).symm j with
      | inl a => rfl
      | inr c =>
        simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
        have hc : coordinates (basis S i) x j ≤ S.lo c.val + ρ ↔
            coordinates (basis S i) y j ≤ S.lo c.val := by
          rw [basis_coordinates,basis_coordinates,he]
          change x (.inr c) ≤ S.lo c.val + ρ ↔ x (.inr c) - ρ ≤ S.lo c.val
          constructor <;> intro h <;> linarith
        by_cases h : coordinates (basis S i) x j ≤ S.lo c.val + ρ
        · simp [h,hc.mp h]
        · simp [h,hc.not.mp h]
  calc
    _ = evalExact (domainM (axisIndex S i) (fun c => S.lo c.val)
        (coordinates (basis S i) y)) := by
      unfold domainM
      rw [evalExact_bind,evalExact_bind,hscan]
    _ = _ := domainM_eval S i y

end BlockFlow.Rbcd.BlockSolver.Inexact
