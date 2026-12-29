import BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe.Bounds
import BlockFlow.Ipm.Nonlinear.Oracle.BlockMap
import BlockFlow.Rbcd.BlockSolver.Inexact

namespace BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
open Engine BlockFlow.Spec Gen.Curvature Rbcd Rbcd.BlockSolver
open Rbcd.BlockSolver.Arithmetic Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {k : ℕ}
    (index : Fiber S i ≃ Fin k) (d : Data ℝ k)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)

-- Sketch: evaluate the one call and the gather in basis coordinates.
-- No exactness assumption on the supplied cost routine is needed.
theorem decode_grouped (cost : CostCall ℝ k) (x : Space S i) :
    Inexact.decode (basis S i)
      (gradientM (axisIndex S i) (blockMapM index d cost)
        (S.blockRate r v i) (fun c => rhs S i r v c.val)) x =
    groupedResidual index d (fun z => evalExact (cost z)) r v x := by
  have h : evalExact (gradientM (axisIndex S i) (blockMapM index d cost)
      (S.blockRate r v i) (fun c => rhs S i r v c.val) (coordinates (basis S i) x)) =
      coordinates (basis S i) (groupedResidual index d (fun z => evalExact (cost z)) r v x) := by
    unfold gradientM
    rw [evalExact_bind]
    have he : (fun c : Fiber S i => coordinates (basis S i) x (axisIndex S i (.inr c))) =
        (fun c => x (.inr c)) := funext fun c => basis_at_axis S i x (.inr c)
    rw [he]
    unfold blockMapM
    rw [evalExact_bind,blockM_eval,evalExact_pure,eval_gather]
    funext j
    rw [gradientCellM_eval,basis_coordinates,basis_coordinates]
    rfl
  unfold Inexact.decode
  rw [h]
  exact LinearIsometryEquiv.symm_apply_apply _ _

-- Sketch: the reference callback satisfies FSpec. Apply the existing
-- gradientM_eval to identify the true residual at the same layout.
theorem grouped_reference (C : Vec ℝ k → ℝ) (cost : CostCall ℝ k)
    (hF : FSpec S i (blockMapM index d cost))
    (hcost : ∀ z ∈ posOrthant, evalExact (cost z) = costGrad C z)
    (hb : ∀ j, 0 < d.base j) (x : Space S i) :
    groupedResidual index d (costGrad C) r v x = residual S i r v x := by
  have he := decode_grouped index d r v cost x
  have hd : Inexact.decode (basis S i)
      (gradientM (axisIndex S i) (blockMapM index d cost) (S.blockRate r v i)
        (fun c => rhs S i r v c.val)) x = residual S i r v x := by
    unfold Inexact.decode
    rw [gradientM_eval S i _ hF r v x]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  let q : Vec ℝ k := fun j => x (.inr (index.symm j))
  have hz : movedValues d q ∈ posOrthant := movedValues_pos d q hb
  have hg : blockValue d (costGrad C) q=blockValue d (fun z => evalExact (cost z)) q := by
    unfold blockValue
    dsimp only
    rw [hcost _ hz]
  calc
    _ = groupedResidual index d (fun z => evalExact (cost z)) r v x := by
      unfold groupedResidual
      change WithLp.toLp 2 (fun a => H (x a) + Sum.elim (fun _ => 0)
        (fun c => blockValue d (costGrad C) q (index c) / S.blockRate r v i-rhs S i r v c.val) a) = _
      rw [hg]
    _ = _ := he.symm.trans hd

end BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe
