import BlockFlow.Rbcd.BlockSolver.Inexact.Guarded
import BlockFlow.Rbcd.BlockSolver.Inexact.Domain
import BlockFlow.Rbcd.BlockSolver.Arithmetic.Service

namespace BlockFlow.Rbcd.BlockSolver.Inexact
open Engine BlockFlow.Spec Arithmetic Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L a b : ℝ}

/-- Run the standard arithmetic service with shifted lower bounds.
The mixed error guarantee is needed only on the guarded probes. -/
-- Sketch: use domain_guarded and solve_guarded. The service starts
-- at zero and calls exactly this gradient callback.
theorem service_guarded (FCall : BlockCall S i ℝ)
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3))
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → Inside ρ x →
      ‖decode (basis S i) (gradientM (axisIndex S i) FCall (S.blockRate r v i)
        (fun c => rhs S i r v c.val)) x - residual S i r v x‖ ≤ a + b*‖residual S i r v x‖) :
    let B := bits S i R (ω/3) ρ L + 1
    ∃ x, (evalExact (serviceM (axisIndex S i) (fun c => S.lo c.val + ρ)
      FCall (S.blockRate r v i) (fun c => rhs S i r v c.val) R (ω/2) B (B+B))).1 =
        some (coordinates (basis S i) x) ∧ S.IsApproxBlockResponse r v i ω (put S i r x) ∧
        ∀ c, |put S i r x c| ≤ R := by
  let test := domainM (axisIndex S i) (fun c => S.lo c.val + ρ)
  let grad := gradientM (axisIndex S i) FCall (S.blockRate r v i)
    (fun c => rhs S i r v c.val)
  obtain ⟨x,hx,happ,hbound⟩ := solve_guarded (basis S i) test grad hr hw h hR hω
    hsize hrb (domain_guarded S i ρ) ha hb hsmall hretain herr
  refine ⟨x,?_,happ,hbound⟩
  have hz : coordinates (basis S i) (0:Space S i) = (fun _ => 0) := by
    funext j
    rw [basis_coordinates]
    rfl
  unfold serviceM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  rw [hz] at hx
  exact hx

end BlockFlow.Rbcd.BlockSolver.Inexact
