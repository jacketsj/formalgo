import BlockFlow.Rbcd.BlockSolver.Inexact.Service
import BlockFlow.Ipm.Nonlinear.Cache.Service

/-! # Reusing the sparse cached response with pre-shifted lower bounds -/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L a b : ℝ}

/-- Only the thresholds used by the separator change. The ordinary
responseM_within bound still applies to this input with identical rows. -/
def Data.guarded {N p q : ℕ} (d : Data ℝ N p q) (ρ : ℝ) :=
  {d with lo := fun c => d.lo c + ρ}

-- Sketch: the context does not read the separator thresholds. Reuse
-- contextM_spec, service_guarded and responseVector_eq.
theorem responseM_guarded
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q}
    (hd : d.Rep S) (hst : st.Rep S r v) (FCall : BlockCall S i ℝ)
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3))
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → Inside ρ x →
      ‖Inexact.decode (basis S i) (gradientM (axisIndex S i) FCall (S.blockRate r v i)
        (fun c => BlockSolver.rhs S i r v c.val)) x - residual S i r v x‖ ≤ a + b*‖residual S i r v x‖) :
    let B := bits S i R (ω/3) ρ L + 1
    ∃ w', evalExact (responseM (d.guarded ρ) st (axisIndex S i) FCall R (ω/2) B (B+B)) =
        some (st,w') ∧ S.IsApproxBlockResponse r v i ω w' ∧ ∀ c, |w' c| ≤ R := by
  let axis := axisIndex S i
  have hctx : contextM (d.guarded ρ) st axis = contextM d st axis := rfl
  obtain ⟨hs,hRate,hRhs⟩ := contextM_spec hd hst axis
  have hlo : (fun c : Fiber S i => (d.guarded ρ).lo c.val) =
      (fun c => S.lo c.val + ρ) := by
    funext c
    change d.lo c.val + ρ = S.lo c.val + ρ
    rw [hd.lo]
  have hRhs' : (fun c : Fiber S i => (evalExact (contextM d st axis)).2.2 (axis (.inr c))) =
      (fun c => BlockSolver.rhs S i r v c.val) := funext hRhs
  obtain ⟨x,hx,happ,hbound⟩ := service_guarded FCall hr hw h hR hω hsize hrb ha hb hsmall hretain herr
  refine ⟨put S i r x,?_,happ,hbound⟩
  change evalExact (responseM (d.guarded ρ) st axis FCall R (ω/2) _ _) = _
  simp only [responseM,evalExact_bind,hctx,hlo,hRate,hRhs',hs,hst.r_eq,evalExact_pure]
  change (evalExact (serviceM (axisIndex S i) (fun c => S.lo c.val + ρ) FCall
    (S.blockRate r v i) (fun c => BlockSolver.rhs S i r v c.val) R (ω/2) _ _)).1.map _ = _
  rw [hx]
  simp only [Option.map_some,axis,responseVector_eq]

end BlockFlow.Ipm.Nonlinear.Cache
