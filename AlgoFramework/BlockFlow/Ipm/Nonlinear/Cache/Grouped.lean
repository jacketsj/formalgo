import BlockFlow.Ipm.Nonlinear.Cache.Guarded
import BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe.Callback

/-! # Guarded cache response for an approximate grouped gradient -/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic BlockSolver.Inexact Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L a b : ℝ}

open BlockFlow.Gen.Curvature Oracle.ScaledProbe

-- Sketch: grouped_reference identifies the exact callback and decode_grouped
-- exposes the supplied approximate one. Apply grouped_error and responseM_guarded.
theorem grouped_response {k : ℕ} (index : Fiber S i ≃ Fin k)
    (data : Oracle.Data ℝ k) (C : Vec ℝ k → ℝ) (exactCost cost : Oracle.CostCall ℝ k)
    (hF : FSpec S i (Oracle.blockMapM index data exactCost))
    (hexact : ∀ z ∈ posOrthant, evalExact (exactCost z) = costGrad C z)
    {L₀ G A P T D η : ℝ} (hload : data.loads = true) (hc : CurvatureBound L₀ C)
    (hh : 0 < data.h) (hα : 0 < data.alpha) (hτ : 0 ≤ data.tau)
    (hrate : 0 < S.blockRate r v i) (hη : 0 ≤ η)
    (hbase : ∀ j, 0 < data.base j) (hG : data.tau*C data.base ≤ G)
    (hlo : ∀ c : Fiber S i, S.lo c.val = -1/data.h)
    (hA : ∀ j, |data.base j * data.linear j| ≤ A)
    (hP : ∀ j, |data.base j * data.price j| ≤ P)
    (hT : ∀ j, |data.mult j| ≤ T)
    (hD : ∀ c : Fiber S i, |BlockSolver.rhs S i r v c.val| ≤ D)
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → Inside ρ x →
      let z := Oracle.movedValues data (fun j => x (.inr (index.symm j)))
      ∀ j, |evalExact (cost z) j - costGrad C z j| * z j ≤ η * C z)
    (habs : k*absFee data (S.blockRate r v i) R ρ G A P T (R+D) η ≤ a)
    (hrel : k*relFee data R ρ η ≤ b)
    {d : Data ℝ S.N S.p S.q} {st : State ℝ S.N S.p S.q}
    (hd : d.Rep S) (hst : st.Rep S r v)
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3)) :
    let B := bits S i R (ω/3) ρ L + 1
    ∃ w', evalExact (responseM (d.guarded ρ) st (axisIndex S i)
      (Oracle.blockMapM index data cost) R (ω/2) B (B+B)) =
        some (st,w') ∧ S.IsApproxBlockResponse r v i ω w' ∧ ∀ c, |w' c| ≤ R := by
  refine responseM_guarded hd hst (Oracle.blockMapM index data cost) hr hw h hR hω
    hsize hrb ha hb hsmall hretain ?_
  intro x hx hdom
  have hρ : 0 < ρ := by linarith [h.radius_pos]
  have href := grouped_reference index data r v C exactCost hF hexact hbase x
  rw [decode_grouped]
  have he := grouped_error index data C (fun z => evalExact (cost z)) r v x
    L₀ R ρ G A P T D η hload hc hh hα hτ hrate hρ hR.le hη hbase hG hx hdom
    hlo hA hP hT hD href (herr x hx hdom)
  exact he.trans (add_le_add habs (mul_le_mul_of_nonneg_right hrel (norm_nonneg _)))

end BlockFlow.Ipm.Nonlinear.Cache
