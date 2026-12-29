import BlockFlow.Ipm.Driver.GridExitSize
import BlockFlow.Ipm.Driver.ExitPerturb
import BlockFlow.Ipm.Driver.ForestGrid
import BlockFlow.Ipm.Driver.LinearProblem

/-!
# L6: the rounded exactly balanced exit

Paper §8. The grid provider supplies common-denominator numerators
of the blended flow, anchored vertex prices, exact shifted demands
and exact lower bounds. The first two vectors need only satisfy
the absolute rounding tolerance. The latter two are represented
exactly. The selected maximum spanning forest supplies the exact
integer residual-demand repair. All such choices preserve the
original margin and yield a gap at most ν/τ+δ/16.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Start BlockFlow.Ipm.Exit
open BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

/-- The exact input grid and the two approximated numerator vectors.
An implementation may compute blendNum by rounded division and
priceNum by rounded anchored-price evaluation. The shifted demands
and lower bounds use the same exact denominator. -/
structure GridExitInput (s : IpmState I) (R : ℝ) (root : Fin I.n) where
  denom : ℕ
  denom_pos : 0 < denom
  blendNum : Fin I.m → ℤ
  demandNum : Fin I.n → ℤ
  lowerNum : Fin I.m → ℤ
  priceNum : Fin I.n → ℤ
  demand_eq : ∀ v, (demandNum v : ℝ) / denom = I.shiftedDemand v
  lower_eq : ∀ e, (lowerNum e : ℝ) / denom = I.lower e
  blend_error : ∀ e, |(blendNum e : ℝ) / denom - blend s.X e| ≤ exitGridError R
  price_error : ∀ v, |(priceNum v : ℝ) / denom -
    (vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root)| ≤ exitGridError R

/-- Balanced integer numerator including the exact lower-bound shift. -/
noncomputable def GridExitInput.flowNum {s : IpmState I} {R : ℝ} {root : Fin I.n}
    (input : GridExitInput s R root) (F : Finset (Fin I.m)) : Fin I.m → ℤ :=
  fun e => repairNumerator I.G F input.blendNum input.demandNum e + input.lowerNum e

/-- The actual rounded exit result, represented on the common input grid. -/
noncomputable def GridExitInput.result {s : IpmState I} {R : ℝ} {root : Fin I.n}
    (input : GridExitInput s R root) (F : Finset (Fin I.m)) : ExitResult I :=
  ⟨fun e => (input.flowNum F e : ℝ) / input.denom,
    fun v => (input.priceNum v : ℝ) / input.denom⟩

/-- Every admissible rounded grid exit on a maximum spanning forest
satisfies the original exit contract, retains its margin, and has
a tighter gap allowing outward certificate rounding. -/
-- Sketch: Compare with the exact blend repair on the same forest.
-- Its sharper center bound gives the unrounded gap δ/32 and a
-- larger margin. The rounded repair has common-denominator
-- numerators and flow error ≤(m+1)η. Apply the separate margin
-- and certificate perturbation estimates, each with its reserved room.
theorem LinearProblem.grid_exit_correct (d : LinearProblem I)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m))
    (hF : MaxSpanningForest I.G (fun e => min (I.flowOf s.X e) (I.slackOf s.X e)) F) :
    let next := input.result F
    ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
        I.nu / s.st.tau + d.δ / 16 := by
  let fbar := blend s.X
  let g : Fin I.m → ℝ := fun e => (input.blendNum e : ℝ) / input.denom
  let next := input.result F
  have hτ := hs.ipm.1.tau_pos
  have hΓ := final_accuracy d.bounds hs
  have hξ := chosen_precision_bounds d.data
  have hsc := grid_exit_scale_bounds d.data
  have hc : ∀ i, s.st.c i = 0 := by rw [hs.stage_eq]; exact fun _ => rfl
  obtain ⟨⟨Xs, hXs⟩, hprice⟩ := center_facts hs.ipm
  obtain ⟨ys, hys⟩ := hprice _ hXs
  have hXslow : ∀ i, 1 / gridExitScale d.R ≤ Xs i := by
    have hXs' := hXs
    rw [hs.stage_eq] at hXs'
    exact chosen_center_grid_lower d.feasible d.curvature d.edges d.data (.objective k)
      hs.valid hXs'
  have hprec := chosen_grid_gap_precision d.feasible d.curvature d.delta_pos d.data
    (.objective k) hs.valid
  rw [← hs.stage_eq] at hprec
  have hprec' : 10000 * (I.m : ℝ) ^ 3 * gridExitScale d.R ^ 3 * precision d.R ≤
      (d.δ / 4) * s.st.tau / 8 := by linarith only [hprec]
  obtain ⟨x, hx⟩ := exit_route_exists hXs.1 F hF
  let out : ExitResult I := ⟨fun e => fbar e + x e + I.lower e, vertexPrices I s.y s.st.tau⟩
  have hexact := exit_gap d.curvature d.w d.linear (δ := d.δ / 4) d.edges s hs.ipm hΓ hτ hc
    hξ.1.le hξ.2 (div_pos d.delta_pos (by norm_num)) hsc.1 hXs hys
    hsc.2.1 hsc.2.2 hXslow hprec' F hF x hx
  change I.Feasible out.flow ∧ I.objective out.flow -
    certificateValue I (fun _ => d.w) out.flow out.price ≤ I.nu / s.st.tau + (d.δ / 4) / 8 at hexact
  rw [← show costGrad I.totalCost = fun _ => d.w from funext d.linear] at hexact
  have hξ10 : precision d.R ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [d.edges]))
  have hclose := close_of_J d.curvature s.st hτ hXs.2.1 hs.ipm.2.1 hξ.1.le hξ10
    ((hs.ipm.2.2.2.2.2.2 Xs hXs).trans hΓ)
  have hbalmargin := exit_balance_margin hXs.1 hXs.2.1 hs.ipm.2.1
    hξ.1.le hξ.2 hclose F hF x hx
  have hmargin : Margin (1 / (2 * gridExitScale d.R)) out := by
    intro e
    have hb := hbalmargin e
    have hlo : 1 / gridExitScale d.R ≤ I.flowOf Xs e := hXslow (.inl e)
    have hhi : 1 / gridExitScale d.R ≤ I.slackOf Xs e := hXslow (.inr (.inl e))
    unfold BlockInstance.cap at hb
    change I.lower e + 1 / (2 * gridExitScale d.R) ≤ fbar e + x e + I.lower e ∧
      fbar e + x e + I.lower e ≤ I.upper e - 1 / (2 * gridExitScale d.R)
    rw [show 1 / (2 * gridExitScale d.R) = (1 / gridExitScale d.R) / 2 by ring]
    exact ⟨by linarith only [hlo, hb.1], by linarith only [hhi, hb.2]⟩
  obtain ⟨y, hy⟩ := repair_exists_perturbed I.G hF.1 hF.2.1 (g := g) hx
  have hyNum : Routes I.G F (fun v => (input.demandNum v : ℝ) / input.denom -
      I.G.inflow (fun e => (input.blendNum e : ℝ) / input.denom) v) y := by
    simp_rw [input.demand_eq]
    exact hy
  have hgrid : ∀ e, next.flow e = g e + y e + I.lower e := by
    intro e
    change ((repairNumerator I.G F input.blendNum input.demandNum e + input.lowerNum e : ℤ) : ℝ) /
      input.denom = _
    push_cast
    rw [add_div, repairNumerator_eq I.G hF.1 input.blendNum input.demandNum _ hyNum e,
      input.lower_eq]
  have heta : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
  have hpert := repair_perturbation I.G hF.1 hx hy heta input.blend_error
  have hflowError : ∀ e, |next.flow e - out.flow e| ≤ ((I.m : ℝ) + 1) * exitGridError d.R := by
    intro e
    rw [hgrid e]
    change |g e + y e + I.lower e - (fbar e + x e + I.lower e)| ≤ _
    rw [show g e + y e + I.lower e - (fbar e + x e + I.lower e) =
      (g e + y e) - (fbar e + x e) by ring]
    exact hpert e
  have hmargNext : Margin (exitMargin d.R) next := by
    intro e
    have hroom := grid_exit_margin_room d.data
    have herr := abs_le.mp (hflowError e)
    have hmarg := hmargin e
    exact ⟨by linarith only [herr.1, hroom, hmarg.1],
      by linarith only [herr.2, hroom, hmarg.2]⟩
  have hθ : 0 < exitMargin d.R := by
    unfold exitMargin exitScale dyadicScale
    positivity
  have hstrict : I.StrictlyFeasible next.flow := by
    refine ⟨fun e => ?_, ?_⟩
    · have hh := hmargNext e
      constructor <;> linarith [hh.1, hh.2]
    · intro v
      have hfun : next.flow = g + y + I.lower := funext hgrid
      rw [hfun, I.G.inflow_add, congr_fun (repaired_inflow I.G hy) v]
      unfold BlockInstance.shiftedDemand
      ring
  have hfeas : I.Feasible next.flow := ⟨fun e => ⟨(hstrict.1 e).1.le, (hstrict.1 e).2.le⟩,
    hstrict.2⟩
  have hload : ∀ j, 0 < I.load next.flow j := fun j => liftStart_pos hstrict (.inr (.inr j))
  have hgrad := active_reducedGradient_bound d.feasible d.curvature d.w d.linear d.edges
    d.eps_pos d.data hs out.flow
  have hB := d.data.mono (le_dyadicScale d.R)
  have hgapNew := linear_gap_perturb d.w d.linear out next root hB.cap_le hgrad hfeas.1
    hflowError input.price_error
  have hgapRoom := grid_exit_gap_room d.delta_pos d.data
  have htight : I.objective next.flow - certificateValue I (costGrad I.totalCost)
      next.flow next.price ≤ I.nu / s.st.tau + d.δ / 16 := by
    linarith only [hgapNew, hgapRoom, hexact.2]
  exact ⟨⟨hfeas, subgradient_at_positive hs.ipm.1.grad hload,
    htight.trans (by linarith [d.delta_pos])⟩, hmargNext, htight⟩

end BlockFlow.Ipm.Driver
