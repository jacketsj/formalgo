import BlockFlow.Ipm.Driver.GridExit
import BlockFlow.Ipm.Driver.SpanningExitSize
import BlockFlow.Ipm.Driver.AnyForestPerturb

/-!
# L6: rounded linear exit on an arbitrary spanning forest

At the chosen near-center precision, absolute rather than
relative error is sufficient. For the proof only, compare
the actual rounded repair on any spanning forest with an
unrounded repair on a maximum spanning forest. Both are
uniformly close to the same balanced center. The actual
algorithm can therefore discover any spanning forest by a
single incidence traversal and avoid sorting scalar weights.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRouting
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Start BlockFlow.Ipm.Exit
open BlockFlow.Ipm.CenterGap BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

/-- The actual rounded grid exit on any spanning forest
satisfies the same strict margin and certificate gap as the
maximum-spanning-forest variant. -/
-- Sketch: The hypothetical unrounded maximum-weight repair
-- has gap at most ν/τ+δ/32 and margin 1/(2B¹⁶). Absolute
-- near-center closeness and the unweighted forest perturbation
-- theorem bound the difference of that repair and the actual
-- rounded repair by spanningExitError. The reserved margin
-- and certificate budgets absorb this difference.
theorem LinearProblem.spanning_grid_exit_correct (d : LinearProblem I)
    {k : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε (.objective k) 0 s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m)) (hF : IsForest I.G F) (hspan : Spans I.G F) :
    let next := input.result F
    ExitOK (costGrad I.totalCost) d.δ s.st.tau next ∧ Margin (exitMargin d.R) next ∧
      I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
        I.nu / s.st.tau + d.δ / 16 := by
  let B := dyadicScale d.R
  let ξ := precision d.R
  let fbar := blend s.X
  let g : Fin I.m → ℝ := fun e => (input.blendNum e : ℝ) / input.denom
  let next := input.result F
  have hτ := hs.ipm.1.tau_pos
  have hΓ := final_accuracy d.bounds hs
  have hξ := chosen_precision_bounds d.data
  have hsc := grid_exit_scale_bounds d.data
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hc : ∀ i, s.st.c i = 0 := by rw [hs.stage_eq]; exact fun _ => rfl
  obtain ⟨⟨Xs, hXs⟩, hprice⟩ := center_facts hs.ipm
  obtain ⟨ys, hys⟩ := hprice _ hXs
  let fs := I.flowOf Xs
  have hfsbal : I.G.inflow fs = I.shiftedDemand := by
    funext v
    simpa [fs, BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf] using hXs.1 (.inl v)
  have hXslow : ∀ i, 1 / gridExitScale d.R ≤ Xs i := by
    have hXs' := hXs
    rw [hs.stage_eq] at hXs'
    exact chosen_center_grid_lower d.feasible d.curvature d.edges d.data (.objective k)
      hs.valid hXs'
  have hprec := chosen_grid_gap_precision d.feasible d.curvature d.delta_pos d.data
    (.objective k) hs.valid
  rw [← hs.stage_eq] at hprec
  have hprec' : 10000 * (I.m : ℝ) ^ 3 * gridExitScale d.R ^ 3 * ξ ≤
      (d.δ / 4) * s.st.tau / 8 := by
    change 10000 * (I.m : ℝ) ^ 3 * gridExitScale d.R ^ 3 * ξ ≤
      d.δ * s.st.tau / 32 at hprec
    linarith only [hprec]
  obtain ⟨F0, hF0⟩ := exists_maxSpanningForest I.G
    (fun e => min (I.flowOf s.X e) (I.slackOf s.X e))
  obtain ⟨x, hx⟩ := exit_route_exists hXs.1 F0 hF0
  let out : ExitResult I := ⟨fun e => fbar e + x e + I.lower e, vertexPrices I s.y s.st.tau⟩
  have hexact := exit_gap d.curvature d.w d.linear (δ := d.δ / 4) d.edges s hs.ipm hΓ hτ hc
    hξ.1.le hξ.2 (div_pos d.delta_pos (by norm_num)) hsc.1 hXs hys
    hsc.2.1 hsc.2.2 hXslow hprec' F0 hF0 x hx
  change I.Feasible out.flow ∧ I.objective out.flow -
    certificateValue I (fun _ => d.w) out.flow out.price ≤ I.nu / s.st.tau + (d.δ / 4) / 8 at hexact
  rw [← show costGrad I.totalCost = fun _ => d.w from funext d.linear] at hexact
  have hξ10 : ξ ≤ 1 / 10 := hξ.2.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [d.edges]))
  have hclose := close_of_J d.curvature s.st hτ hXs.2.1 hs.ipm.2.1 hξ.1.le hξ10
    ((hs.ipm.2.2.2.2.2.2 Xs hXs).trans hΓ)
  have hbalmargin := exit_balance_margin hXs.1 hXs.2.1 hs.ipm.2.1
    hξ.1.le hξ.2 hclose F0 hF0 x hx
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
  obtain ⟨y, hy⟩ := repair_exists_of_balanced I.G hF hspan hfsbal g
  have hyNum : Routes I.G F (fun v => (input.demandNum v : ℝ) / input.denom -
      I.G.inflow (fun e => (input.blendNum e : ℝ) / input.denom) v) y := by
    simp_rw [input.demand_eq]
    exact hy
  have hgrid : ∀ e, next.flow e = g e + y e + I.lower e := by
    intro e
    change ((repairNumerator I.G F input.blendNum input.demandNum e + input.lowerNum e : ℤ) : ℝ) /
      input.denom = _
    push_cast
    rw [add_div, repairNumerator_eq I.G hF input.blendNum input.demandNum _ hyNum e,
      input.lower_eq]
  have hξ0 : 0 ≤ ξ := hξ.1.le
  have heta : 0 ≤ exitGridError d.R := by unfold exitGridError; positivity
  have hblend : ∀ e, |fbar e - fs e| ≤ 12 * B * ξ :=
    blend_center_abs_bound hXs.1 hXs.2.1 hs.ipm.2.1 hξ0 hξ10 hclose hB.cap_le
  have hgclose (e : Fin I.m) : |g e - fs e| ≤ 12 * B * ξ + exitGridError d.R := by
    calc
      _ = |(g e - fbar e) + (fbar e - fs e)| := by congr 1; ring
      _ ≤ |g e - fbar e| + |fbar e - fs e| := abs_add_le _ _
      _ ≤ 12 * B * ξ + exitGridError d.R := by
        have hh := input.blend_error e
        change |g e - fbar e| ≤ exitGridError d.R at hh
        linarith [hblend e]
  have hdist0 := repair_close_balanced I.G hF0.1 hfsbal hx (by positivity) hblend
  have hdist1 := repair_close_balanced I.G hF hfsbal hy (by positivity) hgclose
  have hflowError : ∀ e, |next.flow e - out.flow e| ≤ spanningExitError I d.R := by
    intro e
    rw [hgrid]
    change |g e + y e + I.lower e - (fbar e + x e + I.lower e)| ≤ _
    calc
      _ = |(g e + y e - fs e) - (fbar e + x e - fs e)| := by congr 1; ring
      _ ≤ |g e + y e - fs e| + |fbar e + x e - fs e| := abs_sub _ _
      _ ≤ ((I.m : ℝ) + 1) * (12 * B * ξ + exitGridError d.R) +
          ((I.m : ℝ) + 1) * (12 * B * ξ) :=
        add_le_add (hdist1 e) (hdist0 e)
      _ = _ := by unfold spanningExitError B ξ; ring
  have hmargNext : Margin (exitMargin d.R) next := by
    intro e
    have hroom := spanning_exit_margin_room d.data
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
  have hfeas : I.Feasible next.flow :=
    ⟨fun e => ⟨(hstrict.1 e).1.le, (hstrict.1 e).2.le⟩, hstrict.2⟩
  have hload : ∀ j, 0 < I.load next.flow j := fun j => liftStart_pos hstrict (.inr (.inr j))
  have hgrad := active_reducedGradient_bound d.feasible d.curvature d.w d.linear d.edges
    d.eps_pos d.data hs out.flow
  have hgapNew := linear_gap_perturb d.w d.linear out next root hB.cap_le hgrad hfeas.1
    hflowError input.price_error
  have hgapRoom := spanning_exit_gap_room d.delta_pos d.data
  have htight : I.objective next.flow - certificateValue I (costGrad I.totalCost) next.flow next.price ≤
      I.nu / s.st.tau + d.δ / 16 := by
    linarith only [hgapNew, hgapRoom, hexact.2]
  exact ⟨⟨hfeas, subgradient_at_positive hs.ipm.1.grad hload,
    htight.trans (by linarith [d.delta_pos])⟩, hmargNext, htight⟩

end BlockFlow.Ipm.Driver
