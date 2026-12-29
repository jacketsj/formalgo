import BlockFlow.Ipm.GridTrim.Rounded
import BlockFlow.Ipm.Driver.TrimSize

/-! The actual active-state bounds supply the fixed-grid trim precision.
Both the grid denominator and bisection count come from the public data
scale. They need no exact group-load or ratio computations at run time. -/

namespace BlockFlow.Ipm.GridTrim

open Engine BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- A common public depth with three extra halvings for arithmetic error. -/
noncomputable def depth (R : ℝ) : Nat := 75 * scaleBits R + 3

theorem depth_le {R : ℝ} (hR : 2 ≤ R) : depth R ≤ 78 * scaleBits R := by
  have hp := scaleBits_pos hR
  unfold depth
  omega

/-- The rounded algorithm satisfies the original active driver's trim
service contract, at a single polynomial grid and logarithmic depth. -/
theorem active_decode_good {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K}
    (hr : Rounded I s.X x (gridScale R)) :
    TrimOK s (decode x (gridScale R) (depth R)) := by
  let B := dyadicScale R
  have hB := h.mono (le_dyadicScale R)
  have hx := active_point_bounds hf0 hcurv hm h hs
  have hX := hs.ipm.2.1
  have hz (j : Fin I.J) : 1 / B ^ 25 ≤ I.loadOf s.X j := (hx (.inr (.inr j))).1
  have ha := agreement_of_bounds hB.two_le (gridScale_pos R) (gridScale_cast R) hX
    hB.coeff_le (fun e => (hx (.inl e)).2) hz hr
  have hnb : trimDepth s ≤ 75 * scaleBits R := active_trimDepth_le hf0 hcurv hm h hs
  have hb (j : Fin I.J) : I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) /
      2 ^ (75 * scaleBits R) ≤ I.loadOf s.X j := by
    have hp : (2:ℝ) ^ trimDepth s ≤ 2 ^ (75 * scaleBits R) :=
      pow_le_pow_right₀ (by norm_num) hnb
    have hn : 0 ≤ I.P (I.flowOf s.X) j ^ 2 * (I.groupSize j / I.loadOf s.X j) := by
      have hzpos : 0 < I.loadOf s.X j := hX (.inr (.inr j))
      positivity
    exact (div_le_div_of_nonneg_left hn (by positivity) hp).trans (trimDepth_spec hX j)
  have hac := accuracy_of_bounds hB.two_le (gridScale_pos R) (gridScale_cast R) hX
    hB.edges_le hz (active_flow_load_upper hf0 hcurv hm h hs) hb
  exact decode_good hX x (gridScale R) (depth R) ha hac

end BlockFlow.Ipm.GridTrim
