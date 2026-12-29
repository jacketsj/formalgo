import BlockFlow.Impl.Finite.OuterPointGuard
import BlockFlow.Impl.Finite.OuterRefineService

/-! A physical point guard is transparent on every valid active
and post-trim point. Both use the same uniform public word
envelope, independent of the family or the threshold. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Settings

/-- Physical word exponent for all correctly represented points. -/
def pointBits (a ell g : ℕ) : ℕ := 8*publicWidth a ell g+3

variable {I : BlockInstance}

/-- The decoded primal bounds and the scheduled price reserve
suffice for the physical word guard. -/
-- Sketch: Clear the common scale for each primal word and use
-- the uniform price reserve estimate for every signed word.
theorem pointFits_of_range (d : LinearProblem I) (a g S : ℕ)
    {phase : Phase} {r : ℕ} (hp : d.schedule.Valid phase)
    (p : PointData I.n I.m I.J) (hS : 0<S) (hgrid : S ≤ 2^(g*scaleBits d.R))
    (hx : ∀ i, p.primal S i ≤ dyadicScale d.R^10)
    (hy : p.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase r)) :
    p.WordFits (pointBits a (scaleBits d.R) g) := by
  let ell := scaleBits d.R
  let W := publicWidth a ell g
  have hw : 10*ell ≤ W := by unfold W publicWidth; rw [Nat.add_mul,Nat.add_mul]; omega
  have hX (i : I.Coord) : p.primal S i ≤ (2:ℝ)^W := by
    apply (hx i).trans
    rw [dyadicScale_pow]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hw
  refine ⟨fun i => ?_,fun i => ?_⟩
  · exact (primalNum_width p S hS (scale_fit a ell g S hgrid) hX i).mono (by change 2*W ≤ 8*W+3; omega)
  · exact (hy i).trans (priceAllowance_public_width d a g phase r hp)

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim BlockFlow.Impl.Finite.Outer

variable (P : Input) (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b)

include hb in
/-- Every live physical cursor fits the one public guard, by
the active point's polynomial coordinate envelope. -/
-- Sketch: Use active_point_bounds and the retained price reserve.
theorem live_pointFits (c : P.FiniteCursor) (hs : P.FiniteLive F hF hcap a g S c)
    (hS : 0<S) (hW : S ≤ 2^(g*b.ell)) : c.point.WordFits (pointBits a b.ell g) := by
  let d := P.thresholdProblem F hF hcap
  rw [hb.bits] at hW ⊢
  exact pointFits_of_range d a g S hs.1.valid c.point hS hW
    (fun i => (active_point_bounds d.feasible d.curvature d.edges d.data hs.1 i).2) hs.2.2

include hb in
/-- Every successful conservative trim fits the same guard
before its actual hierarchy or numerical input construction. -/
-- Sketch: Use the inflated invariant's corresponding scheduled
-- point envelope and the price reserve retained by trim.
theorem trimmed_pointFits (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : 0<S) (hW : S ≤ 2^(g*b.ell)) : q.WordFits (pointBits a b.ell g) := by
  let d := P.thresholdProblem F hF hcap
  rw [hb.bits] at hW ⊢
  exact pointFits_of_range d a g S hs.1.valid q hS hW
    (fun i => (trimmed_range d hs.1.valid rfl ht.1 i).2) ht.2

end BlockFlow.MaxFlow.Input
