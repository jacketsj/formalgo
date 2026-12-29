import BlockFlow.Ipm.GridTrim.FinerLowerInv
import BlockFlow.Ipm.GridTrim.SharpCost

/-! The same checked conservative trim word machine works with any
finer common grid, including the physical grid used for scalar responses.
Its input and output code and work bound are independent of the choice
of denominator. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver MachineKit.Control

variable {I : BlockInstance} {C : Nat}

/-- Consume any certified output of the existing word program on a
finer-grid active state at the original fivefold refinement budget. -/
theorem active_finer_word_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : sharpGrid R ≤ S)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x S)
    (hg : x.group = I.group)
    (hslack : ∀ e, |point S (x.slack e) - I.slackOf s.X e| ≤ 1 / (S : ℝ))
    (out : FixedGridTrim.LowerComplete.Output)
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x S (depth R)) out) :
    TrimmedInv (costGrad I.totalCost) ε (lowerOutputState s S out) := by
  have he : lowerOutputState s S out = lowerTrimState s x S (chooseIndices x S (depth R)) := by
    unfold lowerOutputState lowerTrimState lowerPoint
    rw [lower_output_eq hv, lower_multipliers_eq hv]
  rw [he]
  have htrim := active_finer_margin hf0 hcurv hm h hs ((sharpGrid_ge R).trans hS) hr
  exact active_lower_trimmed_inv_finer hf0 hcurv hm h w hlin hs hS hr hg hslack
    (chooseIndices x S (depth R)) htrim.1 htrim.2

/-- The number of finite operations is independent of the denominator. -/
theorem active_finer_total {x : IpmIn Nat I.n I.m I.J C I.K} (h : Members I x.members)
    {R : ℝ} (hR : 2 ≤ R) (hm : 1 ≤ I.m) (S : Nat) :
    total FixedGridTrim.LowerComplete.work (lowerInput x S (depth R)) ≤
      1328 * I.m * scaleBits R := by
  exact active_lower_total h hR hm

end BlockFlow.Ipm.GridTrim
