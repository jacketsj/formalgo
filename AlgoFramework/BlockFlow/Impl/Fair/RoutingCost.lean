import BlockFlow.Impl.Fair.RoutingPlan
import BlockFlow.Impl.Fair.WeightSolveCost

/-! # Layout-dependent charges of the directed controller

All arithmetic passes preserve their allocated lengths even after
an unsuccessful request. This keeps the price independent of
actual rational values on arbitrary word inputs.
-/

namespace BlockFlow.Impl.Fair.RoutingWords
open Engine Engine.RationalWords WeightLoop MachineKit.Control

def steps (x : Input) :=
  let m := count x.2.1
  Guard.work (rate x) + (6*m+13) + HalfSum.work (widths x.2.1) + 1 +
    (3*(m+x.2.2.2.length)+5) + 1

def setupPrice (x : Input) := steps x + (SparseMaxQuotient.work (prepare x).1+1)

theorem width_length (x : HalfSum.Input) : (HalfSum.output x).2.length = x.2.2.1.length := by
  unfold HalfSum.output ZipFold.output
  rw [ScatterFold.output_length]
  change (ScatterFold.output ZipFold.size ZipFold.term (HalfSum.addition x)).2.2.length = _
  rw [ScatterFold.output_length]
  rfl

theorem inverse_length (x : SparseMaxQuotient.Input) :
    (SparseMaxQuotient.output x).1.2.length = x.1.1.2.2.1 := by
  unfold SparseMaxQuotient.output MaxQuotient.output ZipFold.output
  dsimp only
  rw [ScatterFold.output_length]
  exact List.length_replicate

theorem prepare_price (x : Input) : prepPlan.cost x ≤ steps x := by
  let m := count x.2.1
  let p := (HalfSum.output (widths x.2.1)).2
  let t := p.length + x.2.2.2.length
  have hl : p.length = m := by
    unfold p
    rw [width_length]
    simp [widths,m]
  have hg := Guard.plan_cost (rate x)
  change 1 + Guard.plan.cost (rate x) + 1 +
    (1 + (m+1+(2*m+3)+(m+1+(2*m+3))+1)) + 1 +
    (HalfSum.plan.cost (widths x.2.1)+1) + (t+1+(2*t+3)+1) + 1 ≤ _
  rw [HalfSum.plan_cost]
  unfold steps
  dsimp only
  unfold t
  unfold m at *
  omega

theorem prefix_price (x : Input) : prefixPlan.cost x ≤ setupPrice x := by
  change prepPlan.cost x + (SparseMaxQuotient.plan.cost (prepare x).1 + 1) ≤ _
  rw [SparseMaxQuotient.plan_cost]
  exact Nat.add_le_add (prepare_price _) le_rfl

end BlockFlow.Impl.Fair.RoutingWords
