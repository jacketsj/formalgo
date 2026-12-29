import Engine.RationalRoute

/-!
# Physical response costs

Prices use only the input dimensions and scalar headers. Even an
invalid guard cannot shorten the table returned by a subtraction.
-/

namespace Engine.RationalWords.Route

def price (m n r C B D : Nat) :=
  7*n+4+1+(m*5+2) +
  (1 + (3*(m+n) + 2*m*(Guard.work (B,0,zero,zero)+4) +
    n*(Guard.work (C,0,zero,zero)+4) + 18)) +
  (1+(7*r+4) + (1 +
    (n * (4 * (Rank.ceiling C).log2 + 10) + 3 +
     ((Rank.ceiling C).log2 + 1) * (5*n + 18) + 3*n + 12 +
     (r * (4 * D.log2 + 11) + 2) + 5*n + 9)))

def work (x : Input) := price x.1.1.length x.1.2.length x.2.2.2.2.2.1.length
  x.2.1 x.2.2.1 x.2.2.2.1

theorem select_cost (x : Input) :
    selectPlan.cost x ≤ 7*x.1.2.length+4+1+(x.1.1.length*5+2) := by
  change (Algorithm.duplicateRows Words).cost x.1.2 + (1 + OrientedBox.plan.cost x.1) ≤ _
  rw [Algorithm.duplicateRows_cost]
  have h := Algorithm.mapCaptured_cost_le OrientedBox.localPlan x.1 2 (fun _ _ => le_rfl)
  change OrientedBox.plan.cost x.1 ≤ x.1.1.length * 5 + 2 at h
  omega

theorem balance_length (x : Balance.Saved) :
    (Balance.output x).2.2.length = x.2.2.length :=
  ScatterFold.output_length ZipFold.size ZipFold.term
    (Balance.align (Balance.scan (Balance.setup x))).1

-- Sketch: Charge the exact copy sizes, then use the solver-independent
-- upper bounds for the box pass and the whole sorted sweep.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  let y := residual (select x)
  have he : y.1.2.2.length = x.2.2.2.2.2.1.length :=
    balance_length (arrange (select x)).1
  change selectPlan.cost x + (1 + Balance.plan.cost (arrange (select x)).1) +
    (1+(Algorithm.duplicateRows Words).cost y.1.2.2 +
      (1 + Sweep.plan.cost (sweepInput y))) ≤ _
  rw [Algorithm.duplicateRows_cost,he,Balance.plan_cost]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (select_cost x) le_rfl)
    (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Sweep.plan_cost _)))) ?_
  simp only [work,price,Balance.work,EndpointPack.edgeCount,EndpointPack.vertexCount,
    Sweep.work,Rank.Sort.work,GridLift.work,sweepInput,arrange,select,
    OrientedBox.output,List.length_map]
  simp only [show y.2 = (arrange (select x)).2 from rfl,he,arrange,select]
  exact le_rfl

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound plan_cost

open MachineKit.Control

attribute [charge_atom] work

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 1000000 in
-- Search traverses the complete public price expression.
set_option maxHeartbeats 4000000 in
-- Normalize the product projections of the public fee.
instance : Growth work := by
  unfold work price Rank.ceiling Guard.work Guard.cap
  dsimp only
  infer_instance

end Engine.RationalWords.Route
