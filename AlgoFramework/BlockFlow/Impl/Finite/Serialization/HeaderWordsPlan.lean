import BlockFlow.Impl.Finite.Serialization.HeaderWordsData

/-! A composition of bounded scalar callbacks for the static header.
The payload arrays are transferred through a single framing operation.
All local parameter powers, the two floor conversions, the tree
dimensions and final acceptance guards have their own charged kernels. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage

/-- Run a plan on fields of a record and keep its fixed-size result
alongside the original record. -/
private def compute {A B X : Type} {f : A → B} (p : Algorithm f)
    (view : X → A) : Algorithm (fun x => (f (view x), x)) :=
  (p.first X).prepare (fun x => (view x, x))

def localParamsPlan : Algorithm localParams :=
  let μ := compute NatFraction.scaleFloorLoopPlan muQuery
  let h := compute NatFraction.scaleFloorLoopPlan (fun z : Nat × Scalars => stepQuery z.2)
  let pc := compute cappedPowerLogPlan (fun z : Nat × Nat × Scalars => pcQuery z.2.2)
  let nc := compute cappedPowerLogPlan (fun z : Nat × Nat × Nat × Scalars => ncQuery z.2.2.2)
  let root := compute cappedPowerLogPlan
    (fun z : Nat × Nat × Nat × Nat × Scalars => rootQuery z.2.2.2.2)
  ((((μ.thenDo h).thenDo pc).thenDo nc).thenDo root).map
    (fun (z : Nat × Nat × Nat × Nat × Nat × Scalars) =>
      let x := z.2.2.2.2.2
      (grid x, (z.2.2.2.2.1, 0), z.2.2.1, z.2.1, (z.2.2.2.1, 0), z.1,
        up x, down x, (58 * k x + 2058) * ell x))

def paramsWork (x : Scalars) : Nat :=
  NatFraction.floorWork (muQuery x) + NatFraction.floorWork (stepQuery x) +
    3 * (2 * ((cap x).log2 + 1) + 3) + 6

theorem localParamsPlan_cost (x : Scalars) : localParamsPlan.cost x ≤ paramsWork x := by
  have h₁ := NatFraction.scaleFloorLoopPlan_cost (muQuery x)
  have h₂ := NatFraction.scaleFloorLoopPlan_cost (stepQuery x)
  simp only [localParamsPlan, compute, Algorithm.thenDo, Algorithm.prepare, Algorithm.first,
    Algorithm.map, Algorithm.act]
  change (1 + NatFraction.scaleFloorLoopPlan.cost (muQuery x)) +
    (1 + NatFraction.scaleFloorLoopPlan.cost (stepQuery x)) +
    (1 + (2 * ((cap x).log2 + 1) + 3)) +
    (1 + (2 * ((cap x).log2 + 1) + 3)) +
    (1 + (2 * ((cap x).log2 + 1) + 3)) + 1 ≤ _
  unfold paramsWork
  omega

def setupPlan : Algorithm setup :=
  let pars := compute localParamsPlan id
  let tree := compute treeDimensionsPlan (fun z : Params × Scalars => topCount z.2)
  let forest := compute ceilLogAlgorithm
    (fun z : (Nat × Nat) × Params × Scalars => blocks z.2.2)
  let D := compute cappedPowerLogPlan
    (fun z : Nat × (Nat × Nat) × Params × Scalars => DQuery z.2.2.2)
  let check := compute ControlsWords.plan
    (fun z : Nat × Nat × (Nat × Nat) × Params × Scalars => acceptanceInput z.2.2.2.2)
  ((((pars.thenDo tree).thenDo forest).thenDo D).thenDo check).map
    (fun (z : Residual.CheckControls × Nat × Nat × (Nat × Nat) × Params × Scalars) =>
      let x := z.2.2.2.2.2
      let launch : Launch.Controls :=
        (z.2.2.2.2.1, (prices x, blocks x, z.2.2.2.1.1, z.2.2.2.1.2),
          (grid x * grid x * rate x, z.2.1, z.2.2.1), cutoff x, N x)
      (launch, trials x * 2, bits x, z.2.1, z.1))

def setupWork (x : Scalars) : Nat :=
  paramsWork x + treeDimensionsWork (topCount x) + (2 * (blocks x).log2 + 6) +
    (2 * ((cap x).log2 + 1) + 3) + ControlsWords.work (acceptanceInput x) + 6

theorem setupPlan_cost (x : Scalars) : setupPlan.cost x ≤ setupWork x := by
  have h₁ := localParamsPlan_cost x
  have h₂ := treeDimensionsPlan_cost (topCount x)
  have h₃ := ceilLogAlgorithm_cost (blocks x)
  have h₄ := ControlsWords.cost_le (acceptanceInput x)
  simp only [setupPlan, compute, Algorithm.thenDo, Algorithm.prepare, Algorithm.first,
    Algorithm.map, Algorithm.act]
  change (1 + localParamsPlan.cost x) +
    (1 + treeDimensionsPlan.cost (topCount x)) +
    (1 + ceilLogAlgorithm.cost (blocks x)) +
    (1 + (2 * ((cap x).log2 + 1) + 3)) +
    (1 + ControlsWords.plan.cost (acceptanceInput x)) + 1 ≤ _
  unfold setupWork
  omega

def plan : Algorithm build :=
  (setupPlan.first Payload).map (fun z => ((z.2, z.1.1), z.1.2))

def work (x : Input) : Nat := setupWork x.1 + 1

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  change setupPlan.cost x.1 + 1 ≤ setupWork x.1 + 1
  exact Nat.add_le_add_right (setupPlan_cost x.1) _

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end BlockFlow.Impl.Finite.Serialization.HeaderWords
