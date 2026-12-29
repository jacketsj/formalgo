import Engine.Library.CeilLogAlgorithm
import MachineKit.QuoteInvariantProgram

/-! Compute the capped power of two whose exponent is the sum of
two ceiling logarithms and one additional bit. This shared numeric
cap is used for common-denominator sparse arithmetic. Both logs and
the capped doubling loop have explicit checked work. -/
namespace Engine.Library.CappedGridPower
open Engine Engine.Library MachineKit.Control

abbrev Input := Nat × Nat × Nat
def exponent (x : Input) := Nat.clog 2 x.1+Nat.clog 2 x.2.1+1
def output (x : Input) := cappedPower (exponent x) x.2.2

def firstPlan : Algorithm (fun x : Input => (x,Nat.clog 2 x.1)) :=
  ((ceilLogAlgorithm.first Input).prepare (fun x : Input => (x.1,x))).map Prod.swap
def secondPlan : Algorithm (fun z : Input × Nat => (z.2+Nat.clog 2 z.1.2.1+1,z.1.2.2)) :=
  ((ceilLogAlgorithm.first (Input × Nat)).prepare (fun z : Input × Nat => (z.1.2.1,z))).map
    (fun z => (z.2.2+z.1+1,z.2.1.2.2))
def plan : Algorithm output := (firstPlan.thenDo secondPlan).thenDo cappedPowerLogPlan

def work (x : Input) := 2*x.1.log2+2*x.2.1.log2+2*x.2.2.log2+21

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := ceilLogAlgorithm_cost x.1
  have h₂ := ceilLogAlgorithm_cost x.2.1
  change 1+ceilLogAlgorithm.cost x.1+1+(1+ceilLogAlgorithm.cost x.2.1+1)+
    cappedPowerLogPlan.cost (exponent x,x.2.2) ≤ _
  rw [cappedPowerLogPlan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.CappedGridPower
