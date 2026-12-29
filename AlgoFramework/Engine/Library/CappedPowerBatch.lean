import Engine.Library.CappedPower
import Engine.MapCallsBound
import MachineKit.QuoteInvariantProgram

/-! Shared-cap dyadic powers over a list of exponents. Each
power uses the checked logarithm-capped doubling plan, including
the zero-cap and zero-exponent cases. The original exponent list
is traversed once and one output word is allocated per item. -/
namespace Engine.Library.CappedPowerBatch

open Engine MachineKit.Control

abbrev Input := List Nat × Nat

def entry (cap e : Nat) := cappedPower e cap
def output (x : Input) := x.1.map (entry x.2)
def inner : Algorithm (fun z : Nat × Nat => entry z.1 z.2) :=
  cappedPowerLogPlan.prepare Prod.swap
def plan : Algorithm output := Algorithm.mapCaptured entry inner

def work (x : Input) := x.1.length*(2*x.2.log2+9)+2

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := Algorithm.mapCaptured_cost_le (op := entry) inner x (2*x.2.log2+6) (fun e _ => by
    change 1+cappedPowerLogPlan.cost (e,x.2) ≤ _
    rw [cappedPowerLogPlan_cost]
    omega)
  unfold plan work
  exact h

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

theorem output_exact (x : Input) (h : ∀ e ∈ x.1, 2^e ≤ x.2) :
    output x=x.1.map (fun e => 2^e) := by
  unfold output
  apply List.map_congr_left
  intro e he
  exact cappedPower_of_le (h e he)

end Engine.Library.CappedPowerBatch
