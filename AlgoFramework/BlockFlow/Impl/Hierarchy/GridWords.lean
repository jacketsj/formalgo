import BlockFlow.Impl.Hierarchy.RoundedGridPlan
import Engine.Library.CeilLogAlgorithm
import Engine.WordMetric
import MachineKit.QuoteInvariantProgram

/-! Physical shared dyadic projection grid. The exponent is
constructed from the two public ceiling logarithms. The verified
capped doubling kernel pays at most a linear cost in the bit
length of the available magnitude budget. -/
namespace BlockFlow.Impl.Hierarchy.GridWords

open Engine Engine.Library MachineKit.Control BlockFlow.Approx BlockFlow.Approx.Level
open Formalgo Formalgo.Lib.IR

abbrev Input := Nat × Nat × Nat × Nat

def exponent (x : Input) := cmgGridBits x.1 x.2.1 x.2.2.1
def output (x : Input) := cappedPower (exponent x) x.2.2.2

def firstLog (x : Input) := (Nat.clog 2 (x.2.2.1+1),x)
def firstPlan : Algorithm firstLog :=
  (ceilLogAlgorithm.first Input).prepare (fun x : Input => (x.2.2.1+1,x))
def secondPlan : Algorithm (fun z : Nat × Input =>
    (6+3*z.1+(z.2.2.1+5)*Nat.clog 2 (z.2.1+1),z.2.2.2.2)) :=
  ((ceilLogAlgorithm.first (Nat × Input)).prepare
    (fun z : Nat × Input => (z.2.1+1,z))).map
    (fun z => (6+3*z.2.1+(z.2.2.2.1+5)*z.1,z.2.2.2.2.2))

def plan : Algorithm output := (firstPlan.thenDo secondPlan).thenDo cappedPowerLogPlan

def work (x : Input) :=
  2*(x.1+1).log2+2*(x.2.2.1+1).log2+2*x.2.2.2.log2+21

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h1 := ceilLogAlgorithm_cost (x.1+1)
  have h2 := ceilLogAlgorithm_cost (x.2.2.1+1)
  change (1+ceilLogAlgorithm.cost (x.2.2.1+1))+
    (1+ceilLogAlgorithm.cost (x.1+1)+1)+cappedPowerLogPlan.cost (exponent x,x.2.2.2) ≤ _
  rw [cappedPowerLogPlan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work; infer_instance
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

theorem output_source (B r T C : Nat) (h : cmgGrid B r T ≤ C) :
    output (B,r,T,C)=(cmgGridPlan B r T).value := by
  rw [cmgGridPlan_value]
  exact cappedPower_of_le h

theorem cap_adequate {B r T W : Nat} (hT : T ≤ roundBound B r)
    (hW : gridWidthPolynomial B r ≤ W) : cmgGrid B r T ≤ 2^W :=
  Nat.pow_le_pow_right (by decide) ((cmgGridBits_le B r T hT).trans hW)

theorem source_total_le (B r T W : Nat) :
    total work (B,r,T,2^W) ≤ 2*logCount B+2*(T+1).log2+2*W+26 := by
  have h := Nat.log_le_clog 2 (B+1)
  rw [← Nat.log2_eq_log_two] at h
  change 2*(B+1).log2+2*(T+1).log2+2*(2^W : Nat).log2+21+4+1 ≤ _
  rw [Nat.log2_two_pow]
  unfold logCount
  omega

theorem source_metric_le {B r T W : Nat} (hB : B ≤ 2^W) (hr : r ≤ 2^W) (hT : T ≤ 2^W) :
    inputMetric ((B,r,T,2^W) : Input) ≤ 2^(W+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show W ≤ W+2 by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hB.trans h)) (WordMetric.prod
      (WordMetric.nat (hr.trans h)) (WordMetric.prod (WordMetric.nat (hT.trans h))
        (WordMetric.nat h)))
  · change 4 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^W := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Hierarchy.GridWords
