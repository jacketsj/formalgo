import BlockFlow.Impl.Hierarchy.Run
import BlockFlow.Impl.Level.CountsWork
import Engine.Library.CeilLogAlgorithm
import Engine.WordMetric
import MachineKit.QuoteInvariantProgram

/-! Compile the charged hierarchy-level count on its original
public mass ratio. The fixed product is formed by a scalar action
and followed by the verified ceiling-logarithm traversal. -/
namespace BlockFlow.Impl.Hierarchy.StepsWords

open Engine Engine.Library MachineKit.Control
open BlockFlow.Approx.Level Formalgo Formalgo.Lib.IR

abbrev Input := Nat × Nat × Nat

def ratio (x : Input) := 2*x.1*x.2.1*(x.2.2+1)
def output (x : Input) := Nat.clog 2 (ratio x)
def plan : Algorithm output := ceilLogAlgorithm.prepare ratio
def work (x : Input) := 2*(ratio x).log2+7

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have := ceilLogAlgorithm_cost (ratio x)
  change 1+ceilLogAlgorithm.cost (ratio x) ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work ratio; infer_instance
noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

theorem output_source (n m B : Nat) :
    output (n,m,B)=(hierarchyStepsPlan n m B).value := by
  rw [hierarchyStepsPlan,ceilLogPlan_value]
  rfl

theorem source_total_le {n m B : Nat} (hn : n ≤ B) (hm : m ≤ B) :
    total work (n,m,B) ≤ 6*logCount B+13 := by
  have h := (Nat.log_le_clog 2 (Level.depthRatio n m B)).trans
    (Level.depthRatio_log B n m hn hm)
  rw [← Nat.log2_eq_log_two] at h
  change 2*(Level.depthRatio n m B).log2+7+3+1 ≤ _
  unfold logCount
  omega

theorem source_metric_le {n m B w : Nat} (hn : n ≤ B) (hm : m ≤ B) (hB : B ≤ 2^w) :
    inputMetric ((n,m,B) : Input) ≤ 2^(w+2) := by
  have h := hB.trans (Nat.pow_le_pow_right (by decide : 0<2) (show w ≤ w+2 by omega))
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hn.trans h))
      (WordMetric.prod (WordMetric.nat (hm.trans h)) (WordMetric.nat h))
  · change 3 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^w := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Hierarchy.StepsWords
