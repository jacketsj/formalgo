import Engine.FixedGridRatioLoopPlan
import Engine.MapCallsBound
import Engine.WordMetric

/-! Serialize a packed list of signed rational coefficients with one
shared grid. Each item has its own denominator and traverses a
software quotient. The batch allocates one output record per input;
the common scale is a single retained word. -/

namespace Engine.FixedGrid.RatioBatch
open Formalgo.Lib.IR

abbrev Input := List (Parts × Nat) × Nat

def convert (x : Input) : List Parts :=
  x.1.map (fun p => ofRatio x.2 p.1 p.2)

def plan : Algorithm convert := Algorithm.mapCaptured
  (fun S (p : Parts × Nat) => ofRatio S p.1 p.2) ofRatioLoopPlan

/-- Public bound from separate scale and numerator magnitudes.
Each denominator may differ, even including the totalized zero branch. -/
theorem cost_le_bits {x : Input} {s n : Nat} (hs : x.2 ≤ 2 ^ s)
    (hn : ∀ p ∈ x.1, magnitude p.1 ≤ 2 ^ n) :
    plan.cost x ≤ x.1.length * (4 * (s + n) + 11) + 2 := by
  have h := Algorithm.mapCaptured_cost_le
    (op := fun S (p : Parts × Nat) => ofRatio S p.1 p.2) ofRatioLoopPlan x (4 * (s + n) + 8)
    (fun p hp => (ofRatioLoopPlan_cost (x.2, p)).trans (ofRatio_work_le_bits hs (hn p hp)))
  simpa [plan, Nat.add_assoc] using h

/-- The word budget is a logarithmic function of the input metric.
The signed pair's total magnitude uses at most one additional bit. -/
def work (x : Input) : Nat :=
  x.1.length * (4 * (2 * ((inputMetric x).log2 + 1) + 1) + 11) + 2

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let m := inputMetric x
  let b := m.log2 + 1
  have hm : m ≤ 2 ^ b := Nat.lt_log2_self.le
  have hf := (WordMetric.prod_iff m x.1 x.2).mp (WordMetric.fits_metric x)
  have hs := ((WordMetric.nat_iff m _).mp hf.2).trans hm
  have hnum : ∀ p ∈ x.1, magnitude p.1 ≤ 2 ^ (b + 1) := by
    intro p hp
    have h := ((WordMetric.list_iff m _).mp hf.1).2 p hp
    have ha := (WordMetric.prod_iff m p.1 p.2).mp h
    have hb := (WordMetric.prod_iff m p.1.1 p.1.2).mp ha.1
    have h₁ := ((WordMetric.nat_iff m _).mp hb.1).trans hm
    have h₂ := ((WordMetric.nat_iff m _).mp hb.2).trans hm
    unfold magnitude
    rw [Nat.pow_succ]
    omega
  have hc := cost_le_bits (s := b) (n := b+1) hs hnum
  have he : b + (b + 1) = 2 * b + 1 := by omega
  simpa [he, work, b, m] using hc

theorem solves : plan.kernel.Solves (fun x y => y = convert x) work :=
  plan.correct.bound cost_le

end Engine.FixedGrid.RatioBatch
