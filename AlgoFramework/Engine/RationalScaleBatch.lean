import Engine.RationalScaleGrid
import Engine.MapCallsBound
import Engine.WordMetric

/-! # Sparse shared-grid scaling

One retained integer scale and one denominator serve the entire
coordinate list. The traversal reduces each numerator once and
emits one canonical output record per input. Neither shared scalar
is duplicated in the output representation.
-/

namespace Engine.RationalWords.ScaleBatch
open Formalgo.Lib.IR

abbrev Input := List Nat × (Nat × Nat)

def item (p : Nat × Nat) (u : Nat) : Words := scaleGrid (p.1,u,p.2)

def values (x : Input) : List Words := x.1.map (item x.2)

def itemPlan : Algorithm (fun x : (Nat × Nat) × Nat => item x.1 x.2) :=
  scaleGridPlan.prepare (fun x : (Nat × Nat) × Nat => (x.1.1,x.2,x.1.2))

def plan : Algorithm values := Algorithm.mapCaptured item itemPlan

-- Sketch: Each source coordinate is scaled exactly on the common
-- grid, including the totalized zero-denominator branch.
theorem values_encode (xs : List Nat) (z S : Nat) :
    values (xs,(z,S)) = xs.map (fun u : Nat => encode ((z:ℚ)*((u:ℚ)/S))) := by
  simp [values,item,scaleGrid_encode]

-- Sketch: Bound every retained input field by its code metric;
-- each item then has the same logarithmic reduction allowance.
def work (x : Input) : Nat := x.1.length*(36*((inputMetric x).log2+1)+64)+2

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let b := (inputMetric x).log2
  have hx := (WordMetric.prod_iff (inputMetric x) x.1 x.2).mp (WordMetric.fits_metric x)
  have hp := (WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2).mp hx.2
  have hlog (u : Nat) (hu : u ≤ inputMetric x) : u.log2 ≤ b := by
    simpa only [Nat.log2_eq_log_two,b] using Nat.log_mono_right (b := 2) hu
  have hz := hlog _ ((WordMetric.nat_iff _ _).mp hp.1)
  have hS := hlog _ ((WordMetric.nat_iff _ _).mp hp.2)
  have hitem (u : Nat) (hu : u ∈ x.1) : itemPlan.cost (x.2,u) ≤ 36*(b+1)+61 := by
    have h := ((WordMetric.list_iff _ _).mp hx.1).2 u hu
    have hU := hlog _ ((WordMetric.nat_iff _ _).mp h)
    have hcost := scaleGridPlan_cost (x.2.1,u,x.2.2)
    unfold itemPlan Algorithm.prepare Algorithm.thenDo Algorithm.act
    change 1+scaleGridPlan.cost (x.2.1,u,x.2.2) ≤ _
    unfold scaleGridWork at hcost
    dsimp only at hcost
    omega
  have h := Algorithm.mapCaptured_cost_le itemPlan x (36*(b+1)+61) hitem
  simpa [plan,work,b,Nat.add_assoc] using h

-- Sketch: The batch relation executes the item kernel once for
-- each list entry, with an explicit empty-list termination.
theorem solves : plan.kernel.Solves (fun x y => y = values x) work :=
  plan.correct.bound cost_le

end Engine.RationalWords.ScaleBatch
