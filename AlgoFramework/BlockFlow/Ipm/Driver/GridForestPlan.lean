import BlockFlow.Ipm.Driver.GridRoutePlan
import BlockFlow.Gen.ForestRoute.Discovery.Work

/-!
# L6: grid numerator from a stored spanning-forest mask

Given the selected spanning forest as its edge-mask vector,
construct the represented parent arcs and postorder and
execute the exact integer grid repair. Every traversal and
arithmetic scan is charged. The graph endpoints, selected
mask and input grid numerators are the required stored data.
-/

namespace BlockFlow.Ipm.Driver

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.ForestRouting
open BlockFlow.Ipm.Loop

variable {I : BlockInstance}

/-- Construct a postorder from the stored selected mask and
compute the repaired grid numerator including the lower shift. -/
def gridForestPlan (x : Euler.Input I.n I.m) (M : Vector ℤ I.m)
    (D : Vector ℤ I.n) (L : Vector ℤ I.m) : Charged (Vector ℤ I.m) :=
  (Discovery.representPlan x).thenDo fun p => gridNumeratorPlan x p M D L

/-- The full exact grid-numerator construction is charged for
all traversals, storage initialization and integer scans. -/
-- Sketch: Discovery's completed list has exactly n entries
-- even on arbitrary masks. Compose its cost with the repair
-- and final shift costs.
theorem gridForestPlan_cost (x : Euler.Input I.n I.m) (M : Vector ℤ I.m)
    (D : Vector ℤ I.n) (L : Vector ℤ I.m) :
    (gridForestPlan x M D L).cost ≤ Discovery.workBudget I.n I.m + 23 * I.m + 12 * I.n := by
  let s := Discovery.run x (Discovery.ticks I.n I.m)
  have h := Discovery.run_valid x (Discovery.ticks I.n I.m)
  obtain ⟨hr, hs⟩ := h.finished_of_more_false (Discovery.run_finished x)
  have hp : (Discovery.representPlan x).value.vertices.length = I.n := by
    rw [Discovery.representPlan_value]
    change s.doneRev.reverse.length = I.n
    rw [List.length_reverse]
    exact h.done_length hr hs
  simp only [gridForestPlan, Charged.thenDo_cost, Discovery.representPlan_cost]
  have hh := gridNumeratorPlan_cost x (Discovery.representPlan x).value M D L
  rw [hp] at hh
  omega

/-- The actual grid-numerator plan equals the mathematical
grid-exit numerator when the stored mask represents the chosen
spanning forest. -/
-- Sketch: Discover a valid postorder on the enabled forest,
-- then apply the exact common-denominator repair theorem.
theorem gridForestPlan_correct {x : Euler.Input I.n I.m} (hx : storedGraph x = I.G)
    {F : Finset (Fin I.m)} (hm : Discovery.enabledSet x = F)
    (hf : IsForest I.G F) (hspan : Spans I.G F)
    {s : IpmState I} {R : ℝ} {root : Fin I.n} (input : GridExitInput s R root)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m)
    (hM : vectorFn M = input.blendNum) (hD : vectorFn D = input.demandNum)
    (hL : vectorFn L = input.lowerNum)
    (hd : ∃ g : Fin I.m → ℝ, I.G.inflow g = I.shiftedDemand) :
    vectorFn (gridForestPlan x M D L).value = input.flowNum F := by
  have hf' : IsForest (storedGraph x) (Discovery.enabledSet x) := by rw [hx, hm]; exact hf
  have hp := Discovery.representPlan_correct x hf'
  rw [hm] at hp
  exact gridNumeratorPlan_correct hx hp hf hspan input M D L hM hD hL hd

end BlockFlow.Ipm.Driver
