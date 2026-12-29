import BlockFlow.Ipm.Driver.GridExit
import BlockFlow.Gen.ForestRoute.RepairPlan

/-!
# L6: executable exact grid numerator from a represented forest

The exact repair of the rounded blend on a spanning forest
can be computed as one residual edge scan and one postorder
route, with no new denominator. A final scan applies the
integral lower-bound shift. The graph, postorder and input
numerators are the stored data. Existence of the underlying
balanced real flow justifies the unique routing used in the
proof; no such real flow is needed by the executable plan.
-/

namespace BlockFlow.Ipm.Driver

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Loop

variable {I : BlockInstance}

/-- Compute the final unshifted flow numerator, including the exact
lower-bound numerator, by charged exact-integer scans. -/
def gridNumeratorPlan (x : Euler.Input I.n I.m) (p : Postorder I.n I.m)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m) :
    Charged (Vector ℤ I.m) :=
  (repairPlan x p M D).thenDo (addCorrectionPlan L)

/-- Work counts all edge scans and every supplied postorder entry. -/
-- Sketch: Compose the repair and lower-shift scan budgets.
theorem gridNumeratorPlan_cost (x : Euler.Input I.n I.m) (p : Postorder I.n I.m)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m) :
    (gridNumeratorPlan x p M D L).cost ≤ 23 * I.m + 12 * p.vertices.length := by
  have hr := repairPlan_cost x p M D
  have hl := addCorrectionPlan_cost L (repairPlan x p M D).value
  simp only [gridNumeratorPlan, Charged.thenDo_cost]
  omega

/-- A valid represented forest makes the exact grid repair linear
in the graph size. -/
-- Sketch: Its postorder length is the vertex count.
theorem gridNumeratorPlan_cost_of_rep {x : Euler.Input I.n I.m} {p : Postorder I.n I.m}
    {F : Finset (Fin I.m)} (hp : p.Rep x F)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m) :
    (gridNumeratorPlan x p M D L).cost ≤ 23 * I.m + 12 * I.n := by
  simpa only [hp.length] using gridNumeratorPlan_cost x p M D L

/-- A represented exact grid repair yields the numerator of the
mathematical grid exit. The source of the exact balances is any
real flow with the required shifted demand. -/
-- Sketch: The residual of the dyadic blend is an inflow, hence
-- zero on each connected component. Its real forest routing
-- defines the balanced integer repairNumerator. The executable
-- postorder route agrees with this numerator on every edge,
-- and the final exact lower shift gives flowNum.
theorem gridNumeratorPlan_correct {x : Euler.Input I.n I.m} (hx : storedGraph x = I.G)
    {p : Postorder I.n I.m} {F : Finset (Fin I.m)} (hp : p.Rep x F)
    (hF : IsForest I.G F) (hspan : Spans I.G F)
    {s : IpmState I} {R : ℝ} {root : Fin I.n} (input : GridExitInput s R root)
    (M : Vector ℤ I.m) (D : Vector ℤ I.n) (L : Vector ℤ I.m)
    (hM : vectorFn M = input.blendNum) (hD : vectorFn D = input.demandNum)
    (hL : vectorFn L = input.lowerNum)
    (hd : ∃ g : Fin I.m → ℝ, I.G.inflow g = I.shiftedDemand) :
    vectorFn (gridNumeratorPlan x p M D L).value = input.flowNum F := by
  let f := fun e => (input.blendNum e : ℝ) / input.denom
  let d := fun v => (input.demandNum v : ℝ) / input.denom - I.G.inflow f v
  obtain ⟨g, hg⟩ := hd
  have hdem : (fun v => (input.demandNum v : ℝ) / input.denom) = I.shiftedDemand :=
    funext input.demand_eq
  have hd' : ZeroSumPerComponent I.G d := by
    apply (zeroSumPerComponent_iff_exists_inflow I.G d).mpr
    refine ⟨g + (-1 : ℝ) • f, ?_⟩
    funext v
    rw [I.G.inflow_add, I.G.inflow_smul, congrFun hg v]
    change _ = (input.demandNum v : ℝ) / input.denom - I.G.inflow f v
    rw [input.demand_eq]
    ring
  obtain ⟨z, hz, _⟩ := exists_unique_routes I.G hF hspan hd'
  let Y := repairNumerator I.G F input.blendNum input.demandNum
  have hμ : (0 : ℝ) < input.denom := by exact_mod_cast input.denom_pos
  have hbal : (storedGraph x).inflow Y = vectorFn D := by
    rw [hx, hD]
    exact repairNumerator_balance I.G hF input.blendNum input.demandNum hμ hz
  have hsupp (e : Fin I.m) (he : e ∉ F) : Y e = vectorFn M e := by
    simp [Y, repairNumerator, he, hM]
  have hy := repairPlan_correct hp M D Y hbal hsupp
  simp only [gridNumeratorPlan, Charged.thenDo_value, addCorrectionPlan_value, hL, hy]
  funext e
  simp only [GridExitInput.flowNum, Pi.add_apply, Y, add_comm]

end BlockFlow.Ipm.Driver
