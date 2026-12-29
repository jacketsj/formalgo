import BlockFlow.MaxFlow.GridRecovery
import BlockFlow.Gen.BinaryRounding.EulerRound

/-!
# L7: executable integral recovery from the dyadic exit

The reduction's integral costs are zero on original edges
and one on auxiliary edges. The executable G6b rounding
plan acts on the stored numerator directly. After rounding,
the auxiliary cost is an integer below one, so restriction
to the original edges gives a max-flow decision witness.

Input endpoint vectors and the grid numerator must already
be represented. The plan charges reduced endpoint and cost
construction, the binary passes and the final restriction.
The forest repair yielding the numerator and RAM realization
of the indexed data structures are separate obligations.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset
open BlockFlow.Ipm.Driver

variable (P : Input)

abbrev redEdges : ℕ := P.m + (2 * P.n + 2)

/-- Materialize the reduction's endpoints from stored original
endpoints and the constant-size auxiliary endpoint formulas. -/
def redStoredPlan (x : Euler.Input P.n P.m) : Charged (Euler.Input P.n P.redEdges) :=
  (vectorPlan (fun e => Charged.pay 8
    (Fin.addCases (vectorFn x.source) P.auxTail e)) P.s).thenDo fun source =>
  (vectorPlan (fun e => Charged.pay 8
    (Fin.addCases (vectorFn x.target) P.auxHead e)) P.s).thenDo fun target =>
  Charged.pay P.redEdges ⟨source, target, Vector.replicate P.redEdges false⟩

/-- The stored reduction represents the mathematical reduced graph. -/
-- Sketch: Substitute the two indexed materializations and original endpoint equalities.
theorem redStoredPlan_graph (x : Euler.Input P.n P.m) (hx : storedGraph x = P.G) :
    storedGraph (P.redStoredPlan x).value = P.redGraph := by
  have ht : vectorFn x.source = P.G.tail := congrArg Digraph.tail hx
  have hh : vectorFn x.target = P.G.head := congrArg Digraph.head hx
  simp [redStoredPlan, vectorPlan_value, storedGraph, Euler.Input.graph, redGraph, ← ht, ← hh]

/-- Both reduced endpoint passes and the initial mask are linear. -/
-- Sketch: Charge indexed original lookups or auxiliary endpoint computation,
-- two vector writes per edge and the mask allocation.
theorem redStoredPlan_cost (x : Euler.Input P.n P.m) :
    (P.redStoredPlan x).cost ≤ 23 * P.redEdges := by
  have ht := vectorPlan_cost_le (fun e => Charged.pay 8
    (Fin.addCases (vectorFn x.source) P.auxTail e)) P.s (fee := 8) (fun _ => le_rfl)
  have hh := vectorPlan_cost_le (fun e => Charged.pay 8
    (Fin.addCases (vectorFn x.target) P.auxHead e)) P.s (fee := 8) (fun _ => le_rfl)
  simp only [redStoredPlan, Charged.thenDo_cost, Charged.pay_cost]
  unfold redEdges at *
  omega

/-- Materialize the integral reduced costs in a single indexed pass. -/
def redCostPlan : Charged (Vector ℤ P.redEdges) :=
  vectorPlan (fun e => Charged.pay 2 (P.redCostInt e)) 0

/-- The stored cost vector is the mathematical reduced cost. -/
-- Sketch: Use the materialization formula.
theorem redCostPlan_value : vectorFn P.redCostPlan.value = P.redCostInt := by
  funext e
  simp [redCostPlan, vectorPlan_value, vectorFn]

/-- The integral cost vector has linear construction work. -/
-- Sketch: Charge each constant-size index comparison.
theorem redCostPlan_cost : P.redCostPlan.cost ≤ 5 * P.redEdges := by
  have h := vectorPlan_cost_le (fun e => Charged.pay 2 (P.redCostInt e))
    0 (fee := 2) (fun _ => le_rfl)
  unfold redCostPlan redEdges at *
  omega

/-- Restrict a reduced integral vector to its original edges. -/
def restrictPlan (Y : Vector ℤ P.redEdges) : Charged (Vector ℕ P.m) :=
  vectorPlan (fun e => Charged.pay 2 (vectorFn Y (Fin.castAdd (2 * P.n + 2) e)).toNat) 0

/-- Restriction returns exactly the original entries. -/
-- Sketch: Apply vectorPlan_value.
theorem restrictPlan_value (Y : Vector ℤ P.redEdges) :
    vectorFn (P.restrictPlan Y).value = fun e => (vectorFn Y (Fin.castAdd _ e)).toNat := by
  funext e
  simp [restrictPlan, vectorPlan_value, vectorFn]

/-- The final witness scan has linear work in the original edge count. -/
-- Sketch: Charge the original index read and nonnegative integer conversion.
theorem restrictPlan_cost (Y : Vector ℤ P.redEdges) :
    (P.restrictPlan Y).cost ≤ 5 * P.m := by
  have h := vectorPlan_cost_le
    (fun e => Charged.pay 2 (vectorFn Y (Fin.castAdd (2 * P.n + 2) e)).toNat)
    0 (fee := 2) (fun _ => le_rfl)
  unfold restrictPlan
  omega

/-- The actual integral recovery from a stored dyadic numerator. -/
def gridIntegralPlan (x : Euler.Input P.n P.m) (b : ℕ) (N : Vector ℤ P.redEdges) :
    Charged (Vector ℕ P.m) :=
  (P.redStoredPlan x).thenDo fun rx =>
    P.redCostPlan.thenDo fun cost =>
      (roundBitsPlan rx cost b N).thenDo P.restrictPlan

/-- The complete recovery budget, including the represented reduction
and final original-edge restriction. -/
def gridIntegralBudget (b : ℕ) : ℕ :=
  28 * P.redEdges + b * (roundPassBudget P.n P.redEdges + 1) + 5 * P.m

/-- Explicit near-linear bound in the original graph size and
denominator bit count. -/
-- Sketch: The reduced edge count is at most twice the original
-- edge-plus-vertex count plus two. Each pass has linear work.
theorem gridIntegralBudget_linear (b : ℕ) :
    P.gridIntegralBudget b ≤ 162 * (b + 1) * (P.n + P.m + 1) := by
  have hm : P.m ≤ P.redEdges := by unfold redEdges; omega
  have hn : P.n ≤ P.redEdges := by unfold redEdges; omega
  have h2 : 2 ≤ P.redEdges := by unfold redEdges; omega
  have hpass : roundPassBudget P.n P.redEdges + 1 ≤ 81 * P.redEdges := by
    unfold roundPassBudget roundEvenBudget Euler.workBudget Euler.initCharge
      Euler.tickCharge Euler.tickBudget
    omega
  have hmul := Nat.mul_le_mul_left b hpass
  calc
    P.gridIntegralBudget b ≤ 81 * P.redEdges + b * (81 * P.redEdges) := by
      change 28 * P.redEdges + b * (roundPassBudget P.n P.redEdges + 1) +
        5 * P.m ≤ 81 * P.redEdges + b * (81 * P.redEdges)
      omega
    _ = 81 * (b + 1) * P.redEdges := by ring
    _ ≤ 162 * (b + 1) * (P.n + P.m + 1) := by
      have hsz : P.redEdges ≤ 2 * (P.n + P.m + 1) := by unfold redEdges; omega
      calc
        _ ≤ 81 * (b + 1) * (2 * (P.n + P.m + 1)) := Nat.mul_le_mul_left _ hsz
        _ = _ := by ring

/-- Executable recovery is linear in graph size per denominator bit. -/
-- Sketch: Compose the charged materializations, bit passes and restriction.
theorem gridIntegralPlan_cost (x : Euler.Input P.n P.m) (b : ℕ)
    (N : Vector ℤ P.redEdges) :
    (P.gridIntegralPlan x b N).cost ≤ P.gridIntegralBudget b := by
  have h1 := P.redStoredPlan_cost x
  have h2 := P.redCostPlan_cost
  have h3 := roundBitsPlan_cost (P.redStoredPlan x).value P.redCostPlan.value b N
  have h4 := P.restrictPlan_cost
    (roundBitsPlan (P.redStoredPlan x).value P.redCostPlan.value b N).value
  simp only [gridIntegralPlan, Charged.thenDo_cost, gridIntegralBudget]
  omega

/-- The reduced integer-cost sum is exactly the auxiliary sum. -/
-- Sketch: Split the edge sum at the original-edge count.
theorem redCostInt_sum (Y : Fin P.redEdges → ℤ) :
    (∑ e, P.redCostInt e * Y e) =
      ∑ k : Fin (2 * P.n + 2), Y (Fin.natAdd P.m k) := by
  rw [Fin.sum_univ_add]
  simp [redCostInt]

/-- The actual recovered witness is a feasible original integral
flow with the requested value. -/
-- Sketch: Apply binary rounding to the stored graph and costs.
-- Its integral reduced output has the desired bounds and demand,
-- and total auxiliary sum below one. Use flow_of_integral, whose
-- restriction is exactly the executable restriction scan.
theorem gridIntegralPlan_correct (x : Euler.Input P.n P.m) (hx : storedGraph x = P.G)
    (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (b : ℕ) (N : Vector ℤ P.redEdges)
    (hlo : ∀ e, 0 ≤ vectorFn N e)
    (hhi : ∀ e, vectorFn N e ≤ (2 : ℤ) ^ b * P.redHi F e)
    (hin : ∀ v, P.redGraph.inflow (vectorFn N) v = (2 : ℤ) ^ b * P.demandInt F v)
    (hc : ∑ k : Fin (2 * P.n + 2), vectorFn N (Fin.natAdd P.m k) < (2 : ℤ) ^ b) :
    let f := vectorFn (P.gridIntegralPlan x b N).value
    P.IsFlow f ∧ P.value f = F := by
  let rx := (P.redStoredPlan x).value
  let cost := P.redCostPlan.value
  let Y := (roundBitsPlan rx cost b N).value
  have hG : storedGraph rx = P.redGraph := P.redStoredPlan_graph x hx
  have hC : vectorFn cost = P.redCostInt := P.redCostPlan_value
  obtain ⟨hyb, hyin, hyc⟩ := roundBitsPlan_correct rx cost (fun _ => 0)
    (P.redHi F) (P.demandInt F) b N (fun e => by simpa using hlo e) hhi
    (fun v => by rw [hG]; exact hin v)
  change ∀ e, 0 ≤ vectorFn Y e ∧ vectorFn Y e ≤ P.redHi F e at hyb
  change (storedGraph rx).inflow (vectorFn Y) = P.demandInt F at hyin
  rw [hG] at hyin
  change (2 : ℤ) ^ b * (∑ e, vectorFn cost e * vectorFn Y e) ≤
    ∑ e, vectorFn cost e * vectorFn N e at hyc
  rw [hC, P.redCostInt_sum, P.redCostInt_sum] at hyc
  have hsum : (∑ k : Fin (2 * P.n + 2), vectorFn Y (Fin.natAdd P.m k)) < 1 := by
    have hp : (0 : ℤ) < (2 : ℤ) ^ b := by positivity
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_one] at hh
    exact (not_lt_of_ge (hh.trans hyc)) hc
  have hfeas : (P.reduced F hcap).Feasible (fun e => ((vectorFn Y e : ℤ) : ℝ)) := by
    constructor
    · intro e
      change (0 : ℝ) ≤ ((vectorFn Y e : ℤ) : ℝ) ∧
        ((vectorFn Y e : ℤ) : ℝ) ≤ (P.reduced F hcap).upper e
      rw [P.reduced_upper_int F hcap]
      exact ⟨by exact_mod_cast (hyb e).1, by exact_mod_cast (hyb e).2⟩
    · intro v
      change P.redGraph.inflow (fun e => ((vectorFn Y e : ℤ) : ℝ)) v =
        (P.reduced F hcap).demand v
      rw [P.reduced_demand_int F hcap]
      have hh := inflow_grid P.redGraph (vectorFn Y) 1 v
      simp only [div_one] at hh
      rw [hh, congrFun hyin v]
  have hsumR : (∑ k : Fin (2 * P.n + 2), ((vectorFn Y (Fin.natAdd P.m k) : ℤ) : ℝ)) < 1 :=
    by exact_mod_cast hsum
  have hflow := P.flow_of_integral F hcap (vectorFn Y) hfeas hsumR
  simp only [gridIntegralPlan, Charged.thenDo_value, P.restrictPlan_value]
  exact hflow

/-- Recover the actual witness from a feasible grid exit of
reduced objective below one half. The supplied numerator vector
is the represented exit numerator. -/
-- Sketch: Clear the positive dyadic denominator in the feasible
-- box, inflow and cost inequalities, then invoke executable recovery.
theorem gridIntegralPlan_of_solution (x : Euler.Input P.n P.m)
    (hx : storedGraph x = P.G) (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    (b : ℕ) (N : Vector ℤ P.redEdges) {f : Fin P.redEdges → ℝ}
    (hgrid : ∀ e, f e = ((vectorFn N e : ℤ) : ℝ) / 2 ^ b)
    (hf : (P.reduced F hcap).Feasible f)
    (hcost : (P.reduced F hcap).objective f < 1 / 2) :
    let y := vectorFn (P.gridIntegralPlan x b N).value
    P.IsFlow y ∧ P.value y = F := by
  have hμ : (0 : ℝ) < 2 ^ b := by positivity
  have hlo (e : Fin P.redEdges) : 0 ≤ vectorFn N e := by
    have h := (hf.1 e).1
    change (0 : ℝ) ≤ f e at h
    rw [hgrid e, le_div_iff₀ hμ, zero_mul] at h
    exact_mod_cast h
  have hhi (e : Fin P.redEdges) : vectorFn N e ≤ (2 : ℤ) ^ b * P.redHi F e := by
    have h := (hf.1 e).2
    rw [hgrid, P.reduced_upper_int, div_le_iff₀ hμ] at h
    exact_mod_cast (by simpa [mul_comm] using h :
      ((vectorFn N e : ℤ) : ℝ) ≤ (2 : ℝ) ^ b * (P.redHi F e : ℝ))
  have hin (v : Fin P.n) : P.redGraph.inflow (vectorFn N) v =
      (2 : ℤ) ^ b * P.demandInt F v := by
    have h := hf.2 v
    change P.redGraph.inflow f v = (P.reduced F hcap).demand v at h
    rw [funext hgrid, inflow_grid, P.reduced_demand_int] at h
    have hh := (div_eq_iff hμ.ne').mp h
    exact_mod_cast (by simpa [mul_comm] using hh :
      ((P.redGraph.inflow (vectorFn N) v : ℤ) : ℝ) =
        (2 : ℝ) ^ b * (P.demandInt F v : ℝ))
  have hc : (∑ k : Fin (2 * P.n + 2), vectorFn N (Fin.natAdd P.m k)) < (2 : ℤ) ^ b := by
    rw [P.objective_eq] at hcost
    simp_rw [hgrid] at hcost
    rw [← Finset.sum_div, div_lt_iff₀ hμ] at hcost
    have hh : (∑ k : Fin (2 * P.n + 2), ((vectorFn N (Fin.natAdd P.m k) : ℤ) : ℝ)) <
        (2 : ℝ) ^ b := by linarith
    exact_mod_cast hh
  exact P.gridIntegralPlan_correct x hx F hcap b N hlo hhi hin hc

end BlockFlow.MaxFlow.Input
