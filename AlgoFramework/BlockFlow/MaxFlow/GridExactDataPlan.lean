import BlockFlow.MaxFlow.GridIntegralPlan
import BlockFlow.Gen.GridCertificate.IntegerPlan

/-!
# L7: exact stored data for a decision grid exit

Given the stored original endpoints and integral capacities,
construct the reduced endpoints, capacities, 0/1 costs,
common denominator, shifted-demand numerator and zero lower
numerator. Compute the large auxiliary capacity using a
single charged capacity sum, before filling the reduced
capacity vector. All arithmetic is exact integer arithmetic.
The rounded blend and anchored price vectors are the two
remaining grid-provider inputs.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Gen.BinaryRounding Finset

variable (P : Input)

/-- Exact denominator construction by b charged doublings. -/
def powerTwoPlan : ℕ → Charged ℕ
  | 0 => Charged.pay 1 1
  | b + 1 => (powerTwoPlan b).thenDo fun q => Charged.pay 2 (q + q)

/-- The charged doubling loop computes exactly 2^b. -/
-- Sketch: Induct over the chosen exponent.
@[simp] theorem powerTwoPlan_value (b : ℕ) : (powerTwoPlan b).value = 2 ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [powerTwoPlan, ih, pow_succ, Nat.mul_two]

/-- The denominator computation has linear work in its bit count. -/
-- Sketch: Every doubling is charged once.
@[simp] theorem powerTwoPlan_cost (b : ℕ) : (powerTwoPlan b).cost = 2 * b + 1 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [powerTwoPlan, ih, Nat.mul_succ]

/-- Sum the represented original capacities in a charged edge scan. -/
def capSumFold (cap : Vector ℕ P.m) : List (Fin P.m) → ℕ → Charged ℕ
  | [], s => Charged.free s
  | e :: es, s => (Charged.pay 3 (s + vectorFn cap e)).thenDo (capSumFold cap es)

/-- The charged capacity fold computes the enumerated capacity sum. -/
-- Sketch: Induct on the edge enumeration.
theorem capSumFold_value (cap : Vector ℕ P.m) (es : List (Fin P.m)) (s : ℕ) :
    (P.capSumFold cap es s).value = s + (es.map (vectorFn cap)).sum := by
  induction es generalizing s with
  | nil => simp [capSumFold]
  | cons e es ih => simp [capSumFold, ih, Nat.add_assoc]

/-- The capacity fold pays per enumerated edge. -/
-- Sketch: Sum the fixed local charge over the recursion.
theorem capSumFold_cost (cap : Vector ℕ P.m) (es : List (Fin P.m)) (s : ℕ) :
    (P.capSumFold cap es s).cost = 3 * es.length := by
  induction es generalizing s with
  | nil => simp [capSumFold]
  | cons e es ih => simp [capSumFold, ih, Nat.mul_succ, Nat.add_comm]

/-- Complete charged represented-capacity sum. -/
def capSumPlan (cap : Vector ℕ P.m) : Charged ℕ :=
  P.capSumFold cap (List.finRange P.m) 0

/-- The actual scan agrees with the reduced model's capacity sum. -/
-- Sketch: Replace the list enumeration by the finite edge set.
theorem capSumPlan_value (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) :
    (P.capSumPlan cap).value = P.capSum := by
  rw [capSumPlan, P.capSumFold_value, zero_add,
    ← List.sum_toFinset _ (List.nodup_finRange P.m)]
  simp [capSum, hc]

/-- The capacity sum uses linear original-edge work. -/
-- Sketch: The complete enumeration contains m entries.
@[simp] theorem capSumPlan_cost (cap : Vector ℕ P.m) :
    (P.capSumPlan cap).cost = 3 * P.m := by
  simp [capSumPlan, capSumFold_cost]

/-- The reduced integral upper-bound vector, with the auxiliary
upper bound computed just once before materialization. -/
def upperPlan (cap : Vector ℕ P.m) (F : ℕ) : Charged (Vector ℤ P.redEdges) :=
  (P.capSumPlan cap).thenDo fun total =>
    (Charged.pay 6 (2 * (F + (P.n + 2) * (total + 2)))).thenDo fun ubig =>
      vectorPlan (fun e => Charged.pay 5
        (Fin.addCases (fun i => ((vectorFn cap i : ℕ) : ℤ)) (fun _ => (ubig : ℤ)) e)) 0

/-- Actual reduced upper bounds agree with the integral model. -/
-- Sketch: Substitute the computed capacity sum in Ubig and
-- use the vector materialization formula.
theorem upperPlan_value (cap : Vector ℕ P.m) (hc : vectorFn cap = P.cap) (F : ℕ) :
    vectorFn (P.upperPlan cap F).value = P.redHi F := by
  funext e
  simp [upperPlan, vectorPlan_value, vectorFn, P.capSumPlan_value cap hc, redHi, Ubig, ← hc]

/-- Reduced upper-bound construction charges the single
original cap sum, auxiliary-bound arithmetic and one fill pass. -/
-- Sketch: Apply the generic charged vector fill bound.
theorem upperPlan_cost (cap : Vector ℕ P.m) (F : ℕ) :
    (P.upperPlan cap F).cost ≤ 3 * P.m + 6 + 8 * P.redEdges := by
  let ubig := 2 * (F + (P.n + 2) * ((P.capSumPlan cap).value + 2))
  have h := vectorPlan_cost_le (fun e : Fin P.redEdges => Charged.pay 5
    (Fin.addCases (fun i => ((vectorFn cap i : ℕ) : ℤ)) (fun _ => (ubig : ℤ)) e))
      (0 : ℤ) (fee := 5) (fun _ => le_rfl)
  simp only [upperPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value, capSumPlan_cost]
  change 3 * P.m + (6 + (vectorPlan _ 0).cost) ≤ _
  dsimp only [ubig] at h
  unfold redEdges at *
  omega

/-- Exact shifted-demand numerators over the common denominator. -/
def demandPlan (μ F : ℕ) : Charged (Vector ℤ P.n) :=
  vectorPlan (fun v => Charged.pay 5 ((μ : ℤ) * P.demandInt F v)) 0

/-- The represented demand numerator equals the scaled integral
demand of the reduction. -/
-- Sketch: Substitute the indexed materialization equality.
theorem demandPlan_value (μ F : ℕ) :
    vectorFn (P.demandPlan μ F).value = fun v => (μ : ℤ) * P.demandInt F v := by
  funext v
  simp [demandPlan, vectorPlan_value, vectorFn]

/-- The demand construction is one charged vertex pass. -/
-- Sketch: Every source/sink check, sign and scaling uses a
-- fixed number of integer operations.
theorem demandPlan_cost (μ F : ℕ) : (P.demandPlan μ F).cost ≤ 8 * P.n := by
  have h := vectorPlan_cost_le (fun v => Charged.pay 5 ((μ : ℤ) * P.demandInt F v))
    0 (fee := 5) (fun _ => le_rfl)
  unfold demandPlan
  omega

/-- All exact integer and represented graph inputs to the
decision's grid repair and certificate evaluation. -/
structure ExactGridData where
  graph : Library.Euler.Input P.n P.redEdges
  denom : ℕ
  demand : Vector ℤ P.n
  lower : Vector ℤ P.redEdges
  upper : Vector ℤ P.redEdges
  cost : Vector ℤ P.redEdges

/-- The charged exact-data construction, independent of the two
rounded numerical input vectors. -/
def gridDataPlan (orig : Library.Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F b : ℕ) :
    Charged P.ExactGridData :=
  (P.redStoredPlan orig).thenDo fun graph =>
    (powerTwoPlan b).thenDo fun μ =>
      (P.demandPlan μ F).thenDo fun D =>
        (Charged.pay P.redEdges (Vector.replicate P.redEdges (0 : ℤ))).thenDo fun L =>
          (P.upperPlan cap F).thenDo fun U =>
            P.redCostPlan.thenDo fun c =>
              Charged.pay 1 ⟨graph, μ, D, L, U, c⟩

/-- Exact mathematical meaning of all returned data. -/
structure ExactGridData.Rep (F b : ℕ) (a : P.ExactGridData) : Prop where
  graph : storedGraph a.graph = P.redGraph
  denom : a.denom = 2 ^ b
  demand : vectorFn a.demand = fun v => (2 : ℤ) ^ b * P.demandInt F v
  lower : vectorFn a.lower = fun _ => 0
  upper : vectorFn a.upper = P.redHi F
  cost : vectorFn a.cost = P.redCostInt

/-- The actual exact-data plan represents the reduction and
its integer grid. -/
-- Sketch: Compose the graph, denominator, demand, upper and
-- cost materialization equalities.
theorem gridDataPlan_correct (orig : Library.Euler.Input P.n P.m)
    (cap : Vector ℕ P.m) (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    (F b : ℕ) : ExactGridData.Rep P F b (P.gridDataPlan orig cap F b).value := by
  constructor
  · exact P.redStoredPlan_graph orig ho
  · exact powerTwoPlan_value b
  · simp [gridDataPlan, demandPlan_value, Nat.cast_pow]
  · funext e
    simp [gridDataPlan, vectorFn]
  · exact P.upperPlan_value cap hc F
  · exact P.redCostPlan_value

/-- The exact-data construction has linear graph work plus the
denominator bit count. -/
def gridDataBudget (b : ℕ) : ℕ := 37 * P.redEdges + 3 * P.m + 8 * P.n + 2 * b + 8

/-- Every charged exact data allocation and arithmetic scan
fits the explicit common budget. -/
-- Sketch: Sum the six construction work bounds.
theorem gridDataPlan_cost (orig : Library.Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F b : ℕ) : (P.gridDataPlan orig cap F b).cost ≤ P.gridDataBudget b := by
  have h1 := P.redStoredPlan_cost orig
  have h2 := P.demandPlan_cost (2 ^ b) F
  have h3 := P.upperPlan_cost cap F
  have h4 := P.redCostPlan_cost
  simp only [gridDataPlan, Charged.thenDo_cost, powerTwoPlan_cost, powerTwoPlan_value,
    Charged.pay_cost, gridDataBudget]
  omega

end BlockFlow.MaxFlow.Input
