import BlockFlow.Impl.Fair.RowWork
import Engine.Library.RowMarksPlan

/-!
# Charged fixed-row crossing enumeration

Each incidence list is filtered onto the already built suffix, avoiding
an additional append pass. Paint and clear only the actual vertex row
using the shared charged membership plan.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack Finset

variable {n m L : ℕ} (G : Digraph n m)

/-- Select a list's entries onto an existing suffix. Each visited
element performs a constant-size endpoint lookup and insertion. -/
def selectOnto (p : Fin m → Bool) : List (Fin m) → List (Fin m) → Charged (List (Fin m))
  | [], acc => Charged.free acc
  | e :: es, acc => (selectOnto p es acc).thenDo fun out =>
    Charged.pay 4 (if p e then e :: out else out)

/-- The selected suffix agrees with filter followed by append. -/
-- Sketch: Induct over the list, splitting the current predicate.
theorem selectOnto_value (p : Fin m → Bool) (xs acc : List (Fin m)) :
    (selectOnto p xs acc).value = xs.filter p ++ acc := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [selectOnto, ih]; split <;> simp_all

/-- The selector visits every input entry once. -/
-- Sketch: Sum the fixed local charge.
theorem selectOnto_cost (p : Fin m → Bool) (xs acc : List (Fin m)) :
    (selectOnto p xs acc).cost = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [selectOnto, ih, Nat.mul_succ]

/-- Traverse the supplied row's outgoing and incoming lists onto the
already computed suffix. -/
def crossingRowPlanOnto (inc : Incidence G) (marked : Fin n → Bool) :
    List (Fin n) → List (Fin m) → Charged (List (Fin m))
  | [], acc => Charged.free acc
  | v :: vs, acc => (crossingRowPlanOnto inc marked vs acc).thenDo fun rest =>
      (selectOnto (fun e => !marked (G.tail e)) (inc.incoming v) rest).thenDo fun incoming =>
        (selectOnto (fun e => !marked (G.head e)) (inc.outgoing v) incoming).thenDo fun out =>
          Charged.pay 3 out

/-- The represented crossing list is unchanged by fusing appends. -/
-- Sketch: Apply both filter values and the induction hypothesis.
theorem crossingRowPlanOnto_value (inc : Incidence G) (marked : Fin n → Bool)
    (vs : List (Fin n)) (acc : List (Fin m)) :
    (crossingRowPlanOnto G inc marked vs acc).value = crossingRow G inc vs marked ++ acc := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [crossingRowPlanOnto, Charged.thenDo_value, selectOnto_value,
      Charged.pay_value, ih, crossingRow, List.flatMap_cons, crossingChunk, List.append_assoc]

/-- The row's charge is bounded by its vertices and its visited
incidence entries, including entries that do not cross the boundary. -/
-- Sketch: Add the outgoing and incoming filter allowances per vertex.
theorem crossingRowPlanOnto_cost (inc : Incidence G) (marked : Fin n → Bool)
    (vs : List (Fin n)) (acc : List (Fin m)) :
    (crossingRowPlanOnto G inc marked vs acc).cost =
      3 * vs.length + 4 * ((vs.map fun v =>
        (inc.outgoing v).length + (inc.incoming v).length).sum) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [crossingRowPlanOnto, Charged.thenDo_cost, selectOnto_cost, Charged.pay_cost,
      ih, List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_succ]
    omega

/-- Prepare the crossing lists with a single reusable marked scratch. -/
def rowDataPlan (inc : Incidence G) (rs : Vector (List (Fin n)) L) :
    Charged (RowData n m L) :=
  (RowMarks.tabulatePlan (Buckets.row rs)
    (fun i flags => crossingRowPlanOnto G inc flags (Buckets.row rs i) []) []).thenDo fun es =>
      Charged.pay 1 ⟨rs, es⟩

/-- The actual charged row preprocessing yields exactly the
previously certified sparse row structure. -/
-- Sketch: Substitute the charged row tabulation and crossing list.
theorem rowDataPlan_value (inc : Incidence G) (rs : Vector (List (Fin n)) L) :
    (rowDataPlan G inc rs).value = RowData.make G inc rs := by
  simp only [rowDataPlan, Charged.thenDo_value, Charged.pay_value,
    RowMarks.tabulatePlan_value, crossingRowPlanOnto_value, List.append_nil, RowData.make]

/-- Actual charged row preprocessing pays one shared scratch allocation,
one result table, and the represented vertex/incidence traversal fees.
The separately built incidence index is supplied to this plan. -/
-- Sketch: The row mark/clear allowance is four per vertex.
-- Crossing evaluation adds three per vertex and four per incidence.
theorem rowDataPlan_cost (inc : Incidence G) (rs : Vector (List (Fin n)) L) :
    let d := RowData.make G inc rs
    (rowDataPlan G inc rs).cost ≤
      n + 5 * L + 1 + 7 * d.vertexSize + 4 * d.incidenceVisits inc := by
  let fee := fun i : Fin L => 3 * (Buckets.row rs i).length +
    4 * (((Buckets.row rs i).map fun v => (inc.outgoing v).length + (inc.incoming v).length).sum)
  have h := RowMarks.tabulatePlan_cost (Buckets.row rs)
    (fun i flags => crossingRowPlanOnto G inc flags (Buckets.row rs i) []) [] fee
    (fun i flags => (crossingRowPlanOnto_cost G inc flags (Buckets.row rs i) []).le)
  simp only [rowDataPlan, Charged.thenDo_cost, Charged.pay_cost, RowData.vertexSize,
    RowData.incidenceVisits, RowData.make]
  dsimp only [fee] at h
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h ⊢
  omega

end BlockFlow.Impl.Fair
