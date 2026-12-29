import BlockFlow.MaxFlow.Bridge.Threshold

/-!
# Structural work of the seed bridge

The decoded seed table has five natural-number fields per reduced
edge. Convert the row list to an array once, share this array between
the five indexed vector fills, and initialize the exit mask. The
charges use the abstract structural convention of `vectorPlan`:
constant-size row copying, indexed access, field selection, scalar
conversion and vector writes. The subsequent setup also charges
the exact denominator doublings and demand computation.
These are structural work bounds; the physical representation and
word-RAM implementation of the decoder and these vectors are separate.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable (P : Input)

/-- Shared reduced vectors recovered from the seed table. -/
structure Materialized where
  graph : Euler.Input P.n P.redEdges
  upper : Vector ℤ P.redEdges
  costs : Vector ℤ P.redEdges
  numerators : Vector ℤ P.redEdges
  objective : ℤ

/-- Materialize the row array once, then fill each retained vector.
The conversion charge includes a fixed fee per five-field row.
Each endpoint entry pays for its lookup, projections and range guard.
The other entries pay for lookup, projection and natural-to-integer
conversion. The vector plan charges allocation and indexed writes. -/
def materializePlan (r : Result) : Charged (Materialized P) :=
  (Charged.pay (6 * r.1.length + 1) r.1.toArray).thenDo fun rows =>
    let f := fun i : ℕ => rows[i]?.getD (0, 0, 0, 0, 0)
    (vectorPlan (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).1))
      P.s).thenDo fun source =>
    (vectorPlan (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).2.1))
      P.s).thenDo fun target =>
    (vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.1 : ℤ))
      0).thenDo fun upper =>
    (vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.1 : ℤ))
      0).thenDo fun costs =>
    (vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.2 : ℤ))
      0).thenDo fun numerators =>
    Charged.pay (P.redEdges + 3)
      ⟨⟨source, target, Vector.replicate P.redEdges false⟩, upper, costs, numerators, r.2⟩

/-- The charged fills agree exactly with the indexed decoder,
including its total default for missing rows. -/
-- Sketch: Substitute the common materialization formula once per fill.
theorem materializePlan_value (r : Result) :
    (materializePlan P r).value =
      ⟨endpoints P (indexed r), upper P (indexed r), costs P (indexed r),
        numerators P (indexed r), (r.2 : ℤ)⟩ := by
  simp [materializePlan, vectorPlan_value, indexed, endpoints, upper, costs, numerators]

/-- The row copy is charged once and the five fills are linear in
the reduced edge count. -/
-- Sketch: Use the generic vector allocation and visit budget for
-- each fill, then add the mask and record construction charge.
theorem materializePlan_cost (r : Result) :
    (materializePlan P r).cost ≤ 6 * r.1.length + 50 * P.redEdges + 4 := by
  let f := indexed r
  have hs := vectorPlan_cost_le
    (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).1))
    P.s (fee := 8) (fun _ => le_rfl)
  have ht := vectorPlan_cost_le
    (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).2.1))
    P.s (fee := 8) (fun _ => le_rfl)
  have hu := vectorPlan_cost_le
    (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.1 : ℤ))
    0 (fee := 6) (fun _ => le_rfl)
  have hc := vectorPlan_cost_le
    (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.1 : ℤ))
    0 (fee := 6) (fun _ => le_rfl)
  have hn := vectorPlan_cost_le
    (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.2 : ℤ))
    0 (fee := 6) (fun _ => le_rfl)
  simp only [materializePlan, Charged.thenDo_cost, Charged.pay_value, Charged.pay_cost]
  change 6 * r.1.length + 1 +
    ((vectorPlan (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).1))
      P.s).cost +
    ((vectorPlan (fun e : Fin P.redEdges => Charged.pay 8 (Input.vertex P.s (f e.val).2.1))
      P.s).cost +
    ((vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.1 : ℤ)) 0).cost +
    ((vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.1 : ℤ)) 0).cost +
    ((vectorPlan (fun e : Fin P.redEdges => Charged.pay 6 ((f e.val).2.2.2.2 : ℤ)) 0).cost +
      (P.redEdges + 3)))))) ≤ _
  omega

/-- The machine's checked output has exactly one row per reduced edge. -/
theorem materializeReady_cost (F : ℕ) (hcap : ∀ e, 0 < P.cap e)
    {r : Result} (hr : Ready P F hcap r) :
    (materializePlan P r).cost ≤ 56 * P.redEdges + 4 := by
  have h := materializePlan_cost P r
  rw [hr.length] at h
  omega

/-- The compact input construction bounds the decoding work by
the original edge count, even with isolated input vertices. -/
theorem materializeNormalized_cost (F : ℕ) {r : Result}
    (hr : Ready P.normalized F P.normalized_positive r) :
    (materializePlan P.normalized r).cost ≤ 340 * (P.m + 1) := by
  have h := materializeReady_cost P.normalized F P.normalized_positive hr
  have hn := P.normalized_size
  unfold Input.redEdges at h
  have hm : P.normalized.m = P.m := rfl
  omega

end BlockFlow.MaxFlow.Seed

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable (P : Input)

/-- Fill the exact threshold data and starting numerator from the single
decoded table. The shared setup keeps the seed's bound and cost vectors. -/
def unpackSeedPlan (F bits grid : ℕ) (r : Seed.Result) :
    Charged (P.Setup × Vector ℤ P.redEdges × ℤ) :=
  (Seed.materializePlan P r).thenDo fun v =>
    (powerTwoPlan grid).thenDo fun den =>
    (P.demandPlan den F).thenDo fun demand =>
    Charged.pay (P.redEdges + 3)
      (⟨bits, ⟨v.graph, den, demand, Vector.replicate P.redEdges 0, v.upper, v.costs⟩⟩,
        v.numerators, v.objective)

/-- This charged materialization returns the exact data used by
`seededThreshold`. -/
-- Sketch: Substitute the vector fills while retaining the same denominator
-- and demand plans.
theorem unpackSeedPlan_value (F bits grid : ℕ) (r : Seed.Result) :
    (P.unpackSeedPlan F bits grid r).value =
      (P.unpackSetup F bits grid (Seed.indexed r), Seed.numerators P (Seed.indexed r),
        (r.2 : ℤ)) := by
  simp only [unpackSeedPlan, Charged.thenDo_value, Charged.pay_value,
    Seed.materializePlan_value, unpackSetup]

/-- Compose the shared seed-vector charge with the remaining exact
integer setup charges and zero lower-vector allocation. -/
theorem unpackSeedPlan_cost (F bits grid : ℕ) (r : Seed.Result) :
    (P.unpackSeedPlan F bits grid r).cost ≤
      6 * r.1.length + 51 * P.redEdges + 8 * P.n + 2 * grid + 8 := by
  have hm := Seed.materializePlan_cost P r
  have hd := P.demandPlan_cost (powerTwoPlan grid).value F
  simp only [unpackSeedPlan, Charged.thenDo_cost, Charged.pay_cost, powerTwoPlan_cost]
  omega

/-- On the checked compact instance, the bridge costs linear structural
work in the original edge count and denominator exponent. -/
theorem unpackSeedPlan_normalized_cost (F bits grid : ℕ) {r : Seed.Result}
    (hr : Seed.Ready P.normalized F P.normalized_positive r) :
    (P.normalized.unpackSeedPlan F bits grid r).cost ≤ 370 * (P.m + 1) + 2 * grid := by
  have h := P.normalized.unpackSeedPlan_cost F bits grid r
  rw [hr.length] at h
  have hn := P.normalized_size
  have hm : P.normalized.m = P.m := rfl
  unfold redEdges at h
  omega

end BlockFlow.MaxFlow.Input
