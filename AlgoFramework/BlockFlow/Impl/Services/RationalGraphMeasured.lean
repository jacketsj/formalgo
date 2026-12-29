import BlockFlow.Impl.Services.RationalGraph
import BlockFlow.Impl.Hierarchy.RationalReliable
import BlockFlow.Impl.Hierarchy.RoundedFullMeasure
import BlockFlow.Impl.Level.RationalSignsMeasure

/-!
# Eager finite graph service and meter

Materialize the scaled input once, then execute the measured rounded
hierarchy. Both the structural passes and the exact rational queries
are counted. The only external requests are uniform sign tapes.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling

variable {n m : ℕ}

/-- Actual graph scaling plan: construct the public dyadic scale
and allocate a vector of scaled capacities, each formed once. -/
def rationalScalePlan (w : Fin m → ℚ) (ell : ℕ) : Charged (Vector ℚ m) :=
  let z := dyadicPlan (25 * ell)
  ⟨Vector.ofFn (fun e => (z.value : ℚ) * w e), z.cost + 4 * m + 4⟩

-- Sketch: The charged power computes the same dyadic factor.
theorem rationalScalePlan_value (w : Fin m → ℚ) (ell : ℕ) :
    Method.readVector (rationalScalePlan w ell).value =
      fun e => (2 : ℚ) ^ (25 * ell) * w e := by
  funext e
  simp [rationalScalePlan, Method.readVector, (dyadicPlan_spec _).1]

/-- Execute the eager rounded finite hierarchy on the materialized
capacities and retain both structural and arithmetic-query counts. -/
def finiteGraphMeasuredM (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method Level.SignRet (Option (Family n) × ℕ) := do
  let envelope := dyadicPlan (35 * ell)
  let B := envelope.value
  if n ≤ B ∧ m ≤ B then
    let plan := rationalScalePlan w ell
    let out ← Level.rationalSignsMeasured (roundedFullMeasuredBuilderM
      (fun D z => pure (gridFloorRat D z)) G (Method.readVector plan.value) B (a + 1))
    match out with
    | none => pure (none, plan.cost + envelope.cost + 8)
    | some ((f,cost),q) => pure (f, cost + q + plan.cost + envelope.cost + 8)
  else pure (none, envelope.cost + 8)

/-- The executable sign-only graph provider discards the local meter. -/
def finiteGraphEagerM (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method Level.SignRet (Option (Family n)) :=
  Prod.fst <$> finiteGraphMeasuredM G w ell a

-- Sketch: Remove the query meter and the structural meter, then
-- replace the materialized scaled capacity accessor by its value.
theorem finiteGraphEagerM_eq (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    finiteGraphEagerM G w ell a = finiteGraphM G w ell a := by
  unfold finiteGraphEagerM finiteGraphMeasuredM finiteGraphM
  simp only [(dyadicPlan_spec _).1, Online.bound]
  by_cases h : n ≤ 2 ^ (35 * ell) ∧ m ≤ 2 ^ (35 * ell)
  · rw [if_pos h, if_pos h]
    simp only [← bind_pure_comp, bind_assoc]
    let p := roundedFullMeasuredBuilderM (fun D z => pure (gridFloorRat D z)) G
      (Method.readVector (rationalScalePlan w ell).value) (Online.bound ell) (a + 1)
    change _ = (Level.rationalSigns
      (roundedBuilderRat G (fun e => 2 ^ (25 * ell) * w e) (Online.bound ell) (a + 1))
      >>= fun y => pure y.join)
    have hr : Prod.fst <$> p =
        roundedBuilderRat G (fun e => 2 ^ (25 * ell) * w e) (Online.bound ell) (a + 1) := by
      unfold p roundedBuilderRat
      rw [roundedFullMeasuredBuilderM_value, rationalScalePlan_value]
    rw [← hr, ← bind_pure_comp, Level.rationalSigns_bind]
    unfold Level.signBind
    rw [← Level.rationalSignsMeasured_value p]
    simp only [← bind_pure_comp, bind_assoc]
    change (Level.rationalSignsMeasured p >>= _) = (Level.rationalSignsMeasured p >>= _)
    congr 1
    funext out
    cases out with
    | none => rfl
    | some out => cases out; rfl
  · simp [h]

/-- Both structural and rational operation counts are covered by
the public polynomial, with a linear input scaling pass. -/
def finiteGraphWorkPolynomial (ell a : ℕ) : ℕ :=
  let B := Online.bound ell
  roundedFullHierarchyStructuralPolynomial B (a + 1) + hierarchyPolynomial B (a + 1)
    + (120 * ell + 18)

-- Sketch: For every successful interpreter terminal, the measured
-- structural and arithmetic accounts hold. The scale's charge is
-- affine in input size. Unsupported arithmetic also returns a
-- bounded meter (the reliability link guarantees its absence).
theorem finiteGraphMeasuredM_work (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    (finiteGraphMeasuredM G w ell a).Ensures (fun out =>
      out.2 ≤ finiteGraphWorkPolynomial ell a * (1 + n + 2 * m)) := by
  unfold finiteGraphMeasuredM
  simp only [(dyadicPlan_spec _).1, (dyadicPlan_spec _).2]
  by_cases h : n ≤ 2 ^ (35 * ell) ∧ m ≤ 2 ^ (35 * ell)
  · rw [if_pos h]
    let B := Online.bound ell
    let plan := rationalScalePlan w ell
    let round := fun D z => (pure (gridFloorRat D z) : Method (OpRet ℚ) ℚ)
    let p := roundedFullMeasuredBuilderM round G (Method.readVector plan.value) B (a + 1)
    let S := roundedFullHierarchyStructuralPolynomial B (a + 1)
    let Q := hierarchyPolynomial B (a + 1)
    let mass := 1 + n + 2 * m
    have hs : p.Ensures (fun out => out.2 ≤ S * mass) :=
      roundedFullMeasuredBuilderM_work round G _ B (a + 1) h.1 h.2
    have hq' := roundedBuilderM_within round G (Method.readVector plan.value) B (a + 1)
      1 (fun _ _ => Method.within_pure _ _) h.1 h.2
    have hq : p.Within (Level.queryFee 1) (Q * mass) := by
      apply (Method.within_map_iff p Prod.fst _ _).mp
      rw [show Prod.fst <$> p = roundedBuilderM round G (Method.readVector plan.value) B (a+1)
        from roundedFullMeasuredBuilderM_value round G _ _ _]
      exact hq'
    have hp : plan.cost + (2 * (35 * ell) + 1) + 8 ≤ (120 * ell + 18) * mass := by
      simp only [plan, rationalScalePlan, (dyadicPlan_spec _).2, mass]
      have h := Nat.mul_le_mul_left (120 * ell + 18) (show 1 ≤ 1 + n + 2*m by omega)
      rw [Nat.mul_comm 2] at *
      nlinarith
    have hm := Level.rationalSignsMeasured_accounts p _ (hq.and_ensures hs)
    rw [Method.ensures_bind]
    refine hm.weaken ?_
    intro out hout
    cases out with
    | none =>
      apply (Method.ensures_pure _ _).mpr
      unfold finiteGraphWorkPolynomial
      change plan.cost + (2 * (35 * ell) + 1) + 8 ≤ (S + Q + (120 * ell + 18)) * mass
      rw [Nat.add_mul]
      omega
    | some out =>
      apply (Method.ensures_pure _ _).mpr
      obtain ⟨hy, hx⟩ := hout out.1 out.2 rfl
      unfold finiteGraphWorkPolynomial
      change out.1.2 + out.2 + plan.cost + (2 * (35 * ell) + 1) + 8 ≤ (S + Q + (120 * ell + 18)) * mass
      rw [Nat.add_mul, Nat.add_mul]
      omega
  · rw [if_neg h]
    apply (Method.ensures_pure _ _).mpr
    unfold finiteGraphWorkPolynomial
    have h : 1 ≤ 1 + n + 2*m := by omega
    let F := roundedFullHierarchyStructuralPolynomial (Online.bound ell) (a + 1) +
      hierarchyPolynomial (Online.bound ell) (a + 1) + (120 * ell + 18)
    change 2 * (35 * ell) + 1 + 8 ≤ F * (1 + n + 2*m)
    exact (show 2 * (35 * ell) + 1 + 8 ≤ F by dsimp [F]; omega).trans
      (by simpa using Nat.mul_le_mul_left F h)

-- Sketch: Apply the linked graph theorem after erasing the meter.
theorem finiteGraphEager_almost (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ)
    (hB : 1 ≤ Online.bound ell) (hn : n ≤ Online.bound ell) (hm : m ≤ Online.bound ell)
    (hc : ∀ e, 1 ≤ (2 : ℚ) ^ (25 * ell) * w e)
    (hcap : ∀ e, (2 : ℚ) ^ (25 * ell) * w e ≤ (Online.bound ell : ℚ) + 1) :
    Almost ((finiteGraphEagerM G w ell a).interpret Level.signProvide)
      (Constructed G (fun e => (w e : ℝ)) (Online.bound ell) (a + 1))
      (ENNReal.ofReal (1 / ((Online.bound ell : ℝ) + 1) ^ (a + 1))) := by
  rw [finiteGraphEagerM_eq]
  exact finiteGraph_almost_of_fair G w ell a (fairLink _ _) hB hn hm hc hcap

end BlockFlow.Impl.Services
