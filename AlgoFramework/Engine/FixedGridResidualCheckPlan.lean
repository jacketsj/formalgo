import Engine.FixedGridResidualMetric
import Engine.FixedGridEquation

/-!
# Staged machine implementation of the residual scan

Both comparisons are scalar branches. The primal check forms the
affine denominator first and rejects before the signed barrier
quotient when the denominator is too small. The mathematical checker
has the same Boolean observable, including at equality and on
malformed input.
-/

namespace Engine.FixedGrid.Residual

open Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control

/-- The residual comparison expressed as a branch over natural words. -/
def numeratorPlan : Algorithm (fun z : Parts × Nat => decide (absNumerator z.1 ≤ z.2)) :=
  (Algorithm.branch (fun z : Parts × Nat => absNumerator z.1 ≤ z.2)
    (Algorithm.act (fun _ => true)) (Algorithm.act (fun _ => false))).congr
      (fun z => by split <;> simp_all)

set_option maxHeartbeats 2000000 in
-- Unfold the composed signed-numerator computation for its source equality.
def pricePlanStaged : Algorithm priceAccept :=
  let hd := (Dyadic.forwardPlan.first PriceInput).prepare
    (fun x : PriceInput => ((x.1,x.2.2.2.1),x))
  (hd.thenDo (numeratorPlan.prepare (fun z : Parts × PriceInput =>
    (priceWithH z.2 z.1,z.2.2.2.2.2.2)))).congr (fun _ => rfl)

def barrierArgs (x : PrimalInput) : Equation.EvalInput :=
  (x.1,(add x.2.2.2.1 x.2.2.2.2.1,x.2.2.2.2.1,(x.1,0),x.2.2.1,(0,0)),
    x.2.2.2.2.2.1)

private def postBarrier (x : PrimalInput) (h b : Parts) : Parts :=
  add (sub (scale x.1 b) x.2.2.2.2.2.2.1) (rawMul x.2.1 h)

set_option maxHeartbeats 2000000 in
-- Unfold the composed H and fraction computations for the source equality.
/-- Only invoked after the guard has passed. Keep H and the rounded
barrier value in scalar slots before comparing their residual. -/
def positivePrimalPlan : Algorithm
    (fun x : PrimalInput => decide (absNumerator (primalRaw x) ≤ x.2.2.2.2.2.2.2.2)) :=
  let hd := ((Dyadic.forwardPlan.first PrimalInput).prepare
    (fun x : PrimalInput => ((x.1,x.2.2.2.2.2.1),x)))
  let barrierPlan := (Equation.fractionPlan.first (Parts × PrimalInput)).prepare
    (fun z : Parts × PrimalInput => (barrierArgs z.2,z))
  ((hd.thenDo barrierPlan).thenDo
    (numeratorPlan.prepare (fun z : Parts × (Parts × PrimalInput) =>
      (postBarrier z.2.2 z.2.1 z.1,z.2.2.2.2.2.2.2.2.2.2)))).congr (fun _ => rfl)

/-- The signed denominator is already in two scalar slots when its
natural-word comparison is performed. -/
def primalPlanStaged : Algorithm primalAccept :=
  let prep := Algorithm.act (fun x : PrimalInput => (denom x,x))
  let guard := Algorithm.branch
    (fun z : Parts × PrimalInput => z.2.2.2.2.2.2.2.2.1+z.1.2 ≤ z.1.1)
    (positivePrimalPlan.prepare (fun z : Parts × PrimalInput => z.2))
    (Algorithm.act (fun _ => false))
  (prep.thenDo guard).congr (fun x => by
    unfold primalAccept denomAccept FixedGrid.le
    simp only [Nat.zero_add]
    split <;> simp_all)

theorem pricePlanStaged_cost_le (x : PriceInput) :
    pricePlanStaged.cost x ≤ priceWork x + 4 := by
  have h := Price.hWork_bound x.1 x.2.2.2.1
  change 1+Dyadic.forwardPlan.cost (x.1,x.2.2.2.1)+(1+2) ≤ _
  unfold priceWork
  omega

theorem primalPlanStaged_cost_le (x : PrimalInput) :
    primalPlanStaged.cost x ≤ primalWork x + 12 := by
  have h := Price.hWork_bound x.1 x.2.2.2.2.2.1
  change 1+(1+max (1+(1+Dyadic.forwardPlan.cost (x.1,x.2.2.2.2.2.1)+(1+3)+(1+2))) 1) ≤ _
  unfold primalWork
  omega

def checkPricePlanStaged :
    Algorithm (fun z : CheckInput × Bool × Nat => checkPrice z.1 z.2.1 z.2.2) :=
  ((pricePlanStaged.first Bool).prepare (fun z : CheckInput × Bool × Nat =>
    (priceArgs z.1 z.2.2,z.2.1))).map (fun z => z.2 && z.1)

def checkPrimalPlanStaged :
    Algorithm (fun z : CheckInput × Bool × Nat => checkPrimal z.1 z.2.1 z.2.2) :=
  let rows := ((rowDotPlan.first PrimalContext).prepare (fun f : PrimalFrame =>
    (rowArgs f,primalContext f))).prepare (fun z : CheckInput × Nat => primalFrame z.1 z.2)
  let localPlan := rows.thenDo
    (primalPlanStaged.prepare (fun z : Parts × PrimalContext => primalArgs z.2 z.1))
  ((localPlan.first Bool).prepare (fun z : CheckInput × Bool × Nat =>
    ((z.1,z.2.2),z.2.1))).map (fun z => z.2 && z.1)

theorem checkPricePlanStaged_cost_le (z : CheckInput × Bool × Nat) :
    checkPricePlanStaged.cost z ≤ priceFee z.1 z.2.2 + 4 := by
  have h := pricePlanStaged_cost_le (priceArgs z.1 z.2.2)
  change 1+pricePlanStaged.cost (priceArgs z.1 z.2.2)+1 ≤ _
  unfold priceFee
  omega

theorem checkPrimalPlanStaged_cost_le (z : CheckInput × Bool × Nat) :
    checkPrimalPlanStaged.cost z ≤ primalFee z.1 z.2.2 + 12 := by
  let f := primalFrame z.1 z.2.2
  have h := primalPlanStaged_cost_le (primalAt z.1 z.2.2)
  change 1+(1+(1+rowDotPlan.cost (rowArgs f))+
    (1+primalPlanStaged.cost (primalAt z.1 z.2.2)))+1 ≤ _
  rw [rowDotPlan_cost]
  have he : (rowArgs f).2.2.2 = rowCount z.1.1 z.2.2 := rfl
  rw [he]
  unfold primalFee
  omega

def scanPricesPlanStaged := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.2.2.length) checkPrice checkPricePlanStaged
  (fun x j => priceFee x j + 4) checkPricePlanStaged_cost_le

def scanPrimalsPlanStaged := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.1.length) checkPrimal checkPrimalPlanStaged
  (fun x i => primalFee x i + 12) checkPrimalPlanStaged_cost_le

def allChecksPlanStaged : Algorithm allChecks :=
  ((scanPricesPlanStaged.prepare (fun x : CheckInput => (x,true))).thenDo
    scanPrimalsPlanStaged).map Prod.snd

def checkPlanStaged : Algorithm check :=
  Algorithm.branch (fun x : CheckInput => x.2.2.2.1 ≤ x.2.2.1.2.2)
    (Algorithm.act (fun _ => false)) allChecksPlanStaged

/-- Cost of the extra scalar guard and branch stages. -/
def checkWorkStaged (x : CheckInput) : Nat :=
  checkWork x + 4*x.1.2.2.length + 12*x.1.1.length

private theorem sum_added (is : List Nat) (f : Nat → Nat) (k : Nat) :
    (is.map fun i => f i + k + 3).sum =
      (is.map fun i => f i + 3).sum + k*is.length := by
  induction is with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_succ]; omega

theorem checkPlanStaged_cost_le (x : CheckInput) : checkPlanStaged.cost x ≤ checkWorkStaged x := by
  change 1+max 1 (1+(((List.range x.1.2.2.length).map
    (fun j => priceFee x j+4+3)).sum+3)+
    (((List.range x.1.1.length).map (fun i => primalFee x i+12+3)).sum+3)+1) ≤ _
  rw [sum_added, sum_added, List.length_range, List.length_range]
  unfold checkWorkStaged checkWork
  omega

instance checkWorkStagedGrowth : Growth checkWorkStaged := by
  unfold checkWorkStaged
  infer_instance

theorem checkWorkStaged_le_bits (x : CheckInput) {b : Nat} (hx : inputMetric x ≤ 2^b) :
    checkWorkStaged x ≤ 2*storedSupport x.1+x.1.2.2.length*(4*b+28)+x.1.1.length*(4*b+44)+9 := by
  have h := checkWork_le_bits x hx
  unfold checkWorkStaged
  simp only [Nat.mul_add] at h ⊢
  omega

end Engine.FixedGrid.Residual
