import Engine.FixedGridResidualCheckPlan
import Engine.GridBracketFlagPlan

/-!
# Residual acceptance with an internal natural flag

The outward numerical residual test is unchanged. The running scan
and both comparison results occupy natural words, allowing an outer
retry controller to retain the entire mutable output alongside
a verdict without introducing a Boolean layout at that boundary.
-/

namespace Engine.FixedGrid.Residual
open Storage GridBracket

def checkFlag (x : CheckInput) : Nat := testFlag (check x)

theorem checkFlag_eq_one (x : CheckInput) : checkFlag x=1 ↔ check x=true := by
  unfold checkFlag testFlag
  cases check x <;> decide

theorem checkFlag_eq_zero (x : CheckInput) : checkFlag x=0 ↔ check x=false := by
  unfold checkFlag testFlag
  cases check x <;> decide

def numeratorFlagPlan : Algorithm (fun z : Parts × Nat => if absNumerator z.1 ≤ z.2 then 1 else 0) :=
  Algorithm.branch (fun z : Parts × Nat => absNumerator z.1 ≤ z.2)
    (Algorithm.act (fun _ => 1)) (Algorithm.act (fun _ => 0))

def priceFlagPlan : Algorithm (fun x : PriceInput => testFlag (priceAccept x)) :=
  let hd := (Dyadic.forwardPlan.first PriceInput).prepare
    (fun x : PriceInput => ((x.1,x.2.2.2.1),x))
  (hd.thenDo (numeratorFlagPlan.prepare (fun z : Parts × PriceInput =>
    (priceWithH z.2 z.1,z.2.2.2.2.2.2)))).congr
      (fun x => by unfold testFlag priceAccept priceRaw; simp)

private def postBarrier (x : PrimalInput) (h b : Parts) : Parts :=
  add (sub (scale x.1 b) x.2.2.2.2.2.2.1) (rawMul x.2.1 h)

set_option maxHeartbeats 2000000 in
-- Check the composed source equality for the two signed arithmetic calls.
def positivePrimalFlagPlan : Algorithm
    (fun x : PrimalInput => if absNumerator (primalRaw x) ≤ x.2.2.2.2.2.2.2.2 then 1 else 0) :=
  let hd := (Dyadic.forwardPlan.first PrimalInput).prepare
    (fun x : PrimalInput => ((x.1,x.2.2.2.2.2.1),x))
  let barrierPlan := (Equation.fractionPlan.first (Parts × PrimalInput)).prepare
    (fun z : Parts × PrimalInput => (barrierArgs z.2,z))
  ((hd.thenDo barrierPlan).thenDo
    (numeratorFlagPlan.prepare (fun z : Parts × (Parts × PrimalInput) =>
      (postBarrier z.2.2 z.2.1 z.1,z.2.2.2.2.2.2.2.2.2.2)))).congr (fun _ => rfl)

def primalFlagPlan : Algorithm (fun x : PrimalInput => testFlag (primalAccept x)) :=
  let prep := Algorithm.act (fun x : PrimalInput => (denom x,x))
  let guard := Algorithm.branch
    (fun z : Parts × PrimalInput => z.2.2.2.2.2.2.2.2.1+z.1.2 ≤ z.1.1)
    (positivePrimalFlagPlan.prepare (fun z : Parts × PrimalInput => z.2))
    (Algorithm.act (fun _ => 0))
  (prep.thenDo guard).congr (fun x => by
    unfold testFlag primalAccept denomAccept FixedGrid.le
    simp only [Nat.zero_add]
    split <;> simp_all)

theorem priceFlagPlan_cost_le (x : PriceInput) : priceFlagPlan.cost x ≤ priceWork x+4 :=
  pricePlanStaged_cost_le x

theorem primalFlagPlan_cost_le (x : PrimalInput) : primalFlagPlan.cost x ≤ primalWork x+12 :=
  primalPlanStaged_cost_le x

def checkPriceFlag (x : CheckInput) (b : Nat) (j : Nat) : Nat :=
  min b (testFlag (priceAccept (priceArgs x j)))

def checkPrimalFlag (x : CheckInput) (b : Nat) (i : Nat) : Nat :=
  min b (testFlag (primalAccept (primalAt x i)))

def checkPriceFlagPlan :
    Algorithm (fun z : CheckInput × Nat × Nat => checkPriceFlag z.1 z.2.1 z.2.2) :=
  ((priceFlagPlan.first Nat).prepare (fun z : CheckInput × Nat × Nat =>
    (priceArgs z.1 z.2.2,z.2.1))).map (fun z => min z.2 z.1)

def checkPrimalFlagPlan :
    Algorithm (fun z : CheckInput × Nat × Nat => checkPrimalFlag z.1 z.2.1 z.2.2) :=
  let rows := ((rowDotPlan.first PrimalContext).prepare (fun f : PrimalFrame =>
    (rowArgs f,primalContext f))).prepare (fun z : CheckInput × Nat => primalFrame z.1 z.2)
  let localPlan := rows.thenDo
    (primalFlagPlan.prepare (fun z : Parts × PrimalContext => primalArgs z.2 z.1))
  ((localPlan.first Nat).prepare (fun z : CheckInput × Nat × Nat =>
    ((z.1,z.2.2),z.2.1))).map (fun z => min z.2 z.1)

theorem checkPriceFlagPlan_cost_le (z : CheckInput × Nat × Nat) :
    checkPriceFlagPlan.cost z ≤ priceFee z.1 z.2.2+4 := by
  have h := priceFlagPlan_cost_le (priceArgs z.1 z.2.2)
  change 1+priceFlagPlan.cost (priceArgs z.1 z.2.2)+1 ≤ _
  unfold priceFee
  omega

theorem checkPrimalFlagPlan_cost_le (z : CheckInput × Nat × Nat) :
    checkPrimalFlagPlan.cost z ≤ primalFee z.1 z.2.2+12 := by
  let f := primalFrame z.1 z.2.2
  have h := primalFlagPlan_cost_le (primalAt z.1 z.2.2)
  change 1+(1+(1+rowDotPlan.cost (rowArgs f))+
    (1+primalFlagPlan.cost (primalAt z.1 z.2.2)))+1 ≤ _
  rw [rowDotPlan_cost]
  have he : (rowArgs f).2.2.2 = rowCount z.1.1 z.2.2 := rfl
  rw [he]
  unfold primalFee
  omega

def scanPricesFlagPlan := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.2.2.length) checkPriceFlag checkPriceFlagPlan
    (fun x j => priceFee x j+4) checkPriceFlagPlan_cost_le

def scanPrimalsFlagPlan := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.1.length) checkPrimalFlag checkPrimalFlagPlan
    (fun x i => primalFee x i+12) checkPrimalFlagPlan_cost_le

private theorem fold_flags (f : Nat → Bool) (xs : List Nat) (b : Bool) :
    xs.foldl (fun z i => min z (testFlag (f i))) (testFlag b) =
      testFlag (xs.foldl (fun z i => z && f i) b) := by
  have h (a c : Bool) : min (testFlag a) (testFlag c)=testFlag (a&&c) := by cases a <;> cases c <;> decide
  induction xs generalizing b with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,h,ih]

/-- The retained version keeps all original arrays in place across the
scan. Its flag is exactly the Boolean outward check's encoding. -/
def keepFlagPlan : Algorithm (fun x : CheckInput => (x,checkFlag x)) :=
  let scans := ((scanPricesFlagPlan.prepare (fun x : CheckInput => (x,1))).thenDo scanPrimalsFlagPlan)
  (Algorithm.branch (fun x : CheckInput => x.2.2.2.1 ≤ x.2.2.1.2.2)
    (Algorithm.act (fun x => (x,0))) scans).congr (by
      intro x
      apply Prod.ext
      · split <;> rfl
      · unfold checkFlag check
        split
        · rfl
        · change (List.range x.1.1.length).foldl (checkPrimalFlag x)
            ((List.range x.1.2.2.length).foldl (checkPriceFlag x) 1) = testFlag (allChecks x)
          unfold allChecks checkPrimalFlag checkPriceFlag checkPrimal checkPrice
          change (List.range x.1.1.length).foldl
              (fun b i => min b (testFlag (primalAccept (primalAt x i))))
                ((List.range x.1.2.2.length).foldl
                  (fun b j => min b (testFlag (priceAccept (priceArgs x j)))) (testFlag true)) = _
          rw [fold_flags,fold_flags])

def checkFlagPlan : Algorithm checkFlag := keepFlagPlan.map Prod.snd

theorem checkFlagPlan_cost_le (x : CheckInput) : checkFlagPlan.cost x ≤ checkWorkStaged x := by
  have h := checkPlanStaged_cost_le x
  change 1+max 1 (1+(((List.range x.1.2.2.length).map
    (fun j => priceFee x j+4+3)).sum+3)+
      (((List.range x.1.1.length).map (fun i => primalFee x i+12+3)).sum+3))+1 ≤ _
  change 1+max 1 (1+(((List.range x.1.2.2.length).map
    (fun j => priceFee x j+4+3)).sum+3)+
      (((List.range x.1.1.length).map (fun i => primalFee x i+12+3)).sum+3)+1) ≤ _ at h
  omega

theorem keepFlagPlan_cost_le (x : CheckInput) : keepFlagPlan.cost x ≤ checkWorkStaged x :=
  (Nat.le_add_right _ 1).trans (checkFlagPlan_cost_le x)

end Engine.FixedGrid.Residual
