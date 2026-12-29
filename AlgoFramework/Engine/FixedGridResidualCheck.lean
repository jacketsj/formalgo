import Engine.FixedGridResidual
import Engine.IterationPlan

/-!
# Complete finite residual scan

Each price residual reads the maintained exact column dot. Each
primal residual scans only its original sparse row, accumulating a
signed numerator on the squared grid. The check also rejects a state
at the stopping norm cutoff and applies the outward denominator guard.
The scan allocates no additional dense residual vectors.
-/

namespace Engine.FixedGrid.Residual
open Engine.FixedGrid.Storage

/-- Shared sparse record and column arrays, row start and row count. -/
abbrev RowInput := List Entry × List ColumnState × Nat × Nat

def dotTerm (x : RowInput) (i : Nat) : Parts :=
  let e := Storage.read x.1 (x.2.2.1+i)
  rawMul e.2 (Storage.read x.2.1 e.1).1

def dotStep (x : RowInput) (s : Parts) (i : Nat) : Parts := add s (dotTerm x i)

def rowDot (x : RowInput) : Parts := (List.range x.2.2.2).foldl (dotStep x) (0,0)

def rowDotPlan : Algorithm rowDot :=
  (Algorithm.rangeFoldWith dotStep).prepare (fun x : RowInput => (x.2.2.2,x,(0,0)))

theorem rowDotPlan_cost (x : RowInput) : rowDotPlan.cost x=2*x.2.2.2+5 := by
  change 1+(2*x.2.2.2+3+1)=_
  omega

/-- Integer stopping norm threshold, affine denominator lower bound,
and residual upper bound, on their respective grids. -/
abbrev CheckControls := Nat × Nat × Nat
abbrev CheckInput := Static × Params × Storage.Dynamic × CheckControls

def priceArgs (x : CheckInput) (j : Nat) : PriceInput :=
  let p := x.2.1
  let z := Storage.read x.2.2.1.2.1 j
  (p.1,p.2.1,(Storage.read x.1.2.2 j).1,z.1,z.2.1,x.2.2.2.2.2)

/-- Header, static and dynamic data, public controls. -/
abbrev PrimalFrame := Block × CheckInput

def primalFrame (x : CheckInput) (i : Nat) : PrimalFrame :=
  (blockAt x.1 i,x)

def rowArgs (f : PrimalFrame) : RowInput :=
  (f.2.1.2.1,f.2.2.2.1.2.1,f.1.2.1,
    min f.1.2.2.1 (f.2.1.2.1.length-f.1.2.1))

/-- The local check retains only its constant-width scalar fields. -/
abbrev PrimalContext := Nat × Parts × Parts × Parts × Parts × Parts × Nat × Nat

def primalContext (f : PrimalFrame) : PrimalContext :=
  let p := f.2.2.1
  let b := f.1
  (p.1,p.2.1,p.2.2.2.2.1,b.2.2.2.1,b.2.2.2.2,
    Storage.read f.2.2.2.1.1 b.1,f.2.2.2.2.2.1,f.2.2.2.2.2.2)

def primalArgs (c : PrimalContext) (dot : Parts) : PrimalInput :=
  (c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2.1,
    dot,c.2.2.2.2.2.2.1,c.2.2.2.2.2.2.2)

def primalAt (x : CheckInput) (i : Nat) : PrimalInput :=
  let f := primalFrame x i
  primalArgs (primalContext f) (rowDot (rowArgs f))

def checkPrice (x : CheckInput) (b : Bool) (j : Nat) : Bool :=
  b && priceAccept (priceArgs x j)

def checkPrimal (x : CheckInput) (b : Bool) (i : Nat) : Bool :=
  b && primalAccept (primalAt x i)

def checkPricePlan : Algorithm (fun z : CheckInput × Bool × Nat => checkPrice z.1 z.2.1 z.2.2) :=
  ((pricePlan.first Bool).prepare (fun z : CheckInput × Bool × Nat =>
    (priceArgs z.1 z.2.2,z.2.1))).map (fun z => z.2 && z.1)

def primalLocalPlan : Algorithm (fun z : CheckInput × Nat => primalAccept (primalAt z.1 z.2)) :=
  let rows := ((rowDotPlan.first PrimalContext).prepare (fun f : PrimalFrame =>
    (rowArgs f,primalContext f))).prepare (fun z : CheckInput × Nat => primalFrame z.1 z.2)
  rows.thenDo (primalPlan.prepare (fun z : Parts × PrimalContext => primalArgs z.2 z.1))

def checkPrimalPlan : Algorithm (fun z : CheckInput × Bool × Nat => checkPrimal z.1 z.2.1 z.2.2) :=
  ((primalLocalPlan.first Bool).prepare (fun z : CheckInput × Bool × Nat =>
    ((z.1,z.2.2),z.2.1))).map (fun z => z.2 && z.1)

def priceFee (x : CheckInput) (j : Nat) : Nat := priceWork (priceArgs x j)+2

def primalFee (x : CheckInput) (i : Nat) : Nat :=
  2*rowCount x.1 i+primalWork (primalAt x i)+10

theorem checkPricePlan_cost_le (z : CheckInput × Bool × Nat) :
    checkPricePlan.cost z ≤ priceFee z.1 z.2.2 := by
  have h := pricePlan_cost_le (priceArgs z.1 z.2.2)
  change 1+pricePlan.cost (priceArgs z.1 z.2.2)+1≤_
  unfold priceFee
  omega

theorem checkPrimalPlan_cost_le (z : CheckInput × Bool × Nat) :
    checkPrimalPlan.cost z ≤ primalFee z.1 z.2.2 := by
  let f := primalFrame z.1 z.2.2
  have h := primalPlan_cost_le (primalAt z.1 z.2.2)
  change 1+(1+(1+rowDotPlan.cost (rowArgs f))+
    (1+primalPlan.cost (primalAt z.1 z.2.2)))+1≤_
  rw [rowDotPlan_cost]
  have he : (rowArgs f).2.2.2=rowCount z.1.1 z.2.2 := rfl
  rw [he]
  unfold primalFee
  omega

def scanPricesPlan := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.2.2.length) checkPrice checkPricePlan priceFee checkPricePlan_cost_le

def scanPrimalsPlan := Algorithm.rangeCallsBounded
  (fun x : CheckInput => x.1.1.length) checkPrimal checkPrimalPlan primalFee checkPrimalPlan_cost_le

def allChecks (x : CheckInput) : Bool :=
  (List.range x.1.1.length).foldl (checkPrimal x)
    ((List.range x.1.2.2.length).foldl (checkPrice x) true)

def allChecksPlan : Algorithm allChecks :=
  ((scanPricesPlan.prepare (fun x : CheckInput => (x,true))).thenDo scanPrimalsPlan).map Prod.snd

def check (x : CheckInput) : Bool :=
  if x.2.2.2.1≤x.2.2.1.2.2 then false else allChecks x

def checkPlan : Algorithm check :=
  Algorithm.branch (fun x : CheckInput => x.2.2.2.1≤x.2.2.1.2.2)
    (Algorithm.act (fun _ => false)) allChecksPlan

/-- Work is the sum of the local arithmetic charges and the sparse row
traversals. The malformed-row clamp is included in each row count. -/
def checkWork (x : CheckInput) : Nat :=
  ((List.range x.1.2.2.length).map (fun j => priceFee x j+3)).sum+
    ((List.range x.1.1.length).map (fun i => primalFee x i+3)).sum+9

theorem checkPlan_cost_le (x : CheckInput) : checkPlan.cost x≤checkWork x := by
  change 1+max 1 (1+(((List.range x.1.2.2.length).map (fun j => priceFee x j+3)).sum+3)+
    (((List.range x.1.1.length).map (fun i => primalFee x i+3)).sum+3)+1)≤_
  unfold checkWork
  omega

private theorem fold_checks {A : Type} (f : A → Bool) (xs : List A) (b : Bool) :
    xs.foldl (fun b x => b && f x) b = true ↔ b=true ∧ ∀ x∈xs, f x=true := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [Bool.and_eq_true,List.mem_cons]
    constructor
    · rintro ⟨⟨hb,hx⟩,hs⟩
      exact ⟨hb,fun y hy => by rcases hy with rfl | hy; exact hx; exact hs y hy⟩
    · rintro ⟨hb,hs⟩
      exact ⟨⟨hb,hs x (by simp)⟩,fun y hy => hs y (Or.inr hy)⟩

/-- Complete checker accepts precisely when every finite local check
passes and the exact stopping norm has not reached its cutoff. -/
theorem check_iff (x : CheckInput) :
    check x=true ↔
      x.2.2.1.2.2<x.2.2.2.1 ∧
      (∀ j : Nat, j<x.1.2.2.length → priceAccept (priceArgs x j)=true) ∧
      (∀ i : Nat, i<x.1.1.length → primalAccept (primalAt x i)=true) := by
  unfold check
  by_cases h : x.2.2.2.1≤x.2.2.1.2.2
  · simp [h,not_lt_of_ge h]
  · rw [if_neg h]
    unfold allChecks checkPrimal checkPrice
    rw [fold_checks,fold_checks]
    simp [Nat.lt_of_not_ge h,List.mem_range]

end Engine.FixedGrid.Residual
