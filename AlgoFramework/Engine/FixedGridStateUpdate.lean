import Engine.FixedGridScatter
import Engine.FixedGridSampler
import Engine.NaturalMassTreeUpdatePlan
import Engine.NaturalMassTreeBatch

/-!
# Shared finite state and sampler updates

A selected price update writes the one column record, adjusts the
stopping norm and replaces its two sampler leaves. A selected block
writes its primal coordinate and leaf once, then performs that same
column transaction for every supported output row. The sampler heap
and the dynamic arrays are carried through each transaction. No
separate batch of leaf write requests is allocated.
-/

namespace Engine.FixedGrid.Storage
open Engine.NaturalMassTree

/-- Price count, block count, top-tree height, padded leaf count.
These scalar dimensions are fixed across the numerical trial. -/
abbrev Shape := Nat × Nat × Nat × Nat

/-- Evolving finite records and one mutable top heap. -/
abbrev Mutable := Dynamic × List Nat

def tree (a : Shape) (s : Mutable) : TopTree :=
  (a.2.2.1,a.2.2.2,s.2)

def writeLeaf (a : Shape) (t : List Nat) (k w : Nat) : List Nat :=
  replace (a.2.2.1,a.2.2.2,t,k,w)

def priceLeaves (a : Shape) (u : Updates.ColumnUpdate) : List Patch :=
  [(u.1,u.2.2.2.1),(a.1+a.2.1+u.1,u.2.2.2.2)]

def blockLeaves (a : Shape) (i : Nat) (out : Updates.BlockOutput) : List Patch :=
  (a.1+i,out.2)::out.1.flatMap (priceLeaves a)

def applyPrice (a : Shape) (s : Mutable) (u : Updates.ColumnUpdate) : Mutable :=
  (setColumn s.1 u,
    writeLeaf a (writeLeaf a s.2 u.1 u.2.2.2.1) (a.1+a.2.1+u.1) u.2.2.2.2)

theorem applyPrice_heap (a : Shape) (s : Mutable) (u : Updates.ColumnUpdate) :
    (applyPrice a s u).2 = batch (priceLeaves a u,a.2.2.1,a.2.2.2,s.2) := rfl

abbrev PriceWrite := Shape × Mutable × Updates.ColumnUpdate

def applyPricePlan : Algorithm (fun x : PriceWrite => applyPrice x.1 x.2.1 x.2.2) :=
  let first := (replacePlan.first (Shape × Dynamic × Nat × Nat)).prepare
    (fun x : PriceWrite =>
      ((x.1.2.2.1,x.1.2.2.2,x.2.1.2,x.2.2.1,x.2.2.2.2.2.1),
        (x.1,setColumn x.2.1.1 x.2.2,x.1.1+x.1.2.1+x.2.2.1,x.2.2.2.2.2.2)))
  let second := (replacePlan.first Dynamic).prepare
    (fun x : List Nat × Shape × Dynamic × Nat × Nat =>
      ((x.2.1.2.2.1,x.2.1.2.2.2,x.1,x.2.2.2.1,x.2.2.2.2),x.2.2.1))
  (first.thenDo second).map Prod.swap

def priceWriteWork (a : Shape) : Nat := 4*(a.2.2.1+1)+15

theorem applyPricePlan_cost_le (x : PriceWrite) :
    applyPricePlan.cost x ≤ priceWriteWork x.1 := by
  let a := x.1
  let u := x.2.2
  let s := x.2.1
  let first : ReplaceInput := (a.2.2.1,a.2.2.2,s.2,u.1,u.2.2.2.1)
  let second : ReplaceInput := (a.2.2.1,a.2.2.2,replace first,a.1+a.2.1+u.1,u.2.2.2.2)
  have h₁ := replacePlan_cost_le first
  have h₂ := replacePlan_cost_le second
  change 1+replacePlan.cost first+(1+replacePlan.cost second)+1≤priceWriteWork a
  change replacePlan.cost first ≤ 2*(a.2.2.1+1)+6 at h₁
  change replacePlan.cost second ≤ 2*(a.2.2.1+1)+6 at h₂
  unfold priceWriteWork
  omega

/-- One selected block's sparse output, original coordinate and block
index. The immutable shape is retained across the supported writes. -/
abbrev BlockWrite := Shape × Nat × Nat × BlockTransition.Output × Mutable

def blockStart (x : BlockWrite) : Mutable :=
  (setPrimal x.2.2.2.2.1 x.2.1 x.2.2.2.1.1,
    writeLeaf x.1 x.2.2.2.2.2 (x.1.1+x.2.2.1) x.2.2.2.1.2.2)

def applyBlock (x : BlockWrite) : Mutable :=
  x.2.2.2.1.2.1.foldl (applyPrice x.1) (blockStart x)

private theorem fold_price_dynamic (a : Shape) (us : List Updates.ColumnUpdate) (s : Mutable) :
    (us.foldl (applyPrice a) s).1 = writeColumns (us,s.1) := by
  induction us generalizing s with
  | nil => rfl
  | cons u rest ih =>
    exact ih (applyPrice a s u)

private theorem fold_price_heap (a : Shape) (us : List Updates.ColumnUpdate) (s : Mutable) :
    (us.foldl (applyPrice a) s).2 =
      batch (us.flatMap (priceLeaves a),a.2.2.1,a.2.2.2,s.2) := by
  induction us generalizing s with
  | nil => rfl
  | cons u rest ih =>
    change (rest.foldl (applyPrice a) (applyPrice a s u)).2 = _
    rw [ih]
    rfl

theorem applyBlock_dynamic (x : BlockWrite) :
    (applyBlock x).1 = scatterBlock (x.2.1,x.2.2.2.1,x.2.2.2.2.1) := by
  unfold applyBlock
  rw [fold_price_dynamic]
  rfl

theorem applyBlock_heap (x : BlockWrite) :
    (applyBlock x).2 =
      batch (blockLeaves x.1 x.2.2.1 x.2.2.2.1.2,x.1.2.2.1,x.1.2.2.2,x.2.2.2.2.2) := by
  unfold applyBlock
  rw [fold_price_heap]
  rfl

abbrev ApplyEnv := Shape × List Updates.ColumnUpdate

def applyAt (a : ApplyEnv) (s : Mutable) (j : Nat) : Mutable :=
  applyPrice a.1 s (a.2.getD j default)

def applyAtPlan : Algorithm (fun z : ApplyEnv × Mutable × Nat => applyAt z.1 z.2.1 z.2.2) :=
  applyPricePlan.prepare (fun z : ApplyEnv × Mutable × Nat =>
    (z.1.1,z.2.1,z.1.2.getD z.2.2 default))

theorem applyAtPlan_cost_le (z : ApplyEnv × Mutable × Nat) :
    applyAtPlan.cost z ≤ priceWriteWork z.1.1+1 := by
  have h := applyPricePlan_cost_le (z.1.1,z.2.1,z.1.2.getD z.2.2 default)
  change applyPricePlan.cost (z.1.1,z.2.1,z.1.2.getD z.2.2 default) ≤ priceWriteWork z.1.1 at h
  change 1+applyPricePlan.cost (z.1.1,z.2.1,z.1.2.getD z.2.2 default)≤_
  omega

private theorem fold_applyAt (a : ApplyEnv) (s : Mutable) :
    (List.range a.2.length).foldl (applyAt a) s = a.2.foldl (applyPrice a.1) s := by
  have h : (List.range a.2.length).map (fun j => a.2.getD j default) = a.2 :=
    Engine.IndexView.items_ofList a.2
  unfold applyAt
  rw [← List.foldl_map,h]

def columnWritesPlan : Algorithm (fun x : ApplyEnv × Mutable =>
    x.1.2.foldl (applyPrice x.1.1) x.2) :=
  ((Algorithm.rangeCallsBounded (fun a : ApplyEnv => a.2.length) applyAt applyAtPlan
    (fun a _ => priceWriteWork a.1+1) applyAtPlan_cost_le).map Prod.snd).congr
    (fun x => fold_applyAt x.1 x.2)

theorem columnWritesPlan_cost_le (x : ApplyEnv × Mutable) :
    columnWritesPlan.cost x ≤ x.1.2.length*(priceWriteWork x.1.1+4)+4 := by
  change ((List.range x.1.2.length).map (fun _ => priceWriteWork x.1.1+1+3)).sum+3+1≤_
  rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]

/-- The first leaf update and primal write produce the initial shared
state, then the supported records are consumed in their original order. -/
def applyBlockPlan : Algorithm applyBlock :=
  let start := ((replacePlan.first (ApplyEnv × Dynamic)).prepare (fun x : BlockWrite =>
    ((x.1.2.2.1,x.1.2.2.2,x.2.2.2.2.2,x.1.1+x.2.2.1,x.2.2.2.1.2.2),
      ((x.1,x.2.2.2.1.2.1),setPrimal x.2.2.2.2.1 x.2.1 x.2.2.2.1.1)))).map
      (fun z => (z.2.1,(z.2.2,z.1)))
  start.thenDo columnWritesPlan

def blockWriteWork (x : BlockWrite) : Nat :=
  2*(x.1.2.2.1+1)+12+x.2.2.2.1.2.1.length*(priceWriteWork x.1+4)

theorem applyBlockPlan_cost_le (x : BlockWrite) : applyBlockPlan.cost x ≤ blockWriteWork x := by
  let a := x.1
  let out := x.2.2.2.1
  let start := blockStart x
  let arg : ReplaceInput := (a.2.2.1,a.2.2.2,x.2.2.2.2.2,a.1+x.2.2.1,out.2.2)
  have h₁ := replacePlan_cost_le arg
  have h₂ := columnWritesPlan_cost_le ((a,out.2.1),start)
  change 1+replacePlan.cost arg+1+columnWritesPlan.cost ((a,out.2.1),start)≤
    2*(a.2.2.1+1)+12+out.2.1.length*(priceWriteWork a+4)
  change replacePlan.cost arg ≤ 2*(a.2.2.1+1)+6 at h₁
  change columnWritesPlan.cost ((a,out.2.1),start) ≤ out.2.1.length*(priceWriteWork a+4)+4 at h₂
  omega

end Engine.FixedGrid.Storage
