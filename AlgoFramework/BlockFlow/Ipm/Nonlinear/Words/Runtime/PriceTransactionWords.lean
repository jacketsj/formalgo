import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceClock
import Engine.WordMetric
import MachineKit.VerifiedWord

/-! # Executable retained price transaction
Read the selected static and dynamic column once, invoke the existing
cached scalar predictor, and move the same mutable state through the
ordinary price scatter. Only immutable static fields survive alongside
the updated state. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceTransactionWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Input := PriceCall × Shape
abbrev Retained := PriceTable × Nat × Shape × Nat
abbrev Predicted := Updates.ColumnUpdate × Input

def retain (x : Input) : Retained := (x.1.1,x.1.2.1,x.2,x.1.2.2.2)

def predicted (x : Input) : Updates.ColumnUpdate := x.1.1.update x.1.2.1 x.1.2.2.1 x.1.2.2.2

def writeInput (x : Input) : PriceWrite := (x.2,x.1.2.2.1,predicted x)

def output (x : Input) : Mutable × Retained := (applyPrice x.2 x.1.2.2.1 (predicted x),retain x)

-- This is the same scalar call and plan as priceProviderPlan. Only
-- its constant-size arguments are copied to the predictor.
def predictPlan : Algorithm (fun x : Input => (predicted x,x)) :=
  (Updates.pricePlan.first Input).prepare (fun x : Input => (x.1.1.call x.1.2.1 x.1.2.2.1 x.1.2.2.2,x))

def plan : Algorithm output :=
  predictPlan.thenDo ((applyPricePlan.first Retained).prepare
    (fun y : Predicted => ((y.2.2,y.2.1.2.2.1,y.1),retain y.2)))

def work (x : Input) : Nat := priceProviderPlan.cost x.1+priceWriteWork x.2+1

theorem plan_cost (x : Input) : plan.cost x=priceProviderPlan.cost x.1+1+applyPricePlan.cost (writeInput x) := by
  change priceProviderPlan.cost x.1+(1+applyPricePlan.cost (writeInput x))=_
  omega

theorem cost_le (x : Input) : plan.cost x≤work x := by
  rw [plan_cost]
  have h := applyPricePlan_cost_le (writeInput x)
  change applyPricePlan.cost (writeInput x)≤priceWriteWork x.2 at h
  unfold work
  omega

open Engine.WordMetric in
private theorem scalar_bound (x : Input) :
    let M := inputMetric x
    Dyadic.level x.1.2.1 (absNumerator (Storage.read x.1.2.2.1.1.2.1 x.1.2.2.2).1)≤3*M ∧
      x.1.1.1≤M ∧ x.2.2.2.1≤M := by
  dsimp only
  let M := inputMetric x
  have h := fits_metric x
  obtain ⟨hcall,hshape⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hpt,h⟩ := (prod_iff _ _ _).mp hcall
  obtain ⟨hcap,_⟩ := (prod_iff _ _ _).mp hpt
  obtain ⟨hn,h⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hz,_⟩ := (prod_iff _ _ _).mp h
  obtain ⟨hd,_⟩ := (prod_iff _ _ _).mp hz
  obtain ⟨_,hd⟩ := (prod_iff _ _ _).mp hd
  obtain ⟨hcols,_⟩ := (prod_iff _ _ _).mp hd
  obtain ⟨_,hshape⟩ := (prod_iff _ _ _).mp hshape
  obtain ⟨_,hshape⟩ := (prod_iff _ _ _).mp hshape
  obtain ⟨hh,_⟩ := (prod_iff _ _ _).mp hshape
  have hn' : x.1.2.1≤M := (nat_iff _ _).mp hn
  have hp : Fits M (Storage.read x.1.2.2.1.1.2.1 x.1.2.2.2) := by
    by_cases hi : x.1.2.2.2<x.1.2.2.1.1.2.1.length
    · simp only [Storage.read,Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
      exact (list_iff _ _).mp hcols |>.2 _ (List.getElem_mem hi)
    · rw [Storage.read,Coordinates.read,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
      change Fits M (((0,0),((0,0),0)) : ColumnState)
      exact prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _)))
        (prod (prod (nat (Nat.zero_le _)) (nat (Nat.zero_le _))) (nat (Nat.zero_le _)))
  obtain ⟨hp,_⟩ := (prod_iff _ _ _).mp hp
  obtain ⟨h₁,h₂⟩ := (prod_iff _ _ _).mp hp
  let v := (Storage.read x.1.2.2.1.1.2.1 x.1.2.2.2).1
  have hv : absNumerator v≤2*M := by
    have h₁' := (nat_iff _ _).mp h₁
    have h₂' := (nat_iff _ _).mp h₂
    exact (normalize_magnitude v).trans (by unfold magnitude; change v.1≤M at h₁'; change v.2≤M at h₂'; omega)
  refine ⟨?_,(nat_iff _ _).mp hcap,(nat_iff _ _).mp hh⟩
  unfold Dyadic.level Library.ratioLength
  change ((absNumerator v+x.1.2.1)/x.1.2.1).log2≤3*M
  exact (Nat.log2_le_self _).trans ((Nat.div_le_self _ _).trans ((Nat.add_le_add hv hn').trans_eq (by ring)))

instance : Growth work := by
  apply Growth.of_le (g := fun x : Input => 50*(inputMetric x+1))
  intro x
  obtain ⟨hl,hcap,hh⟩ := scalar_bound x
  have hc := (Nat.log2_le_self _).trans hcap
  unfold work
  rw [priceProvider_cost_exact]
  unfold priceWriteWork
  change 4*Dyadic.level x.1.2.1 (absNumerator (Storage.read x.1.2.2.1.1.2.1 x.1.2.2.2).1)+
    2*(x.1.1.1.log2+1)+20+(4*(x.2.2.2.1+1)+15)+1≤_
  omega

set_option maxHeartbeats 3000000 in
-- The predictor and both leaf paths use one retained mutable frame.
noncomputable def region : VerifiedRegion output := verified_bounded(plan,work,cost_le)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Mutable × Retained) => y=output x⟩ (fun x => C*total work x) := region.word
#machine_check word

open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K} {q : Precision t} {a : Layout}

theorem work_live (ha : Config q n a) {z : Mutable} {extra : Mutable → Prop}
    (hz : Runtime.Retained q n a extra z) (hl : z.1.2.2<a.stop)
    (pt : PriceTable) (j : Fin S.p) :
    work ((pt,n,z,j.val),a.shape S.p S.q)≤priceFee q pt a+1 := by
  have h := priceProvider_cost_live ha hz hl pt j
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

theorem live_of (t : Trial S D K) (hs : 2^t.sampleBits≤n) (hp : 2^t.predictBits≤n)
    {pt : PriceTable} (ht : pt.Rep t n) (ha : Config (t.grid n hs) n a)
    {z : Mutable} (hz : Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) z)
    (hl : Live S n a z) (j : Fin S.p) :
    let y := (output ((pt,n,z,j.val),a.shape S.p S.q)).1
    Runtime.Retained (t.grid n hs) n a (CacheRep (t.grid n hs) n) y ∧
      (observe S n y).1=(observe S n z).1 ∧
      (∑ j', |(observe S n y).2 j'-(S.priceStep (observe S n z).1 (observe S n z).2 j).2 j'|)≤(t.grid n hs).p := by
  have hpv := PriceTable.update_live t hs hp ht ha hz hl j
  have hstate := price_step hz.1 hpv
  have hcache := PriceTable.update_cache (t.grid n hs) pt hz.1.toBuffers hz.2 (a.shape S.p S.q) j
  exact ⟨⟨hstate.1,hcache⟩,hstate.2⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceTransactionWords
