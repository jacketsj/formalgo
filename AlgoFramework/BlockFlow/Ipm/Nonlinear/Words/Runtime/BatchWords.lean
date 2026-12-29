import BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
import BlockFlow.Ipm.Nonlinear.Words.Runtime.AggregateWords
import Engine.Tabulate
import MachineKit.VerifiedRegionWork
import MachineKit.VerifiedWord
import MachineKit.SumGrowth

/-! # Executable sparse block price patches
The selected block's existing base is retained while one fold adds
its column leaf masses. The resulting rate is computed once, then
used at each addressed column for its aggregate correction. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev RateState := Nat × Nat × Nat × Nat

def rateStep (s : RateState) (u : Item) : RateState :=
  (s.1,s.2.1,s.2.2.1,s.2.2.2+columnLeaf s.1 u.2.2.2 u.2.1)

private theorem fold_rate (xs : List Item) (n cap base a : Nat) :
    xs.foldl rateStep (n,cap,base,a)=(n,cap,base,rate n a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons]
    simp only [rateStep,ih,rate,List.map_cons,List.sum_cons,Nat.add_assoc]

def fullFold : Algorithm (fun x : List Item × RateState => (x.1,x.1.foldl rateStep x.2)) where
  kernel := Kernel.fold rateStep
  cost x := x.1.length+1
  correct := (Kernel.fold_correct rateStep).refine (fun _ _ h => Prod.ext h.1 h.2)

abbrev Frame := Input × Nat

def rateFrame (x : Input) : Frame := (x,rate x.1 x.2.2.1 x.2.2.2)

def ratePlan : Algorithm rateFrame :=
  ((fullFold.prepare (fun x : Input => (x.2.2.2,(x.1,x.2.1,x.2.2.1,x.2.2.1)))).map
    (fun y => ((y.2.1,y.2.2.1,y.2.2.2.1,y.1),y.2.2.2.2))).congr
      (fun x => by simp [rateFrame,fold_rate])

def count (x : Input) : Nat := x.2.2.2.length

def rateWork (x : Input) : Nat := count x+3

theorem rate_cost (x : Input) : ratePlan.cost x≤rateWork x := by
  change 1+(count x+1)+1≤count x+3
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _
instance : Growth rateWork := by unfold rateWork; infer_instance

noncomputable def rateRegion : VerifiedRegion rateFrame := verified_bounded(ratePlan,rateWork,rate_cost)

abbrev RowCall := Frame × Nat

def item (x : RowCall) : Item := Storage.read x.1.1.2.2.2 x.2

def args (x : RowCall) : AggregateWords.Input :=
  let u := item x
  (x.1.1.1,x.1.1.2.1,u.2.2.2,u.2.2.1,x.1.2)

def cell (x : Frame) (j : Nat) : Item := patch x.1.1 x.1.2.1 x.2 (item (x,j))

def rowPlan : Algorithm (fun x : RowCall => cell x.1 x.2) :=
  ((AggregateWords.plan.first Item).prepare (fun x : RowCall => (args x,item x))).map
    (fun y => (y.2.1,y.2.2.1,y.2.2.2.1,y.1))

def rowWork (x : RowCall) : Nat := AggregateWords.work (args x)+2

theorem row_cost (x : RowCall) : rowPlan.cost x≤rowWork x := by
  have h := AggregateWords.plan_cost (args x)
  change 1+AggregateWords.plan.cost (args x)+1≤_
  unfold rowWork
  omega

-- The scalar argument extraction is checked once for the growth
-- proof. The actual row plan above already charges this extraction.
noncomputable def argsRegion : VerifiedRegion (fun x : RowCall => (x,args x)) :=
  verified_action(fun x : RowCall => (x,args x))

instance : Growth rowWork := by
  letI : Growth argsRegion.plan.cost := argsRegion.growth
  letI : Growth (fun y : RowCall × AggregateWords.Input => AggregateWords.work y.2) :=
    Growth.snd AggregateWords.work
  letI : Growth (fun x : RowCall => AggregateWords.work (args x)) :=
    argsRegion.code.nextGrowth argsRegion.plan.correct (fun y => AggregateWords.work y.2)
  unfold rowWork
  infer_instance

def frameCount (x : Frame) : Nat := count x.1

def patchOutput (x : Frame) : List Item := x.1.2.2.2.map (patch x.1.1 x.1.2.1 x.2)

theorem cells_eq (x : Frame) : (List.range (frameCount x)).map (cell x)=patchOutput x := by
  apply List.ext_getElem
  · simp [frameCount,count,patchOutput]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    have h : i<x.1.2.2.2.length := by simpa [patchOutput] using hj
    simp [cell,item,Storage.read,Coordinates.read,h,patchOutput]

def batchPlan : Algorithm (fun x : Frame => (x,patchOutput x)) :=
  (Algorithm.appendEntries frameCount cell rowPlan).congr (fun x => Prod.ext rfl (cells_eq x))

def batchWork (x : Frame) : Nat :=
  ((List.range (frameCount x)).map (fun j => rowWork (x,j)+5)).sum+frameCount x+5

theorem batch_cost (x : Frame) : batchPlan.cost x≤batchWork x := by
  change frameCount x+1+(((List.range (frameCount x)).map (fun j => 1+rowPlan.cost (x,j)+1+3)).sum+3)≤_
  simp_rw [show ∀ j : Nat, 1+rowPlan.cost (x,j)+1+3=rowPlan.cost (x,j)+5 from fun _ => by omega]
  have hsum (xs : List Nat) : (xs.map (fun j => rowPlan.cost (x,j)+5)).sum≤
      (xs.map (fun j => rowWork (x,j)+5)).sum := by
    induction xs with
    | nil => simp
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using
        Nat.add_le_add (Nat.add_le_add_right (row_cost (x,j)) 5) ih
  unfold batchWork
  have h := hsum (List.range (frameCount x))
  omega

instance : Growth frameCount := Growth.fst count
instance : Growth batchWork := by
  letI : Growth (fun x : RowCall => rowWork x+5) := by infer_instance
  letI := Growth.rangeSum frameCount (fun x j => rowWork (x,j)+5)
  unfold batchWork
  infer_instance

set_option maxHeartbeats 4000000 in
-- The bounded scalar correction calls share the immutable rate and
-- the original packed column records throughout the allocation.
noncomputable def batchRegion : VerifiedRegion (fun x : Frame => (x,patchOutput x)) :=
  verified_bounded(batchPlan,batchWork,batch_cost)

noncomputable def finishRegion : VerifiedRegion (fun y : Frame × List Item => (y.1.1,y.2)) :=
  verified_action(fun y : Frame × List Item => (y.1.1,y.2))

noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  ((rateRegion.thenDo batchRegion).thenDo finishRegion).congr (fun _ => rfl)

def work (x : Input) : Nat := rateWork x+batchWork (rateFrame x)+1

theorem region_cost (x : Input) : region.plan.cost x=work x := rfl

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × List Item) => y=(x,output x)⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

-- Charge one actual correction per supplied row plus both linear
-- traversals. The per-correction allowance is on the shared old
-- rate, including its actual computed magnitude.
theorem work_bounded (x : Input) (B : Nat)
    (h : ∀ u∈x.2.2.2, AggregateWords.work (x.1,x.2.1,u.2.2.2,u.2.2.1,(rateFrame x).2)≤B) :
    work x≤count x*(B+9)+9 := by
  have hrow (j : Nat) (hj : j<count x) : rowWork (rateFrame x,j)+5≤B+7 := by
    have hi : j<x.2.2.2.length := hj
    have hm : item (rateFrame x,j)∈x.2.2.2 := by
      change Storage.read x.2.2.2 j∈_
      simp only [Storage.read,Coordinates.read,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    have hb := h _ hm
    change AggregateWords.work (args (rateFrame x,j))≤B at hb
    unfold rowWork
    omega
  have hsum (xs : List Nat) (hs : ∀ j∈xs,j<count x) :
      (xs.map (fun j => rowWork (rateFrame x,j)+5)).sum≤xs.length*(B+7) := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      have hj := hrow j (hs j (by simp))
      have hr := ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add hj hr).trans_eq (by ring)
  have hsum' := hsum (List.range (count x)) (fun _ => List.mem_range.mp)
  rw [List.length_range] at hsum'
  unfold work rateWork batchWork frameCount rateFrame
  dsimp only
  change count x+3+(((List.range (count x)).map (fun j => rowWork (rateFrame x,j)+5)).sum+count x+5)+1≤_
  calc
    _ ≤ count x+3+(count x*(B+7)+count x+5)+1 := by omega
    _ = _ := by ring

theorem work_bits (x : Input) (B D R C : Nat)
    (hR : (rateFrame x).2≤2^R) (hcap : x.2.1≤2^C)
    (h : ∀ u∈x.2.2.2, Dyadic.level x.1 (absNumerator u.2.2.2)≤B ∧ absNumerator u.2.2.1≤2^D) :
    work x≤count x*(4*(B+D+R)+2*(C+1)+49)+9 := by
  have hw := work_bounded x (4*(B+D+R)+2*(C+1)+40) (fun u hu =>
    AggregateWords.work_bits (x.1,x.2.1,u.2.2.2,u.2.2.1,(rateFrame x).2) B D R C
      (h u hu).1 (h u hu).2 hR hcap)
  exact hw.trans_eq (by ring)

-- All arithmetic forming the shared rate is nonnegative. Its bit
-- size grows by at most the input count exponent and the two factor
-- exponents, plus constant arithmetic slack.
theorem rate_bits (x : Input) (W : Nat)
    (hn : x.1≤2^W) (hb : x.2.2.1≤2^W) (hc : count x≤2^W)
    (hs : ∀ u∈x.2.2.2, absNumerator u.2.2.2≤2^W ∧ u.2.1≤2^W) :
    (rateFrame x).2≤2^(3*W+9) := by
  let H := 2^W
  have hsum (us : List Item) (hu : ∀ u∈us,u∈x.2.2.2) :
      (us.map (fun u=>columnLeaf x.1 u.2.2.2 u.2.1)).sum≤us.length*(400*H^2) := by
    induction us with
    | nil => simp
    | cons u us ih =>
      obtain ⟨hv,hm⟩ := hs u (hu u (by simp))
      have h : columnLeaf x.1 u.2.2.2 u.2.1≤400*H^2 := by
        unfold columnLeaf
        exact (Nat.mul_le_mul_left 200 (Nat.mul_le_mul (Nat.add_le_add hn hv) hm)).trans_eq (by ring)
      have hr := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add h hr).trans_eq (by ring)
  have h := hsum x.2.2.2 (fun _ hu => hu)
  change (x.2.2.2.map (fun u=>columnLeaf x.1 u.2.2.2 u.2.1)).sum≤count x*(400*H^2) at h
  have hH : H≤H^3 := by
    have hh : 0<H := by unfold H; positivity
    simpa using Nat.pow_le_pow_right hh (by decide : 1≤3)
  have hh : count x*(400*H^2)≤H*(400*H^2) := Nat.mul_le_mul_right _ hc
  change x.2.2.1+(x.2.2.2.map (fun u=>columnLeaf x.1 u.2.2.2 u.2.1)).sum≤_
  calc
    _ ≤ H+H*(400*H^2) := Nat.add_le_add hb (h.trans hh)
    _ ≤ H^3+H*(400*H^2) := Nat.add_le_add_right hH _
    _ = 401*H^3 := by ring
    _ ≤ 512*H^3 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(3*W+9) := by unfold H; rw [show 3*W+9=9+W*3 by omega,pow_add,pow_mul]; norm_num

end BlockFlow.Ipm.Nonlinear.Words.Runtime.PatchBatch
