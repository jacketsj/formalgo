import BlockFlow.Rbcd.System
import Engine.FixedGridLeaves
import MachineKit.VerifiedWord

/-! # Exact general-block rate base on the squared grid

Each member contributes the original singleton block leaf. A single
fold accumulates their numerators on the common squared grid. The
physical input consists only of the grid and already gathered
primal/offset pairs in the selected block. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockMass
open Engine Engine.FixedGrid Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem Finset
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Entry := Parts × Parts
abbrev Input := Nat × List Entry

def step (s : Nat × Nat) (u : Entry) : Nat × Nat :=
  (s.1,s.2+blockLeaf s.1 u.1 u.2)

def mass (x : Input) : Nat := (x.2.foldl step (x.1,0)).2

-- Sketch: Each step changes the accumulator by exactly the corresponding
-- singleton numerator, so the fold is the ordinary sum of those weights.
private theorem fold_sum (xs : List Entry) (n a : Nat) :
    xs.foldl step (n,a)=(n,a+(xs.map (fun u => blockLeaf n u.1 u.2)).sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons]
    simp only [step,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

-- Keep the gathered array across the private fold region. Its
-- scalar accumulator retains the same grid at every iteration.
def fullFold : Algorithm (fun x : List Entry × (Nat × Nat) => (x.1,x.1.foldl step x.2)) where
  kernel := Kernel.fold step
  cost x := x.1.length+1
  correct := (Kernel.fold_correct step).refine (fun _ _ h => Prod.ext h.1 h.2)

def framePlan : Algorithm (fun x : Input => (x,mass x)) :=
  ((fullFold.prepare (fun x : Input => (x.2,(x.1,0)))).map
    (fun z => ((z.2.1,z.1),z.2.2))).congr (fun x => by simp [mass,fold_sum])

def plan : Algorithm mass := framePlan.map Prod.snd

def frameWork (x : Input) : Nat := x.2.length+3

def work (x : Input) : Nat := x.2.length+4

theorem frame_cost (x : Input) : framePlan.cost x ≤ frameWork x := by
  unfold frameWork
  change 1+(x.2.length+1)+1 ≤ _
  omega

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := frame_cost x
  change framePlan.cost x+1 ≤ work x
  unfold frameWork at h
  unfold work
  omega

instance : Growth frameWork := by unfold frameWork; infer_instance
instance : Growth work := by unfold work; infer_instance

noncomputable def frameRegion : VerifiedRegion (fun x : Input => (x,mass x)) :=
  verified_bounded(framePlan,frameWork,frame_cost)

/-- A retainable region is needed when the caller continues to use the
same member records for its sparse update. -/
noncomputable def region : VerifiedRegion (fun x : Input => (x,mass x)) := frameRegion

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × Nat) => y=(x,mass x)⟩ (fun x => C*total frameWork x) := region.word

#machine_check word

-- The standalone entry may project the scalar answer after the
-- retained fold, since the input array need not survive that entry.
theorem solves : plan.kernel.Solves (fun x y => y=mass x) work := plan.correct.bound plan_cost
build_word massCompiled from solves
#machine_check massCompiled

theorem mass_sum (x : Input) : mass x=(x.2.map (fun u => blockLeaf x.1 u.1 u.2)).sum := by
  simp [mass,fold_sum]

/-- Exact interpretation before any source block layout is used. -/
theorem mass_value (n : Nat) (hn : 0 < n) (xs : List Entry) :
    leafValue n (mass (n,xs)) =
      (xs.map (fun u => 200*(1+|value n u.1|+|value n u.2|))).sum := by
  rw [mass_sum]
  induction xs with
  | nil => simp [leafValue]
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have h : leafValue n (blockLeaf n u.1 u.2+(xs.map (fun u => blockLeaf n u.1 u.2)).sum)=
        leafValue n (blockLeaf n u.1 u.2)+leafValue n (xs.map (fun u => blockLeaf n u.1 u.2)).sum := by
      simp [leafValue,Nat.cast_add,add_div]
    rw [h,blockLeaf_value hn,ih]

/-- A member list represents the block exactly once, in any order.
The finite input has the actual current primal records and static
zero offsets. The conclusion is the block's rate base, excluding
the column-weight contribution handled by the second-level sampler. -/
theorem block_value {S : SaddleSystem} (n : Nat) (hn : 0 < n) (i : Fin S.q)
    (members : List (Fin S.N)) (huniq : members.Nodup)
    (hmem : ∀ c, c ∈ members ↔ S.blk c=i)
    (rWord FWord : Fin S.N → Parts) (r : Fin S.N → ℝ)
    (hr : ∀ c ∈ members, value n (rWord c)=r c)
    (hF : ∀ c ∈ members, value n (FWord c)=S.F 0 c) :
    leafValue n (mass (n,members.map (fun c => (rWord c,FWord c)))) =
      200*(S.bCoef r i + ∑ c with S.blk c=i, |S.F 0 c|) := by
  classical
  have hset : members.toFinset=univ.filter (fun c => S.blk c=i) := by
    ext c
    simp [hmem c]
  rw [mass_value n hn,List.map_map,← List.sum_toFinset _ huniq,hset]
  calc
    _ = ∑ c with S.blk c=i, 200*(1+|r c|+|S.F 0 c|) := by
      apply Finset.sum_congr rfl
      intro c hc
      have hm : c∈members := (hmem c).mpr (mem_filter.mp hc).2
      simp [hr c hm,hF c hm]
    _ = 200*(S.bCoef r i + ∑ c with S.blk c=i, |S.F 0 c|) := by
      rw [← Finset.mul_sum]
      simp [SaddleSystem.bCoef,Finset.sum_add_distrib]

-- Two entries in one rate base, including a negative signed coordinate.
example : mass (8,[((2,0),(3,0)),((0,4),(5,0))]) = 48000 := by decide
example : mass (8,[((2,0),(3,0))]) = blockLeaf 8 (2,0) (3,0) := by decide
example : mass (8,[]) = 0 := by decide

end BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockMass
