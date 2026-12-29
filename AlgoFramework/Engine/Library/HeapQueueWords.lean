import Engine.Library.HeapWordsCount

/-! # Physical leftist priority queue calls

Push creates one singleton in the retained node arena and
merges it before the old root. Pop reads the root label and
merges its original left and right children. Both calls reuse
the same preallocated frame stack and report the actual
logical comparison count. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap MachineKit.Control

abbrev QueueState := Nat × Output
abbrev PushInput := QueueState × Item
abbrev PopOutput := QueueState × Item × Nat
abbrev PushOutput := QueueState × Nat

def pushPrepare (x : PushInput) : Input :=
  let q := x.1
  let s := allocate q.2.2.1 ((1,x.2),0,0)
  (q.1,s.1,q.2.1,s.2,q.2.2.2)

def pushResult (x : PushInput) : PushOutput :=
  let z := counted (pushPrepare x)
  ((x.1.1,z.1),z.2)

def pushPlan : Algorithm pushResult :=
  ((countedPlan.first Nat).prepare (fun x : PushInput => (pushPrepare x,x.1.1))).map
    (fun z => ((z.2,z.1.1),z.1.2))

def popPrepare (q : QueueState) : Input × Nat × Item :=
  let r := read q.2.2.1 q.2.1
  ((q.1,r.2.1,r.2.2,q.2.2.1,q.2.2.2),q.1,r.1.2)

def popResult (q : QueueState) : PopOutput :=
  let z := popPrepare q
  let r := counted z.1
  ((z.2.1,r.1),z.2.2,r.2)

def popPlan : Algorithm popResult :=
  ((countedPlan.first (Nat × Item)).prepare popPrepare).map (fun z => ((z.2.1,z.1.1),z.2.2,z.1.2))

def queueWork (q : QueueState) : Nat := 4*q.1+14

-- Sketch: Each queue operation has the same bounded merge
-- charge plus two framing actions. No arena allocation occurs
-- except a single indexed singleton write on push.
theorem pushSolves : pushPlan.kernel.Solves (fun x y => y = pushResult x) (fun x => queueWork x.1) := by
  intro x
  obtain ⟨y,j,hr,rfl,hj⟩ := countedSolves (pushPrepare x)
  refine ⟨pushResult x,1+j+1,?_,rfl,?_⟩
  · exact ⟨(counted (pushPrepare x),x.1.1),1+j,1,
      ⟨(pushPrepare x,x.1.1),1,j,⟨rfl,rfl⟩,⟨hr,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  · change j ≤ 4*x.1.1+12 at hj
    change 1+j+1 ≤ 4*x.1.1+14
    omega

theorem popSolves : popPlan.kernel.Solves (fun x y => y = popResult x) queueWork := by
  intro x
  obtain ⟨y,j,hr,rfl,hj⟩ := countedSolves (popPrepare x).1
  refine ⟨popResult x,1+j+1,?_,rfl,?_⟩
  · exact ⟨(counted (popPrepare x).1,(popPrepare x).2),1+j,1,
      ⟨popPrepare x,1,j,⟨rfl,rfl⟩,⟨hr,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  · change j ≤ 4*x.1+12 at hj
    unfold queueWork
    omega

instance : Growth queueWork := by unfold queueWork; infer_instance
instance : Growth (fun x : PushInput => queueWork x.1) := Growth.fst _

noncomputable def pushTree : InvariantProgram pushPlan.kernel :=
  .thenDo (.thenDo (.infer _) (countedTree.first Nat)) (.infer _)
noncomputable def popTree : InvariantProgram popPlan.kernel :=
  .thenDo (.thenDo (.infer _) (countedTree.first (Nat × Item))) (.infer _)

set_option maxHeartbeats 10000000 in
noncomputable def pushCode := compile_invariant_region(pushTree)
set_option maxHeartbeats 10000000 in
noncomputable def popCode := compile_invariant_region(popTree)

build_word pushCompiled from (Mobile.certificate pushCode pushSolves)
build_word popCompiled from (Mobile.certificate popCode popSolves)

end Engine.Library.HeapWords
