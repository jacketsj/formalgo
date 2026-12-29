import BlockFlow.Ipm.Nonlinear.Words.Runtime.Members
import Engine.RetainedFold
import Engine.PlanAllocation
import MachineKit.VerifiedWord

/-! # Executable selected-block member reduction
One indexed fold reads the current and proposed member words and
accumulates the two coefficient numerators and two base rates.
A second indexed pass emits the requested primal writes. Both passes
share the original arrays and do not materialize the gathered values. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.MemberWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable
open Members

abbrev Input := Nat × Mutable × List Parts × List Member
abbrev Sums := Nat × Nat × Nat × Nat
abbrev Result := List Update.Entry × Nat × Nat × Nat × Nat

def count (x : Input) : Nat := x.2.2.2.length

def sums (x : Input) (ms : List Member) : Sums :=
  (Members.norm x.1 (current x.2.1) ms,Members.norm x.1 (nextWord x.2.2.1) ms,
    Members.base x.1 (current x.2.1) ms,Members.base x.1 (nextWord x.2.2.1) ms)

def addSums (a b : Sums) : Sums := (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)

def memberStep (x : Input) (s : Sums) (u : Member) : Sums :=
  let r := current x.2.1 u
  let w := nextWord x.2.2.1 u
  (s.1+x.1+absNumerator r,s.2.1+x.1+absNumerator w,
    s.2.2.1+blockLeaf x.1 r u.2.2,s.2.2.2+blockLeaf x.1 w u.2.2)

def step (x : Input) (s : Sums) (j : Nat) : Sums := memberStep x s (Storage.read x.2.2.2 j)

-- The four components of the fold are the exact source sums.
private theorem fold_sums (x : Input) (ms : List Member) (s : Sums) :
    ms.foldl (memberStep x) s=addSums s (sums x ms) := by
  induction ms generalizing s with
  | nil => simp [addSums,sums,Members.norm,Members.base,PatchBatch.coefficient,BlockMass.mass_sum]
  | cons u ms ih =>
    rw [List.foldl_cons,ih]
    simp [addSums,sums,Members.norm,Members.base,PatchBatch.coefficient,BlockMass.mass_sum,memberStep,absNumerator,Nat.add_assoc]

theorem step_eq (x : Input) :
    (List.range (count x)).map (Storage.read x.2.2.2)=x.2.2.2 := by
  apply List.ext_getElem
  · simp [count]
  · intro j hj hj'
    simp [Storage.read,Coordinates.read,hj']

def sumsPlan : Algorithm (fun x : Input => (x,sums x x.2.2.2)) :=
  ((Algorithm.rangeFoldKeeping step).prepare (fun x : Input => (count x,x,(0,0,0,0)))).congr (fun x => by
    refine Prod.ext rfl ?_
    change (List.range (count x)).foldl (step x) (0,0,0,0)=_
    unfold step
    rw [← List.foldl_map,step_eq,fold_sums]
    simp [addSums])

def writeAt (x : Input) (j : Nat) : Update.Entry :=
  let u := Storage.read x.2.2.2 j
  (u.1,nextWord x.2.2.1 u)

theorem writes_eq (x : Input) : (List.range (count x)).map (writeAt x)=writes x.2.2.1 x.2.2.2 := by
  change (List.range (count x)).map ((fun u : Member => (u.1,nextWord x.2.2.1 u)) ∘ Storage.read x.2.2.2)=_
  rw [← List.map_map,step_eq]
  rfl

def writesPlan : Algorithm (fun x : Input => (x,writes x.2.2.1 x.2.2.2)) :=
  (Algorithm.fillRows count writeAt).congr (fun x => Prod.ext rfl (writes_eq x))

def output (x : Input) : Result :=
  (writes x.2.2.1 x.2.2.2,sums x x.2.2.2)

def plan : Algorithm (fun x : Input => (x,output x)) :=
  (sumsPlan.thenDo (writesPlan.first Sums)).map (fun y => (y.1.1,y.1.2,y.2))

def work (x : Input) : Nat := 5*count x+10

theorem plan_cost (x : Input) : plan.cost x=work x := by
  change 1+(2*count x+4)+(count x+1+(2*count x+3))+1=_
  unfold work
  omega

instance : Growth count := by unfold count; exact Growth.projectedLength _
instance : Growth work := by unfold work; infer_instance

set_option maxHeartbeats 3000000 in
-- The two fixed-width passes retain the shared state and response.
noncomputable def region : VerifiedRegion (fun x : Input => (x,output x)) :=
  verified_bounded(plan,work,fun x => (plan_cost x).le)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Input × Result) => y=(x,output x)⟩ (fun x => C*total work x) := region.word
#machine_check word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.MemberWords
