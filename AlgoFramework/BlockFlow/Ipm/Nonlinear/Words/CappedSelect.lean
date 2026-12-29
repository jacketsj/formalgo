import Engine.FixedGridTrialStaged
import MachineKit.VerifiedWord

/-! A stopped sampler with an explicit block-call fuel counter. The
static forest, top heap, and dynamic tables remain in the returned
frame. Stopping is checked before drawing. Only an affordable block
selection spends fuel, so an exhausted trial can still make price
updates. A distinct code reports an unaffordable block. -/
namespace Engine.FixedGrid.Storage.CappedSelect
open Engine.NaturalMassTree MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

abbrev Env := Shape × SamplerTables × SamplerParams × Nat
abbrev Input := Env × Nat × Mutable × (Nat × Nat)
abbrev Frame := Env × Nat × Mutable
abbrev Retained := Env × Mutable
abbrev Result := Nat × Nat
abbrev Output := Result × Retained

def options (e : Env) : Nat := e.1.1+e.1.2.1

def idleCode (e : Env) : Nat := options e
def stopCode (e : Env) : Nat := options e+1
def rejectCode (e : Env) : Nat := options e+2

def hitStop (x : Input) : Prop := x.1.2.2.2 ≤ x.2.2.1.1.2.2
instance (x : Input) : Decidable (hitStop x) := inferInstanceAs (Decidable (_ ≤ _))

def request (x : Input) : SampleInput :=
  ((x.1.1.1,x.1.1.2.1),x.1.2.1,tree x.1.1 x.2.2.1,x.1.2.2.1,x.2.2.2)

def choose (x : Input) : Nat × Frame := (sample (request x),x.1,x.2.1,x.2.2.1)

/-- The code preserves the original selector numbering. The two
terminal sentinels cannot be interpreted as a local option. -/
def code (e : Env) (b j : Nat) : Nat :=
  if j < e.1.1 then j else
  if j < options e then (if b=0 then rejectCode e else j) else idleCode e

def debit (e : Env) (b j : Nat) : Nat :=
  if j < e.1.1 then b else if j < options e then b-1 else b

def finish (x : Nat × Frame) : Output :=
  ((code x.2.1 x.2.2.1 x.1,debit x.2.1 x.2.2.1 x.1),x.2.1,x.2.2.2)

def stoppedOutput (x : Input) : Output := ((stopCode x.1,x.2.1),x.1,x.2.2.1)

def output (x : Input) : Output :=
  if hitStop x then stoppedOutput x else finish (choose x)

def selectPlan : Algorithm choose :=
  (samplePlanStaged.first Frame).prepare (fun x : Input => (request x,x.1,x.2.1,x.2.2.1))

def livePlan : Algorithm (fun x : Input => finish (choose x)) := selectPlan.map finish

def plan : Algorithm output :=
  Algorithm.branch hitStop (Algorithm.act stoppedOutput) livePlan

def work (x : Input) : Nat := 2*x.1.1.2.2.1+2*x.1.2.2.1.2.2+26

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := samplePlanStaged_cost_le (request x)
  have h₂ := samplePlan_cost_le (request x)
  change samplePlan.cost (request x) ≤ 2*x.1.1.2.2.1+2*x.1.2.2.1.2.2+19 at h₂
  change 1+max 1 (1+samplePlanStaged.cost (request x)+1) ≤ _
  unfold work
  omega

instance : Growth work := by
  letI : Growth (fun x : Input => x.1.1.2.2.1) := Growth.projectedNat _
  letI : Growth (fun x : Input => x.1.2.2.1.2.2) := Growth.projectedNat _
  unfold work
  infer_instance

-- The retained sampler elaborates both the top and forest traversals
-- through the enclosing guard and returns their original buffers.
set_option maxHeartbeats 3000000 in
noncomputable def region : VerifiedRegion output := verified_bounded(plan,work,plan_cost)

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Input) (y : Output) => y = output x⟩ (fun x => C*total work x) := region.word

#machine_check word

/-- The state and static descriptors are retained on every path. -/
theorem retained (x : Input) : (output x).2=(x.1,x.2.2.1) := by
  simp only [output]
  split <;> rfl

/-- The stopped branch has no dependency on the draw pair. -/
theorem stopped (x : Input) (h : hitStop x) :
    (output x).1=(stopCode x.1,x.2.1) := by simp [output,h,stoppedOutput]

/-- Exact live result in terms of the existing two-level sampler. -/
theorem live (x : Input) (h : ¬hitStop x) :
    (output x).1=(code x.1 x.2.1 (sample (request x)),debit x.1 x.2.1 (sample (request x))) := by
  simp [output,h,finish,choose]

theorem price (x : Input) (h : ¬hitStop x) (hh : sample (request x) < x.1.1.1) :
    (output x).1=(sample (request x),x.2.1) := by simp [live x h,code,debit,hh]

theorem idle (x : Input) (h : ¬hitStop x) (hh : options x.1 ≤ sample (request x)) :
    (output x).1=(idleCode x.1,x.2.1) := by
  have hp : ¬sample (request x) < x.1.1.1 := by unfold options at hh; omega
  simp [live x h,code,debit,hp,not_lt_of_ge hh]

theorem block (x : Input) (h : ¬hitStop x) (hp : x.1.1.1 ≤ sample (request x))
    (hq : sample (request x) < options x.1) (hb : 0 < x.2.1) :
    (output x).1=(sample (request x),x.2.1-1) := by
  simp [live x h,code,debit,not_lt_of_ge hp,hq,Nat.ne_of_gt hb]

theorem rejected (x : Input) (h : ¬hitStop x) (hp : x.1.1.1 ≤ sample (request x))
    (hq : sample (request x) < options x.1) (hb : x.2.1=0) :
    (output x).1=(rejectCode x.1,0) := by
  simp [live x h,code,debit,not_lt_of_ge hp,hq,hb]

end Engine.FixedGrid.Storage.CappedSelect

namespace Engine.FixedGrid.Storage.CappedSelect

-- Actual shared top and conditional-tree descent, as in the existing
-- sampler regression, now with the stop and block-fuel guards.
private def testTables : SamplerTables :=
  ([(0,3,1,2,4),(3,1,9,0,1)],[0,1,2,1],[999,0,5,2,3,0,2,3,0,0,0])
private def testHeap : List Nat := [0,10,5,5,2,3,5,0,2,0,3,0,1,4,0,0]
private def testInput (b stop : Nat) (x y : Nat) : Input :=
  (((2,3,3,8),testTables,(12,12,2),stop),b,(([],[],0),testHeap),x,y)

example : (output (testInput 0 1 0 11)).1 = (0,0) := by decide
example : (output (testInput 1 1 2 0)).1 = (2,0) := by decide
example : (output (testInput 0 1 2 0)).1 = (7,0) := by decide
example : (output (testInput 3 1 6 11)).1 = (4,2) := by decide
example : (output (testInput 0 1 10 0)).1 = (5,0) := by decide
example : (output (testInput 0 0 2 0)).1 = (6,0) := by decide

end Engine.FixedGrid.Storage.CappedSelect
