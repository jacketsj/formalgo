import BlockFlow.Impl.Hierarchy.DriverInvoke

/-! # Commit exactly one new label frame after a level call

Retire the temporary inverse table and old top vector.
Carry the original controls and updated random tape cursor
into the next invocation.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine Engine.Library MachineKit.Control
open SuffixWords (Head)

abbrev Block := Head × List Nat

def release (z : Result) : Block × Nat × Context :=
  ((z.2.1,z.1.2.1),z.2.2.1-1,z.2.2.2,(erase z.1.1).2)

def append (z : Block) : Head :=
  (z.1.1+1,z.1.2.1,z.1.2.2.1,z.1.2.2.2 ++ z.2)

def count (z : Block) := z.1.2.2.2.length+z.2.length

def appendPlan : Algorithm append :=
  ((Algorithm.fillRows count (fun z => JoinSegments.cell z.1.2.2.2 z.2 0)).map
    (fun z => (z.1.1.1+1,z.1.1.2.1,z.1.1.2.2.1,z.2))).congr (by
      intro z
      rw [count,JoinSegments.concat_eq]
      rfl)

def step (call : Call) (s : State) : State :=
  let x := invoke s
  let z := release (call x.1,x.2)
  (append z.1,z.2)

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

noncomputable def dropRegion : VerifiedRegion release := verified_moving_action(release)

def appendPrice (x : Block) := count x+1+(2*count x+3)+1

instance : Growth appendPrice := by
  unfold appendPrice count
  infer_instance

noncomputable def appendCode := compile_moving_region(appendPlan.kernel)
noncomputable def appendRegion : VerifiedRegion append :=
  VerifiedRegion.ofBound appendPlan appendCode appendPrice (fun _ => le_rfl)

noncomputable def stepRegion {call : Call} (r : VerifiedRegion call) : VerifiedRegion (step call) :=
  ((invokeRegion.thenDo (r.first Saved)).thenDo dropRegion).thenDo (appendRegion.first (Nat × Context))

end BlockFlow.Impl.Hierarchy.DriverWords
