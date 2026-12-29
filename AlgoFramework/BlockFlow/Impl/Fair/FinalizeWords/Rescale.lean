import BlockFlow.Impl.Fair.FinalizeWords.Scalar
import Engine.RationalBroadcast
import Engine.RationalScatterFoldBounds

/-! # Rescale a corrected flow

Consume the old flow as the destination of a guarded aligned
addition. The shared shrink factor is computed once. A separate
broadcast multiplies each completed sum by that factor.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords.Rescale
open Engine Engine.RationalWords WeightLoop MachineKit.Control

abbrev Input := Field × Column × Column
abbrev Saved := ZipFold.Input × Field

def prepare (x : Input) : Saved :=
  (((x.1.1,x.2.1.length,1,x.2.2),1,x.2.1),x.1)

def scale (x : Saved) : Broadcast.Input := (x.2.1,3,x.2.2,x.1.2.2)

def pair (x : Input) : Saved := (ZipFold.output (prepare x).1,shrink x.1)
def output (x : Input) : Column := (Broadcast.output (scale (pair x))).2

def sumPlan : Algorithm pair :=
  ((shrinkPlan.first (Column × Column)).map prepare).thenDo (Broadcast.zip.first Field)

def plan : Algorithm output :=
  ((sumPlan.map scale).thenDo Broadcast.plan).map Prod.snd

def price (C m : Nat) :=
  let t := Guard.work (C,0,zero,zero)+4
  fee C+fee C+fee C+1+(m*t+3)+1+(m+1+(2*m+3)+1+(m*t+3)+1)+1

def work (x : Input) := price x.1.1 x.2.1.length

theorem sum_length (x : Input) : (pair x).1.2.2.length = x.2.1.length :=
  ScatterFold.output_length ZipFold.size ZipFold.term (prepare x).1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  let u := (pair x).1.2.2.length
  let m := x.2.1.length
  let C := x.1.1
  let t := Guard.work (C,0,zero,zero)+4
  change fee C+fee C+fee C+1+(m*t+3)+1+(u+1+(2*u+3)+1+(u*t+3)+1)+1 ≤ _
  rw [show u = m from sum_length x]
  exact le_rfl

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 1500000 in
instance : Growth work := by
  unfold work price fee Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def shrinkCode := compile_invariant_region(shrinkTree)
noncomputable def sumTree : InvariantProgram sumPlan.kernel :=
  .thenDo (.thenDo (.retain shrinkCode shrinkTree (Column × Column))
    (.infer (Kernel.act prepare))) (.retain ZipFold.code ZipFold.tree Field)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo sumTree (.infer (Kernel.act scale)))
    (.cached Broadcast.code Broadcast.tree)) (.infer _)

set_option maxHeartbeats 5000000 in
-- Compile the three charged regions once for reuse by finalization.
noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.FinalizeWords.Rescale
