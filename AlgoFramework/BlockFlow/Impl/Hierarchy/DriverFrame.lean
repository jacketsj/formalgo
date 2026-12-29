import BlockFlow.Impl.Hierarchy.DriverStep

/-! # Driver entry and exit

Allocate the singleton frame. When all levels are committed,
emit the complete ordered family and final cursor. A bounded
level failure inside the graph search still yields labels, just
as in the represented hierarchy builder.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine MachineKit.Control

def size (x : Input) := x.2.2.2.1.1
def start (x : Input) : State := ((1,size x,x.2.1,List.range (size x)),x.1,x.2.2)

def initPlan : Algorithm start :=
  ((Algorithm.fillRows size (fun _ i => i)).map
    (fun z => ((1,size z.1,z.1.2.1,z.2),z.1.1,z.1.2.2))).congr
      (by intro x; simp [start])

def initWork (x : Input) := size x+1+(2*size x+3)+1

def reply (z : SuffixWords.Keep × Nat × Context) : Output :=
  (1,z.1.2,z.2.2.2.2.2)

def finish (s : State) := reply (SuffixWords.materialize s.1,s.2)

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

instance : Growth initWork := by unfold initWork size; infer_instance

noncomputable def initCode := compile_moving_region(initPlan.kernel)
noncomputable def initRegion : VerifiedRegion start :=
  VerifiedRegion.ofBound initPlan initCode initWork (fun _ => le_rfl)

noncomputable def replyRegion : VerifiedRegion reply := verified_moving_action(reply)

noncomputable def familyRegion : VerifiedRegion SuffixWords.materialize :=
  ⟨SuffixWords.program,(inferInstance : Growth SuffixWords.work),_,SuffixWords.fullCode⟩

noncomputable def finishRegion : VerifiedRegion finish :=
  (familyRegion.first (Nat × Context)).thenDo replyRegion

theorem start_eq {N M : Nat} (G : Digraph N M) (a : Fin M → ℚ)
    (ctrl : Control) (xs : List Nat) (i L c : Nat) :
    start (L,c,ctrl,graph G a,xs,i) =
      (SuffixWords.input (PrefixData.start N) c,L,ctrl,graph G a,xs,i) := by
  rw [SuffixWords.input,FrameWords.start]
  rfl

theorem finish_eq {N : Nat} (s : PrefixData N) (c : Nat) (hc : FrameWords.Bounded c s)
    (ctx : Context) :
    finish (SuffixWords.input s c,0,ctx) = (1,SuffixWords.familyTable s,ctx.2.2.2) := by
  rw [finish,SuffixWords.exact_output s c hc]
  rfl

end BlockFlow.Impl.Hierarchy.DriverWords
