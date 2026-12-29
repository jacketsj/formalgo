import BlockFlow.Impl.Hierarchy.DriverMachine
import BlockFlow.Impl.Hierarchy.RationalBuilder
import BlockFlow.Impl.Level.Replay

/-! # Replay one rounded hierarchy step

The only source hypothesis is indexed by the current prefix.
Its cost and label cap may be justified using the public bound
on the total frame count. Both halves of the equality see the
same old frames and start at the same position of the tape.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Gen.IncidentPack BlockFlow.Impl.Services

variable {N M : ℕ} (G : Digraph N M) (a : Fin M → ℚ)
    (B r : ℕ) (ctrl : Control) (s : PrefixData N) (xs : List Nat)

def floorRat (D : ℕ) (z : ℚ) : Method (OpRet ℚ) ℚ := pure (gridFloorRat D z)

def levelMethod :=
  Level.roundedPublicLevelM floorRat ((refinementDataPlan s).value.input (Incidence.make G) a) B r

def levelInput (i : Nat) : LevelInput :=
  let d := (refinementDataPlan s).value.input (Incidence.make G) a
  (refresh ctrl s.length,PackedGraph.ParentWords.staticWords G d.top d.capacity d.members,xs,i)

def state (c k i : Nat) : State := (SuffixWords.input s c,k,ctrl,graph G a,xs,i)

def Agrees (call : Call) (c : Nat) : Prop :=
  ∀ (s : PrefixData N), FrameWords.Bounded c s → s.length ≤ (hierarchyStepsPlan N M B).value →
    ∀ xs i, ∃ Q j,
      Level.Replay.run xs (levelMethod G a B r s) i = (some Q,j) ∧
      (call (levelInput G a ctrl s xs i)).2.1 = List.ofFn Q ∧
      (call (levelInput G a ctrl s xs i)).1.2.2.2 = j ∧ ∀ v, Q v ≤ c

theorem invoke_eq {c : Nat} (h : FrameWords.Bounded c s) (k i : Nat) :
    invoke (state G a ctrl s xs c k i) =
      (levelInput G a ctrl s xs i,SuffixWords.input s c,k,ctrl) := by
  refine Prod.ext ?_ (saved _)
  change request (refresh ctrl (MemberWords.output (SuffixWords.input s c)).1.1,
    graph G a,xs,i) (MemberWords.output (SuffixWords.input s c)) = _
  rw [retained]
  exact request_eq G a s (refresh ctrl s.length) xs i c h

theorem append_eq (Q : Fin N → ℕ) (c : Nat) :
    append (SuffixWords.input s c,List.ofFn Q) = SuffixWords.input (s.push Q) c := by
  simp [append,SuffixWords.input,PrefixData.push_length,FrameWords.push]

variable {call : Call} {c : Nat}

theorem step_eq (hc : FrameWords.Bounded c s) (hk : Keeps call)
    {i j k : Nat} {Q : Fin N → ℕ}
    (hl : (call (levelInput G a ctrl s xs i)).2.1 = List.ofFn Q)
    (hi : (call (levelInput G a ctrl s xs i)).1.2.2.2 = j) :
    step call (state G a ctrl s xs c (k+1) i) =
      state G a ctrl (s.push Q) xs c k j := by
  obtain ⟨hg,ht,_⟩ := hk (levelInput G a ctrl s xs i)
  have he : (call (levelInput G a ctrl s xs i)).1.2.2 = (xs,j) := Prod.ext ht hi
  unfold step
  rw [invoke_eq G a ctrl s xs hc]
  simp only [release,erase,hl,he,hg,append_eq]
  rfl

-- Sketch: Couple one invocation. The source pushes Q and
-- the machine appends the corresponding contiguous frame.
theorem advance (hk : Keeps call) (ha : Agrees G a B r ctrl call c)
    (hc : FrameWords.Bounded c s) (h : s.length ≤ (hierarchyStepsPlan N M B).value)
    (k i : Nat) :
    ∃ s' j, FrameWords.Bounded c s' ∧ s'.length = s.length+1 ∧
      Level.Replay.run xs (roundedAdvanceM floorRat (Incidence.make G) a B r s) i = (some s',j) ∧
      step call (state G a ctrl s xs c (k+1) i) =
        state G a ctrl s' xs c k j := by
  obtain ⟨Q,j,hr,hl,hi,hq⟩ := ha s hc h xs i
  refine ⟨s.push Q,j,hc.push hq,s.push_length Q,?_,step_eq G a ctrl s xs hc hk hl hi⟩
  exact Level.Replay.bind xs hr (fun q => pure (s.push q)) |>.trans rfl

end BlockFlow.Impl.Hierarchy.DriverWords
