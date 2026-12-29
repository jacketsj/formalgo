import BlockFlow.Impl.Hierarchy.DriverStep

/-! # Resource contract of a physical level callback

A level preserves the immutable graph and tape, produces one
bounded label per vertex, and advances the cursor by a bounded
number of sign draws. No assumption on the semantic input
graph is needed for this storage contract.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine MachineKit.Control CMGGame.LocalSetupWords

def reserve (n H rounds : Nat) := (2*n*(H+1)+1)*(n*rounds)

def Keeps (call : Call) : Prop := ∀ x,
  let y := call x
  y.1.2.1 = x.2.1 ∧ y.1.2.2.1 = x.2.2.1 ∧
  y.2.1.length = x.2.1.1 ∧ (∀ v ∈ y.2.1, v ≤ cap x.1) ∧
  y.1.2.2.2 ≤ x.2.2.2 + reserve x.2.1.1 (depth x.1) (T x.1)

def n (s : State) := s.2.2.2.1.1
def cursor (s : State) := s.2.2.2.2.2
def shared (s : State) := (s.2.2.1,s.2.2.2.1,s.2.2.2.2.1)
def history (s : State) := s.1.2.2.2
def header (s : State) := (s.1.2.1,s.1.2.2.1)
def labels (call : Call) (s : State) := (call (invoke s).1).2.1

-- Sketch: The countdown only decrements fuel and replaces
-- the temporary workspace. Its caller restores the count.
theorem retained (x : SuffixWords.Head) : (MemberWords.output x).1 = x := by
  have h (k : Nat) (s : SuffixWords.State) :
      (Countdown.run SuffixWords.Loop.flag SuffixWords.step k s).2.1.2 = s.2.1.2 := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [Countdown.run]
      split
      · exact ih _
      · rfl
  exact Prod.ext rfl (h x.1 (SuffixWords.seed x))

theorem saved (s : State) : (invoke s).2 = (s.1,fuel s,s.2.2.1) :=
  Prod.ext (retained s.1) rfl

theorem shared_step {call : Call} (h : Keeps call) (s : State) :
    shared (step call s) = shared s := by
  obtain ⟨hg,ht,_⟩ := h (invoke s).1
  let y := call (invoke s).1
  change (s.2.2.1, (erase y.1).2.1, y.1.2.2.1) = _
  unfold y erase
  rw [hg,ht]
  rfl

theorem head_step (call : Call) (s : State) :
    (step call s).1 = append (s.1,labels call s) := by
  change append ((invoke s).2.1,labels call s) = _
  rw [saved]

theorem advance_cursor {call : Call} (h : Keeps call) (s : State) :
    cursor (step call s) ≤ cursor s + reserve (n s) (depth s.2.2.1) (T s.2.2.1) :=
  (h (invoke s).1).2.2.2.2

end BlockFlow.Impl.Hierarchy.DriverWords
