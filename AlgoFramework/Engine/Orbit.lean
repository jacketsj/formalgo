import Engine.Call
import Engine.SingleCharge

/-! Connect an ordinary while loop to invariants and path budgets. The input
and the proof's index can be absent from the running state. -/
namespace Engine.Dynamics
variable {I S B : Type}

/-- An ordinary guarded function determines a transition system. The
return value is the last state, so different callers may observe it differently. -/
def whileDo (more : S → Prop) (next : S → S) : Dynamics S S where
  step s t := more s ∧ t = next s
  returns s t := ¬ more s ∧ t = s

variable {start : I → S} {more : S → Prop} {next : S → S} {P : I → Nat → S → Prop}
  {tracked : S → S → Nat} {fee : S → Nat} {cap : I → Nat} {goal : I → B → Prop}

/-- The invariant used in an ordinary inductive proof may ignore the clock. -/
theorem invariant (start : I → S) (more : S → Prop) (next : S → S) (inv : I → S → Prop)
    (initial : ∀ i, inv i (start i))
    (move : ∀ i s, inv i s → more s → inv i (next s)) :
    (whileDo more next).Tracks start (fun i _ s => inv i s) := by
  refine (whileDo more next).track start (fun i _ s => inv i s) initial ?_
  rintro i _ s _ h ⟨active, rfl⟩
  exact move i s h active

namespace Tracks

/-- Prove one more fact, using earlier facts on the same trajectory. -/
theorem maintain (h : (whileDo more next).Tracks start P tracked)
    (inv : I → S → Prop) (initial : ∀ i, inv i (start i))
    (move : ∀ i n s, P i n s → inv i s → more s → inv i (next s)) :
    (whileDo more next).Tracks start (fun i _ s => inv i s) tracked := by
  refine h.derive (fun i _ s => inv i s) initial ?_
  rintro i n s _ hs hi ⟨active, rfl⟩
  exact move i n s hs hi active

/-- Bound the number of iterations by exhibiting a fresh member of a
finite set on each one. The author need not choose a numerical rank. -/
theorem countNew {K : Type*} (h : (whileDo more next).Tracks start P tracked)
    (keys : I → Finset K) (done : I → S → K → Prop)
    (keep : ∀ i n s, P i n s → more s → ∀ k ∈ keys i, done i s k → done i (next s) k)
    (fresh : ∀ i n s, P i n s → more s →
      ∃ k ∈ keys i, ¬ done i s k ∧ done i (next s) k) :
    (whileDo more next).Budget start (fun _ _ => 1) (fun i => (keys i).card) := by
  refine h.singleChargeUnit keys done (fun _ _ => 1) ?_ ?_
  · rintro i n s _ hs ⟨hg, rfl⟩
    exact keep i n s hs hg
  · rintro i n s _ hs ⟨hg, rfl⟩ _
    obtain ⟨k, hk, before, after⟩ := fresh i n s hs hg
    exact ⟨k, hk, before, after, le_rfl⟩

/-- Export the invariant at loop exit as an ordinary composable contract.
The implementation of a step can itself be any independently verified program. -/
theorem loop {body : Kernel S S} (h : (whileDo more next).Tracks start P tracked)
    (time : (whileDo more next).Budget start (fun s _ => fee s + 1) cap)
    (step : body.Triple (fun s a => s = a ∧ more s) (fun s t => t = next s) fee) :
    (Kernel.loop more body).Triple (fun i a => start i = a)
      (fun i s => ¬ more s ∧ ∃ n, P i n s) cap := by
  have localStep : body.Triple (fun s a => s = a ∧ more a)
      (fun s a => ∃ t, (whileDo more next).step s t ∧ t = a) fee := by
    apply step.use
    rintro s _ ⟨rfl, hg⟩
    exact ⟨_, ⟨rfl, hg⟩, le_rfl, fun t ht => ⟨t, ⟨hg, ht⟩, rfl⟩⟩
  refine (Kernel.Triple.traverse (rep := Eq) more fee time localStep).refine ?_
  rintro i _ ⟨stop, t, path, rfl⟩
  exact ⟨stop, h.reached path⟩

/-- Conclude an ordinary loop proof from any independently established
bound on the number of steps. -/
theorem run (h : (whileDo more next).Tracks start P tracked)
    (time : (whileDo more next).Budget start (fun _ _ => 1) cap)
    (answer : S → B) (finish : ∀ i n s, P i n s → ¬ more s → goal i (answer s)) :
    (Kernel.recurrence start more (Kernel.act next) answer).RunsIn goal cap := by
  have pass := h.loop (fee := fun _ => 0) time
    (Kernel.Triple.action next (by rintro _ _ ⟨rfl, _⟩; rfl))
  have enter : (Kernel.act start).Triple Eq (fun i a => start i = a) (fun _ => 0) :=
    .action start (by rintro _ _ rfl; rfl)
  have result := (enter.thenDo pass).map (R := goal) answer (by
    rintro i s ⟨stop, n, hs⟩
    exact finish i n s hs stop)
  simpa only [Kernel.recurrence, Kernel.recurrenceFrom, Nat.zero_add] using result.close

/-- Initialization and each update may call arbitrarily priced subroutines.
The asserted budget includes one unit per pass through the loop. -/
theorem runCalls (h : (whileDo more next).Tracks start P tracked)
    (build : I → Nat) (fee : S → Nat)
    (time : (whileDo more next).Budget start (fun s _ => fee s + 1) cap)
    (answer : S → B) (finish : ∀ i n s, P i n s → ¬ more s → goal i (answer s)) :
    (Kernel.iterateCalls start build more next fee answer).RunsIn goal
      (fun i => build i + cap i) := by
  have pass := h.loop (fee := fee) time
    (Kernel.Triple.call (f := next) (time := fee)
      (by rintro _ _ ⟨rfl, _⟩; rfl) (by rintro _ _ ⟨rfl, _⟩; exact le_rfl))
  have enter : (Kernel.call start build).Triple Eq (fun i a => start i = a) build :=
    .call (by rintro _ _ rfl; rfl) (by rintro _ _ rfl; exact le_rfl)
  exact ((enter.thenDo pass).map answer (by
    rintro i s ⟨stop, n, hs⟩
    exact finish i n s hs stop)).close

end Tracks
end Engine.Dynamics
