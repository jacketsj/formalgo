import Engine.StoppedHistory
import Engine.FamilyBudget

/-! Invariants and independent budgets for an ordinary guarded loop. -/

namespace Engine

/-- A deterministic guarded iteration from a fixed initial state. -/
structure Loop (S : Type) where
  start : S
  more : S → Prop
  next : S → S
  [test : DecidablePred more]

namespace Loop

open scoped BigOperators

variable {S : Type}

/-- The transition system consisting of genuine guarded steps. -/
def dynamics (l : Loop S) := Dynamics.whileDo l.more l.next

/-- Run for a fixed horizon, stuttering once the guard is false. -/
def run (l : Loop S) (n : Nat) :=
  @History.runWhile S l.more l.test l.next l.start n

/-- A state predicate valid throughout every finite prefix of the loop. -/
def Invariant (l : Loop S) (P : S → Prop) : Prop :=
  l.dynamics.Tracks (fun _ : Unit => l.start) (fun _ _ s => P s)

/-- A bound on the cumulative fee of every finite genuine prefix. -/
def Bound (l : Loop S) (fee : S → Nat) (budget : Nat) : Prop :=
  l.dynamics.Budget (fun _ : Unit => l.start) (fun s _ => fee s) (fun _ => budget)

/-- Establish an invariant by induction over the guarded steps. -/
theorem invariant (l : Loop S) (P : S → Prop) (init : P l.start)
    (move : ∀ s, P s → l.more s → P (l.next s)) : l.Invariant P :=
  Dynamics.invariant (fun _ : Unit => l.start) l.more l.next (fun _ s => P s)
    (fun _ => init) (fun _ s => move s)

variable {l : Loop S} {P Q : S → Prop}

namespace Invariant

/-- Combine two facts established for the same loop. -/
theorem and (h : l.Invariant P) (g : l.Invariant Q) :
    l.Invariant (fun s => P s ∧ Q s) :=
  Dynamics.Tracks.and h g

/-- Establish a new invariant using an earlier invariant at each step. -/
theorem maintain (h : l.Invariant P) (Q : S → Prop) (init : Q l.start)
    (move : ∀ s, P s → Q s → l.more s → Q (l.next s)) : l.Invariant Q :=
  Dynamics.Tracks.maintain h (fun _ s => Q s) (fun _ => init) (fun _ _ s => move s)

/-- Charge a fee to the decrease of a nonnegative potential. -/
theorem bound (h : l.Invariant P) (fee credit : S → Nat)
    (pay : ∀ s, P s → l.more s → fee s + credit (l.next s) ≤ credit s) :
    l.Bound fee (credit l.start) := by
  refine Dynamics.Tracks.budget h (fun s _ => fee s) (fun _ s => credit s) ?_
  rintro _ _ s _ hs ⟨active, rfl⟩
  exact pay s hs active

/-- A strict rank decrease pays one unit for each genuine step. -/
theorem rounds (h : l.Invariant P) (rank : S → Nat)
    (drop : ∀ s, P s → l.more s → rank (l.next s) < rank s) :
    l.Bound (fun _ => 1) (rank l.start) := by
  refine Dynamics.Tracks.rounds h (fun _ s => rank s) ?_
  rintro _ _ s _ hs ⟨active, rfl⟩
  exact drop s hs active

end Invariant

namespace Bound

variable {fee g : S → Nat} {budget total : Nat}

/-- Enlarge an established budget. -/
theorem weaken (h : l.Bound fee budget) (le : budget ≤ total) :
    l.Bound fee total :=
  Dynamics.Budget.weaken h (fun _ => le)

/-- Add independent charges on the same trajectory. -/
theorem add (h : l.Bound fee budget) (hg : l.Bound g total) :
    l.Bound (fun s => fee s + g s) (budget + total) :=
  Dynamics.Budget.add h hg

/-- Multiply a fee and its budget by a common constant. -/
theorem scale (h : l.Bound fee budget) (c : Nat) :
    l.Bound (fun s => c * fee s) (c * budget) :=
  Dynamics.Budget.scale h c

/-- Add any finite family of independently established prefix budgets. -/
theorem sum {J : Type*} (indices : Finset J) (fee : J → S → Nat) (caps : J → Nat)
    (each : ∀ j ∈ indices, l.Bound (fee j) (caps j)) :
    l.Bound (fun s => ∑ j ∈ indices, fee j s) (∑ j ∈ indices, caps j) :=
  Dynamics.Budget.sum indices (fun j s _ => fee j s) (fun j _ => caps j) each

/-- Change a fee by a local comparison justified by an invariant. -/
theorem mono (h : l.Bound fee budget) (inv : l.Invariant P)
    (le : ∀ s, P s → l.more s → g s ≤ fee s) : l.Bound g budget := by
  refine Dynamics.Budget.mono h ?_
  rintro _ s _ reach ⟨active, rfl⟩
  obtain ⟨_, hs⟩ := Dynamics.Tracks.reached inv (i := ()) reach
  exact le s hs active

/-- Reprice a fee with additional credit from the initial state. -/
theorem amortize (h : l.Bound fee budget) (inv : l.Invariant P) (credit : S → Nat)
    (pay : ∀ s, P s → l.more s → g s + credit (l.next s) ≤ fee s + credit s) :
    l.Bound g (budget + credit l.start) := by
  refine Dynamics.Budget.amortize h (fun _ s => credit s) ?_
  rintro _ s _ reach ⟨active, rfl⟩
  obtain ⟨_, hs⟩ := Dynamics.Tracks.reached inv (i := ()) reach
  exact pay s hs active

/-- A unit-fee budget guarantees that the invariant holds at the stopped history. -/
theorem finish {n : Nat} (h : l.Bound (fun _ => 1) n)
    (inv : l.Invariant P) : P (l.run n) ∧ ¬ l.more (l.run n) := by
  letI := l.test
  obtain ⟨k, hk, path, stopped⟩ :=
    History.runWhile_budget l.more l.next l.start n (fun _ _ p => h (i := ()) p)
  exact ⟨inv (i := ()) path, stopped⟩

end Bound
end Loop
end Engine
