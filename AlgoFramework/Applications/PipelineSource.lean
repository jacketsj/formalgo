import Engine.Realization
import Engine.Summary
import Engine.Monitor

namespace Pipeline
open Engine

structure Operation (K : Type) where
  output : K
  release : Nat
  duration : Nat
  resource : Nat
  certified : Bool

variable {K J : Type}

def Operation.finish (op : Operation K) (ready : Nat) : Nat :=
  max ready op.release + op.duration

structure System (K : Type) where
  starts : List (K × Nat)
  operations : K → List (Operation K)

inductive Derives (s : System K) : K → Nat → Prop
  | start {k t} : (k, t) ∈ s.starts → Derives s k t
  | applyOp {k t op} : Derives s k t → op ∈ s.operations k →
      Derives s op.output (op.finish t)

def System.routing (s : System K) : Routing K Nat (Operation K) :=
  ⟨s.starts, s.operations, fun t op => (op.output, op.finish t)⟩

theorem System.realizes (s : System K) : s.routing.Realizes id (Derives s) := by
  apply Routing.Realizes.of_induction
  · intro a b op le
    exact ⟨rfl, Nat.add_le_add_right (max_le_max le (Nat.le_refl _)) _⟩
  · intro t op
    exact Nat.le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  · exact Derives.start
  · exact Derives.applyOp
  · intro P seed step k t h
    induction h with
    | start hs => exact seed hs
    | applyOp _ ho ih => exact step ih ho

def Eligible (limit : Nat) (xs : List (Operation K)) : Prop :=
  (∃ op ∈ xs, op.certified = true) ∧ (xs.map Operation.resource).sum ≤ limit

def constraint (limit : Nat) : Constraint (Operation K) (Bool × Fin (limit + 2))
    (Eligible (K := K) limit) :=
  (Constraint.any Operation.certified).both (Constraint.atMost Operation.resource limit)

def Feasible (s : System K) (limit : Nat) (members : J → List K) (j : J) (t : Nat) :
    Prop :=
  ∃ k ∈ members j, ∃ xs, s.routing.Trace k t xs ∧ Eligible limit xs

end Pipeline
