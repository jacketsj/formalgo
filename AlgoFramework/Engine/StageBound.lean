import Engine.Keyed
import Engine.StreamCompiler

/-! Expose the time guarantee in logical input units, hiding the internal
row width. The ordinary machine theorem on physical inputs remains available. -/
namespace Engine.Stage
open Formalgo MachineKit

variable {S : Type}

/-- A single state shared by all requests. The capacity field is immaterial. -/
def globalSpec (s : Stage S) := Access.model (fun _ => s.initial) (fun _ => s.step)

/-- The representation is restricted to one fixed-width row layout. The
physical machine must solve its specification on *all* physical inputs. -/
def LinearRows (s : Stage S) : Prop :=
  ∃ w : ℕ, 0 < w ∧ ∃ (ops : List WordRAM.Operation) (time : Input → ℕ) (C : ℕ),
    (tdWordRAM ops).SolvableWithin (s.keyed w) time ∧
    (∀ p ys, (s.keyed w).valid (keyedInput w p) ys ↔ s.perKey.valid p ys) ∧
    ∀ p, time (keyedInput w p) ≤ C * MachineKit.length p

/-- Only a constant amount of storage is reserved for the shared state. -/
def LinearStream (s : Stage S) : Prop :=
  ∃ (w : ℕ) (ops : List WordRAM.Operation) (time : Input → ℕ) (C : ℕ),
    (tdWordRAM ops).SolvableWithin (s.spec w) time ∧
    (∀ p : Input, ∀ ys, (s.spec w).valid (w,p.2) ys ↔ s.globalSpec.valid p ys) ∧
    ∀ p : Input, time (w,p.2) ≤ C * (p.2.length + 1)

theorem linearRows_of_compiled {s : Stage S} {w : ℕ} {ops : List WordRAM.Operation}
    (compiled : ∃ c : ℕ, (tdWordRAM ops).SolvableWithin (s.keyed w)
      (fun p => c * MachineKit.length p)) (positive : 0 < w) : LinearRows s := by
  obtain ⟨c, run⟩ := compiled
  refine ⟨w,positive,ops,_,c*w,run,s.keyed_valid_iff positive,?_⟩
  intro p
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [keyedInput, MachineKit.length, List.length_map, Nat.mul_add, Nat.mul_one]
  have le := Nat.mul_le_mul_right p.2.length positive
  rw [Nat.one_mul] at le
  rw [Nat.mul_comm p.1]
  omega

theorem linearStream_of_compiled {s : Stage S} {w : ℕ} {ops : List WordRAM.Operation}
    (compiled : ∃ c : ℕ, (tdWordRAM ops).SolvableWithin (s.spec w)
      (fun p => c * MachineKit.length p)) : LinearStream s := by
  obtain ⟨c, run⟩ := compiled
  refine ⟨w,ops,_,c*(w+1),run,?_,?_⟩
  · intro p ys
    have go (a : S) (xs : MachineKit.Requests) :
        Access.outputs (fun n i x state => if n < w then (0,state) else s.step i x state)
          w a xs = Access.outputs (fun _ => s.step) p.1 a xs := by
      induction xs generalizing a with
      | nil => rfl
      | cons pair xs ih =>
        rcases pair with ⟨i,x⟩
        simp [Access.outputs,ih]
    exact iff_of_eq (congrArg (ys = ·) (go s.initial p.2))
  · intro p
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [MachineKit.length, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

end Engine.Stage
