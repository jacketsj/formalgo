import Engine.MethodFold
import Mathlib.Logic.Function.Iterate

/-! Bounded iteration of an open method with an arbitrary state. The count
is a source natural number, and a loop may depend on a fixed context or
invoke further methods at each iteration. -/

namespace Engine.Method

variable {Q S : Type} {R : Q → Type}

/-- Execute a method exactly `n` times, passing its answer forward as the
next state. -/
def iterateM (step : S → Method R S) : Nat → S → Method R S
  | 0, s => pure s
  | n + 1, s => step s >>= iterateM step n

/-- Substituting service implementations commutes with bounded iteration. -/
theorem iterateM_link {J : Type} {T : J → Type} (impl : Reduction R T)
    (step : S → Method R S) (n : Nat) (s : S) :
    (iterateM step n s).link impl = iterateM (fun x => (step x).link impl) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [iterateM, link_bind, ih]

/-- A uniform bound on the work of a step gives the usual multiplicative
bound on all its service requests. The compiler still pays for the loop's
control and other ordinary operations. -/
theorem Within.iterateM {step : S → Method R S} {fee : Q → Nat} {c : Nat}
    (h : ∀ s, (step s).Within fee c) (n : Nat) (s : S) :
    (Method.iterateM step n s).Within fee (n * c) := by
  induction n generalizing s with
  | zero => exact within_pure _ _
  | succ n ih =>
    rw [Method.iterateM]
    exact ((h s).bind ih).mono (by rw [Nat.succ_mul, Nat.add_comm])

end Engine.Method

namespace Engine.Provider

variable {Q A B S : Type} {R : Q → Type}

/-- Provider closure of bounded method iteration for a unit-state provider. -/
theorem unit_execute_iterateM (d : Provider R Unit) (step : S → Method R S)
    (n : Nat) (s : S) :
    (d.execute (Method.iterateM step n s)).value =
      Nat.iterate (fun t => (d.execute (step t)).value) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Method.iterateM, unit_execute_bind, ih]
    exact (Function.iterate_succ_apply _ _ _).symm

/-- The state component of a unit-state provider's fold is always `Unit`. -/
theorem run_foldMaprM (d : Provider R Unit)
    (element : A → Method R B) (combine : B → S → Method R S)
    (seed : Method R S) (xs : List A) (u : Unit) :
    (d.run (Method.foldMaprM element combine seed xs) u).value =
      (xs.foldr (fun a s => (d.execute (combine (d.execute (element a)).value s)).value)
        (d.execute seed).value, ()) := by
  cases u
  exact Prod.ext (unit_execute_foldMaprM d element combine seed xs) (Subsingleton.elim ..)

/-- The corresponding run equation for bounded method iteration. -/
theorem run_iterateM (d : Provider R Unit) (step : S → Method R S)
    (n : Nat) (s : S) (u : Unit) :
    (d.run (Method.iterateM step n s) u).value =
      (Nat.iterate (fun t => (d.execute (step t)).value) n s, ()) := by
  cases u
  exact Prod.ext (unit_execute_iterateM d step n s) (Subsingleton.elim ..)

end Engine.Provider
