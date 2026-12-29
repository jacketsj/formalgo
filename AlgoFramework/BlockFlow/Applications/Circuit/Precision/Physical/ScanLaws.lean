import BlockFlow.Applications.Circuit.Precision.Physical.Scan

/-! Exact unflagged countdown prefix observations and charges.
These lemmas allow a source proof to extend the forward invariant
one gate at a time and the reverse invariant one consumed gate
at a time, while retaining the actual metered body charge.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical.Scan
open Engine

variable {P A : Type}

theorem run_iterate (f : State P A → State P A) (n : Nat) (x : State P A) :
    Countdown.run flag f n x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Countdown.run,flag,ih,Function.iterate_succ_apply]

theorem charge_succ (f : State P A → State P A) (price : State P A → Nat)
    (n : Nat) (x : State P A) :
    Countdown.charge flag f price (n+1) x =
      Countdown.charge flag f price n x+price (f^[n] x)+2 := by
  induction n generalizing x with
  | zero => simp [Countdown.charge,flag]; omega
  | succ n ih =>
    change price x+2+Countdown.charge flag f price (n+1) (f x) =
      price x+2+Countdown.charge flag f price n (f x)+price (f^[n+1] x)+2
    rw [ih,Function.iterate_succ_apply]
    omega

end BlockFlow.Applications.Circuit.Precision.Physical.Scan
