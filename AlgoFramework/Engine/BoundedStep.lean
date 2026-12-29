import Mathlib.Logic.Function.Iterate

/-! A mathematical recursion with a natural bound often describes a
loop that can finish early. Make the final state absorbing, so the
remaining budget does not change the answer. -/
namespace Engine.BoundedStep
variable {S : Type}

/-- The Boolean records whether another update is required. -/
def advance (test : S → Prop) [DecidablePred test] (next finish : S → S)
    (z : Bool × S) : Bool × S :=
  if z.1 then
    if test z.2 then (true,next z.2) else (false,finish z.2)
  else z

theorem stopped (test : S → Prop) [DecidablePred test] (next finish : S → S)
    (s : S) (k : Nat) :
    (advance test next finish)^[k] (false,s) = (false,s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The zero and successor equations are the entire proof obligation.
The recursive equation may be used for reasoning even when the loop
implementation uses iteration. -/
theorem run (f : Nat → S → S) (test : S → Prop) [DecidablePred test] (next finish : S → S)
    (zero : ∀ s, f 0 s = s)
    (step : ∀ k s, f (k+1) s = if test s then f k (next s) else finish s)
    (k : Nat) (s : S) :
    f k s = ((advance test next finish)^[k] (true,s)).2 := by
  induction k generalizing s with
  | zero => exact zero s
  | succ k ih =>
    rw [step, Function.iterate_succ_apply]
    by_cases h : test s
    · simpa only [if_pos h, show advance test next finish (true,s) =
        (true,next s) by simp [advance,h]] using ih (next s)
    · rw [if_neg h, show advance test next finish (true,s) =
        (false,finish s) by simp [advance,h], stopped]

theorem runElse (f : Nat → S → S) (test : S → Prop) [DecidablePred test] (finish next : S → S)
    (zero : ∀ s, f 0 s = s)
    (step : ∀ k s, f (k+1) s = if test s then finish s else f k (next s))
    (k : Nat) (s : S) :
    f k s = ((advance (fun z => ¬test z) next finish)^[k] (true,s)).2 :=
  run f (fun z => ¬test z) next finish zero
    (fun i z => by by_cases h : test z <;> simp [step, h]) k s

theorem iterate (f : Nat → S → S) (next : S → S)
    (zero : ∀ s, f 0 s = s) (step : ∀ k s, f (k+1) s = f k (next s))
    (k : Nat) (s : S) : f k s = next^[k] s := by
  induction k generalizing s with
  | zero => exact zero s
  | succ k ih => rw [step, Function.iterate_succ_apply, ih]

end Engine.BoundedStep
