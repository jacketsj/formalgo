import Engine.Allowance

/-!
# Separately accounting for deterministic subroutine calls

Attach an extra question type to an open method. After supplying a
deterministic function for these calls, forwarded computations run
unchanged. Counting the extra calls can ignore all forwarded work.
-/

namespace Engine.Method.Extra

variable {Q I O A : Type} {R : Q → Type}

/-- Leave the original interface intact on the right branch. -/
def Response (I O : Type) (R : Q → Type) : I ⊕ Q → Type
  | .inl _ => O
  | .inr q => R q

def pass : Reduction R (Response I O R) :=
  fun q => ask (R := Response I O R) (.inr q)

def supply (f : I → O) : Reduction (Response I O R) R
  | .inl i => pure (f i)
  | .inr q => ask q

def price (c : I → ℕ) : I ⊕ Q → ℕ := Sum.elim c (fun _ => 0)

-- Sketch: One forwarded request has the original continuation and
-- each response leaves the supply function unchanged.
theorem pass_supply (p : Method R A) (f : I → O) :
    (p.link pass).link (supply f) = p := by
  induction p with
  | done => rfl
  | call q k ih => exact congrArg (Method.call q) (funext ih)

-- Sketch: No forwarded question uses the left branch.
theorem pass_free (p : Method R A) (c : I → ℕ) :
    (p.link (pass (O := O))).Within (price c) 0 := by
  induction p with
  | done => exact Nat.zero_le _
  | call q k ih => exact fun x =>
      Accounts.weaken (ih x) (fun _ t h => show 0 + t ≤ 0 from by omega)

end Engine.Method.Extra
