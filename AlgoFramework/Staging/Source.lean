import Staging.Rules

/-!
# Source proof independent of representations

LLM-generated; not checked by a human.
-/

namespace Staging

variable {O G S I Y : Type}

/-- Only mathematical states, observations and source work occur in this statement. -/
def Solves (A : Model O G S) (body : Program O G) (init : I → S)
    (observe : S → Y → Prop) (valid : I → Y → Prop) (work : I → Nat) : Prop :=
  ∀ x, ∃ u n y, Run A body (init x) u n ∧ n ≤ work x ∧ observe u y ∧ valid x y

end Staging
