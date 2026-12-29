import Engine.Allowance
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Pure postprocessing at a method boundary

An output transformation leaves all requests and their total
charge unchanged. The law of the transformed output is a pushforward.
-/

namespace Engine.Method

variable {Q A B : Type} {R : Q → Type}

-- Sketch: The continuation returns immediately at charge zero.
theorem within_map_iff (p : Method R A) (f : A → B) (fee : Q → Nat) (n : Nat) :
    (f <$> p).Within fee n ↔ p.Within fee n := by
  change (p >>= fun a => pure (f a)).Within fee n ↔ _
  rw [Within, accounts_bind]
  exact Iff.rfl

-- Sketch: Push the pure continuation through interpretation.
theorem interpret_pmf_map (p : Method R A) (f : A → B) (serve : ∀ q, PMF (R q)) :
    (f <$> p).interpret serve = (p.interpret serve).map f := by
  change (p >>= fun a => pure (f a)).interpret serve = _
  rw [interpret_bind]
  rfl

end Engine.Method
