import Engine.Allowance

/-!
# Reducing request prices

A bound proved with an envelope holds with every smaller pointwise
charge, including the actual time of a deterministic subroutine.
-/

namespace Engine.Method

variable {Q A : Type} {R : Q → Type} {p : Method R A}

-- Sketch: Linking every question to itself preserves every continuation.
theorem link_self (p : Method R A) : p.link (fun q => ask q) = p := by
  induction p with
  | done => rfl
  | call q k ih => exact congrArg (Method.call q) (funext ih)

-- Sketch: Bill one identical question at the smaller rate.
theorem Within.reprice {c d : Q → ℕ} {n : ℕ} (h : p.Within c n)
    (hle : ∀ q, d q ≤ c q) : p.Within d n := by
  rw [← link_self p]
  exact h.link _ (fun q => (within_ask q d).mono (hle q))

end Engine.Method
