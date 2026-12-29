import Engine.DyadicDraw
import BlockFlow.Gen.FiniteLawPMF

/-!
# Solver tapes from the fair-bit interface

Every trial is an indexed table of pairs of dyadic words. The
method consumes a prescribed number of fresh bits for each trial.
The law of the complete list is the rational tape law already
used by the quarter-failure estimate.
-/

namespace BlockFlow.Gen

open Engine Engine.Independent

variable {Q A : Type} {R : Q → Type}

/-- Store the outcomes of a fixed number of independent calls. -/
def repeatDraw (p : Method R A) : ℕ → Method R (List A)
  | 0 => pure []
  | n + 1 => do
    let x ← p
    let xs ← repeatDraw p n
    pure (x :: xs)

-- Sketch: Pay the given allowance once per call.
theorem repeatDraw_within (p : Method R A) {price : Q → ℕ} {b : ℕ}
    (hp : p.Within price b) (n : ℕ) :
    (repeatDraw p n).Within price (n * b) := by
  induction n with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [repeatDraw, Nat.succ_mul, Nat.add_comm]
    exact hp.bind fun _ => ih.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Both point masses are the reciprocal of the finite size.
theorem uniform_lawPMF (A : Type) [Fintype A] [Nonempty A] :
    PMF.uniformOfFintype A = lawPMF (Law.uniform A) := by
  ext x
  rw [PMF.uniformOfFintype_apply, lawPMF_apply, Law.uniform]
  simp [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos, Fintype.card_pos]

-- Sketch: Unfold one independent call and recurse on the tail.
theorem repeatDraw_law [Fintype A] [Nonempty A] (p : Method R A)
    (provide : ∀ q, PMF (R q)) (h : p.interpret provide = PMF.uniformOfFintype A) (n : ℕ) :
    (repeatDraw p n).interpret provide = tapePMF (Law.uniform A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatDraw, Method.interpret_bind, h, uniform_lawPMF, tapePMF]
    simp only [Method.interpret_bind, ih]
    rfl

end BlockFlow.Gen
