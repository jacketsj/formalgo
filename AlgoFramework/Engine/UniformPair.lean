import Engine.StopTape
import Engine.MethodGather
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Composing uniform finite draws

Combine two fresh uniform outcomes through any bijective pairing.
The resulting method has the sum of their pathwise fees. The
probability statement is independent of the serving interface.
-/

namespace Engine.Coin

variable {A B C Q : Type} {R : Q → Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]

-- Sketch: Only the unique preimage contributes to the two mass
-- sums. Its probability is the inverse product of the cardinalities.
theorem uniform_pair (e : A × B ≃ C) :
    (PMF.uniformOfFintype A).bind (fun a =>
      (PMF.uniformOfFintype B).map fun b => e (a,b)) = PMF.uniformOfFintype C := by
  ext c
  obtain ⟨⟨a,b⟩, rfl⟩ := e.surjective c
  rw [PMF.bind_apply, tsum_eq_single a]
  · simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
    rw [tsum_eq_single b]
    · rw [if_pos rfl]
      symm
      apply ENNReal.mul_inv
      · right; simp
      · left; simp
    · intro x hx
      simp [Ne.symm hx]
  · intro x hx
    simp [PMF.map_apply, Ne.symm hx]

-- Sketch: A one-element sample space has total mass at its only point.
theorem pure_uniform [Subsingleton A] (a : A) :
    PMF.pure a = PMF.uniformOfFintype A := by
  ext x
  simp [Subsingleton.elim x a, PMF.uniformOfFintype_apply, Fintype.card_eq_one_iff.mpr ⟨a,
    fun b => Subsingleton.elim b a⟩]

/-- Draw two outcomes in order and encode them in a single value. -/
def pair (p : Method R A) (q : Method R B) (e : A × B ≃ C) : Method R C := do
  let a ← p
  let b ← q
  pure (e (a,b))

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] in
-- Sketch: The pairing itself is a pure operation.
theorem pair_within {p : Method R A} {q : Method R B} {price : Q → ℕ} {m n : ℕ}
    (hp : p.Within price m) (hq : q.Within price n) (e : A × B ≃ C) :
    (pair p q e).Within price (m + n) :=
  hp.bind fun _ => hq.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Interpret both binds under the given probability service.
theorem pair_uniform (provide : ∀ q, PMF (R q)) {p : Method R A} {q : Method R B}
    (hp : p.interpret provide = PMF.uniformOfFintype A)
    (hq : q.interpret provide = PMF.uniformOfFintype B) (e : A × B ≃ C) :
    (pair p q e).interpret provide = PMF.uniformOfFintype C := by
  simp only [pair, Method.interpret_bind, hp, hq]
  exact uniform_pair e

end Engine.Coin
