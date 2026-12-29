import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Statement
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Randomness

set_option linter.all false

/-! # Joint allowance for the fair tape and the scalar program

Every group contains an edge. When each block contains a group,
K ≤ m and the additional cost of scanning all blocks is absorbed
by the main term. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow

variable {I : BlockInstance} {f₀ : Fin I.m → ℝ} {L ε δ : ℝ}

theorem blocks_le_edges (full : Function.Surjective I.block) : I.K ≤ I.m := by
  have h := Fintype.card_le_of_surjective (I.block ∘ I.group)
    (full.comp (show Function.Surjective I.group from I.group_nonempty))
  simpa using h

private theorem factors (I : BlockInstance) (T : ℕ) (hk : I.K ≤ I.m) :
    let k := max 1 I.arity
    let s := I.m * k^2 * (k^2 + T)
    I.m * k ≤ s ∧ sizeFactor I T ≤ 2*s := by
  intro k s
  have h1 : 1 ≤ k := le_max_left _ _
  have h2 : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ h1
  have h3 : I.m ≤ I.m * k^2 := Nat.le_mul_of_pos_right _ (h1.trans h2)
  have h4 : I.K * (1 + T) ≤ s :=
    Nat.mul_le_mul (hk.trans h3) (Nat.add_le_add_right (h1.trans h2) _)
  exact ⟨Nat.mul_le_mul h3 (h2.trans (Nat.le_add_right _ _)),
    by rw [two_mul]; exact Nat.add_le_add_left h4 _⟩

/-- The logarithm is the binary ceiling of the input scale. -/
noncomputable def nearLinearWork (C : ℝ) (p : ℕ) (I : BlockInstance)
    (f₀ : Fin I.m → ℝ) (L ε δ : ℝ) (T : ℕ) : ℝ :=
  let k : ℝ := ↑(max 1 I.arity)
  let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
  C * I.m * k^2 * (k^2 + T) * (L / Real.sqrt ε) * ((b : ℝ) + 1)^p

-- Sketch: Promote both logarithmic powers to the larger exponent,
-- then add the two bounds before rounding the allowance.
theorem jointWork (a : ℕ) (A : ℝ) (hA : 0 < A) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ, ∀ {I : BlockInstance} {f₀ : Fin I.m → ℝ}
        {L ε δ : ℝ} (h : Valid I f₀ L ε δ) (hk : I.K ≤ I.m) (T : ℕ),
      (bitBudget h a : ℝ) + allowance A j I f₀ L ε δ T ≤ nearLinearWork C p I f₀ L ε δ T := by
  obtain ⟨D,hD,q,hq⟩ := blockRandomBits a
  refine ⟨2*D+4*A,by positivity,max q j,?_⟩
  intro I f₀ L ε δ h hk T
  let k := max 1 I.arity
  let s := I.m * k^2 * (k^2 + T)
  let b := Gen.scaleBits (max 2 (I.R f₀ L ε δ))
  let x := L / Real.sqrt ε
  have hx : 0 ≤ x := div_nonneg (zero_le_one.trans h.smooth.1) (Real.sqrt_nonneg _)
  have hb : (1 : ℝ) ≤ b+1 := by simp
  have hs : (I.m : ℝ) * k ≤ s := by exact_mod_cast (factors I T hk).1
  have ht : (sizeFactor I T : ℝ) ≤ 2*s := by exact_mod_cast (factors I T hk).2
  have hbits : (bitBudget h a : ℝ) ≤ D * s * x * 2 * ((b:ℝ)+1)^(max q j) := by
    apply (hq h).trans
    rw [if_pos hk, Nat.cast_one, one_add_one_eq_two, mul_assoc D]
    gcongr
    · exact le_max_left _ _
  have hops : (allowance A j I f₀ L ε δ T : ℝ) ≤
      A * (2*s) * x * 2 * ((b:ℝ)+1)^(max q j) := by
    unfold allowance blockFactor
    dsimp only
    rw [if_pos hk, Nat.cast_one, one_add_one_eq_two]
    apply (Nat.floor_le (by unfold x at hx; positivity)).trans
    gcongr
    · exact le_max_right _ _
  apply (add_le_add hbits hops).trans
  change _ ≤ (2*D+4*A) * I.m * (k:ℝ)^2 * ((k:ℝ)^2 + T) * x * ((b:ℝ)+1)^(max q j)
  unfold s
  push_cast
  exact le_of_eq (by ring)

end Formalgo.Algorithms.BlockConvexFlow
