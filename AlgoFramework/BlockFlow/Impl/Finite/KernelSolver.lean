import BlockFlow.Impl.Finite.RetryWork

/-!
# Trial solver contract for the executable kernel

The program is fixed independently of every input. On each binary
tape of the advertised length it meets its public budget, and every
returned answer satisfies the saddle residual. The failure event is
stated directly about the kernel meeting the stronger success contract.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Algo BlockFlow.Ipm.Driver
open Engine Engine.Independent Engine.FixedGrid Engine.FixedGrid.Storage

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

noncomputable def allowance (r : ℕ) :=
  Retry.budget c.header r c.bitCount c.s c.arithmeticBits

def valid (t : Storage.Dynamic) := Passes S c.η (decoded c.n (coordinates S t))

-- Sketch: Transfer the cost and postcondition to the executing
-- kernel. The observed output is pinned down on every tape.
theorem pathwise (h : c.Sized) (r : ℕ) (xs : List (Fin 2)) (hx : xs.length = r * c.bitCount) :
    Retry.plan.kernel.Meets (c.retryInput r xs)
      (fun y => SlicedRetry.observe y = c.solve r xs ∧
        ∀ t, SlicedRetry.observe y = some t → c.valid t) (c.allowance r) := by
  apply (Retry.plan.correct (c.retryInput r xs)).weaken _ (c.work h r xs)
  intro y hy
  rw [hy]
  exact ⟨rfl, fun t ht => c.solve_sound h r xs hx ht⟩

def succeeds (r : ℕ) (xs : List (Fin 2)) : Prop :=
  Retry.plan.kernel.Meets (c.retryInput r xs)
    (fun y => ∃ t, SlicedRetry.observe y = some t ∧ c.valid t) (c.allowance r)

-- Sketch: Only tapes that return no payload can violate this stronger
-- kernel guarantee. Use the exact disjoint-slice probability bound.
theorem kernel_failure {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} {ε ζ : ℝ}
    (h : c.Funded rs vs ε ζ) (r : ℕ) :
    (Law.uniform (Fin 2)).probability (r * c.bitCount) (fun xs => ¬ c.succeeds r xs) ≤
      (1 / 4 : ℚ) ^ r := by
  apply le_trans _ (c.solve_failure h r)
  apply Law.probability_mono
  intro xs hx hf
  cases he : c.solve r xs with
  | none => rfl
  | some t =>
    apply False.elim
    apply hf
    refine (c.pathwise h.toSized r xs hx).weaken ?_ le_rfl
    intro y hy
    have ht := hy.1.trans he
    exact ⟨t, ht, hy.2 t ht⟩

end BlockFlow.Impl.Finite.AttemptSpec
