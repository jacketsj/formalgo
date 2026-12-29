import BlockFlow.Impl.Fair.WeightSimulation

/-!
# Refinement of all signed rounds

The action list in the rational semantics is represented by its
running sum and the number of completed rounds. A cut makes all
earlier actions irrelevant, just as in the source recursion.
-/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec

variable {n m L d l v r B : ℕ} {j : Job n m L}

def Outcome (sum : Fin m → ℚ) (k : ℕ)
    (y : Sum (Vector Bool n) (List (Fin m → ℚ))) (s : State) : Prop :=
  match y with
  | .inl S => Hit s S
  | .inr xs => flag s = 0 ∧ xs.length = k ∧
      s.1.2.2.2 = List.ofFn (encode ∘ (sum + xs.sum))

-- Sketch: An earlier action is prepended to the returned list.
-- Associativity identifies this with adding it to the running total.
theorem prepend (sum f : Fin m → ℚ) (k : ℕ)
    {y : Sum (Vector Bool n) (List (Fin m → ℚ))} {s : State}
    (h : Outcome (sum+f) k y s) : Outcome sum (k+1) (y.map id (List.cons f)) s := by
  cases y with
  | inl S => exact h
  | inr xs => simpa [Outcome,add_assoc] using h

theorem run_next (j : Job n m L) (z : Fin L → ℚ × ℚ) (sum : Fin m → ℚ)
    (k : ℕ) (marks : List Nat) :
    run (k+1) (pack j z sum (k+1) (0,marks)) =
      run k (step (pack j z sum (k+1) (0,marks))) := by
  rfl

namespace Valid
variable (h : Valid j d l v r B)
include h

-- Sketch: On the action branch, transfer the new pair width and
-- one unit of the accumulation budget to the induction hypothesis.
theorem run_exact (k : ℕ) {t q : ℕ} {z : Fin L → ℚ × ℚ} {sum : Fin m → ℚ}
    (hz : ∀ i, Trace.Pair t (z i)) (ht : t + k * growth j d l v ≤ B)
    (hs : Running j q sum) (hq : q + k ≤ 2^l) (marks : List Nat) :
    ∃ y, evalRat (source j k z) = some y ∧
      Outcome sum k y (run k (pack j z sum k (0,marks))) := by
  induction k generalizing t q z sum marks with
  | zero =>
    refine ⟨.inr [],?_,rfl,rfl,?_⟩
    · rw [source,runWeightsM]; rfl
    · rw [List.sum_nil,add_zero]; rfl
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    have hzB : ∀ i, Trace.Pair B (z i) :=
      fun i => ⟨(hz i).1.mono (by omega),(hz i).2.mono (by omega)⟩
    obtain ⟨a,he,hd,ha⟩ := h.response hzB sum (k+1) (0,marks)
    unfold respond at he
    rw [source,runWeightsM,evalRat_bind,he,Option.bind_some,run_next]
    cases a with
    | inl S =>
      have hh := step_hit hd
      rw [run_hit hh]
      exact ⟨.inl S,rfl,hh⟩
    | inr a =>
      have hgood := ha a rfl
      obtain ⟨z',marks',hu,hz',hx⟩ :=
        h.step_action hz (by omega) hs (by omega) k (0,marks) a hgood hd
      obtain ⟨y,hy,hr⟩ := ih hz' (by omega) (accumulate hs hgood.1) (by omega) marks'
      unfold changeWeights at hu
      unfold source at hy
      rw [hx]
      refine ⟨_,?_,prepend sum a.flow k hr⟩
      simp only [evalRat_bind,hu,hy,Option.bind_some]
      rfl

end Valid

end BlockFlow.Impl.Fair.WeightLoop
