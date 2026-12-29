import CompilerLab.Work
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.FinRange

/-!
# Client proof rules for fixed prices and postprocessing

LLM-generated; not checked by a human.

These are consequences of the general rules, independent of any target,
operation, particular representation, and algorithm.
-/

namespace CompilerLab.Job

variable {S I O A B : Type}

/-- Extract a logical answer with no extra charge. Use thenDo for actual computation. -/
def observe (j : Job A) (f : A → B) : Job B := ⟨f j.result, j.work⟩

theorem Meets.observe {j : Job A} {n : ℕ} {P : A → Prop} (h : j.Meets P n)
    (f : A → B) {Q : B → Prop} (correct : ∀ a, P a → Q (f a)) :
    (j.observe f).Meets Q n :=
  ⟨correct _ h.1, h.2⟩

theorem Meets.weaken {j : Job A} {n m : ℕ} {P Q : A → Prop} (h : j.Meets P n)
    (valid : ∀ x, P x → Q x) (cost : n ≤ m) : j.Meets Q m :=
  ⟨valid _ h.1, h.2.trans cost⟩

/-- A decreasing rank supplies both fuel and a budget at a uniform price. -/
theorem loop_fixed (active : S → Bool) (step : S → Job S)
    (P : S → Prop) (rank : S → ℕ) (price : ℕ)
    (advance : ∀ s, P s → active s = true →
      (step s).Meets (fun t => P t ∧ rank t < rank s) price)
    (s : S) (hs : P s) :
    (loop active step (rank s) s).Meets (fun t => P t ∧ active t = false)
      ((price + 1) * rank s + 1) := by
  apply loop_spec active step P rank (fun t => (price + 1) * rank t) _ _ s hs le_rfl
  intro t hp ha
  obtain ⟨⟨ht, hr⟩, hw⟩ := advance t hp ha
  have hm := Nat.mul_le_mul_left (price + 1) (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at hm
  exact ⟨ht, hr, by omega⟩

theorem batch_work (model : Method A I O) (price : ℕ) (h : ∀ a i, (model a i).work ≤ price)
    (a : A) (xs : List I) : (batch model a xs).work ≤ price * xs.length := by
  induction xs generalizing a with
  | nil => simp [batch]
  | cons i xs ih =>
    simp only [batch, List.length_cons, Nat.mul_succ, Nat.add_comm _ price]
    exact Nat.add_le_add (h _ _) (ih _)

/-- All commands receive the same allowance. Actual costs can vary. -/
theorem Refines.fixed_price {impl : Method S I O} {model : Method A I O}
    {rep : S → A → Prop} {potential : S → ℕ} (h : Refines impl model rep potential)
    (price : ℕ) (hprice : ∀ a i, (model a i).work ≤ price)
    {s : S} {a : A} (hs : rep s a) (xs : List I) :
    (batch impl s xs).Meets
      (fun r => r.1 = (batch model a xs).result.1 ∧ rep r.2 (batch model a xs).result.2)
      (price * xs.length + potential s) := by
  obtain ⟨ho, hr, hc⟩ := h.batch_spec hs xs
  have := batch_work model price hprice a xs
  exact ⟨⟨ho, hr⟩, by omega⟩

end CompilerLab.Job
