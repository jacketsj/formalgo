import Engine.Concentration

/-! Failure budgets for properties of the same sequence of draws.
The properties may depend arbitrarily on one another. Only the
single-predicate concentration rules use independence between draws. -/

namespace Engine.Independent.Law

variable {Ω : Type*} [Fintype Ω]

/-- With probability at least `1 - err`, the property holds after `n` draws. -/
def Likely (d : Law Ω) (n : Nat) (err : ℚ) (P : List Ω → Prop) : Prop :=
  d.probability n (fun xs => ¬ P xs) ≤ err

namespace Likely

variable {d : Law Ω} {n : Nat} {P Q : List Ω → Prop} {e f : ℚ}

theorem iff_probability : d.Likely n e P ↔ 1 - e ≤ d.probability n P := by
  unfold Likely
  have := d.probability_complement n P
  constructor <;> intro h <;> linarith

theorem probability (h : d.Likely n e P) : 1 - e ≤ d.probability n P :=
  iff_probability.mp h

theorem mono (h : d.Likely n e P) (step : ∀ xs, xs.length = n → P xs → Q xs) :
    d.Likely n e Q :=
  iff_probability.mpr (h.probability.trans (d.probability_mono n step))

theorem weaken (h : d.Likely n e P) (budget : e ≤ f) : d.Likely n f P :=
  le_trans h budget

theorem both (hp : d.Likely n e P) (hq : d.Likely n f Q) :
    d.Likely n (e+f) (fun xs => P xs ∧ Q xs) := by
  apply le_trans _ ((d.probability_or_le n (fun xs => ¬ P xs) (fun xs => ¬ Q xs)).trans
    (add_le_add hp hq))
  exact d.probability_mono n (by intro xs _ h; exact not_and_or.mp h)

/-- Union bound for an indexed family, allowing a different error per member. -/
theorem all {ι : Type*} (s : Finset ι) {R : ι → List Ω → Prop} {err : ι → ℚ}
    (h : ∀ i ∈ s, d.Likely n (err i) (R i)) :
    d.Likely n (∑ i ∈ s, err i) (fun xs => ∀ i ∈ s, R i xs) := by
  classical
  apply le_trans _ ((d.probability_exists_le n s (fun i xs => ¬ R i xs)).trans
    (Finset.sum_le_sum h))
  apply d.probability_mono
  intro xs _ hxs
  simpa only [not_forall, exists_prop] using hxs

theorem allFin {m : Nat} {R : Fin m → List Ω → Prop} (h : ∀ i, d.Likely n e (R i)) :
    d.Likely n (m * e) (fun xs => ∀ i, R i xs) := by
  apply iff_probability.mpr
  simpa using d.probability_forall_ge n Finset.univ R e (fun i _ => h i)

theorem exists_of_lt_one (h : d.Likely n e P) (small : e < 1) :
    ∃ xs, xs.length = n ∧ P xs := by
  by_contra missing
  have low := h.probability
  have high : d.probability n P ≤ 0 := by
    rw [← d.average_const n 0]
    apply d.average_mono
    intro xs len
    have neg : ¬P xs := fun p => missing ⟨xs,len,p⟩
    simp [indicator,neg]
  linarith

end Likely

variable (d : Law Ω) (P : Ω → Prop) [DecidablePred P]

theorem likely_hit {m : Nat} (l : Nat) (h : 1 ≤ (m : ℚ) * d.event P) :
    d.Likely (m*l) (1 / 2^l) (fun xs => 0 < hits P xs) := by
  unfold Likely
  simpa only [not_lt, Nat.le_zero] using d.no_hits_le_halves P l h

theorem likely_few {n k : Nat} (l : Nat) (h : (n : ℚ) * d.event P ≤ k) :
    d.Likely n (1 / 2^l) (fun xs => hits P xs < 2*k+l) := by
  unfold Likely
  simpa only [not_lt] using d.hits_tail_le_halves P l h

end Engine.Independent.Law
