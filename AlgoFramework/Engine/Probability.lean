import Engine.Handlers
import Mathlib.Probability.ProbabilityMassFunction.Monad

namespace Engine
open scoped ENNReal

universe u

variable {A B : Type u}

/-- The outcomes that fail the predicate have total probability at most `δ`. -/
def Almost (p : PMF A) (P : A → Prop) (δ : ℝ≥0∞) : Prop :=
  p.toOuterMeasure {a | ¬P a} ≤ δ

/-- A continuation may choose its distribution using the preceding result. -/
theorem Almost.bind {p : PMF A} {f : A → PMF B}
    {P : A → Prop} {Q : B → Prop} {δ ε : ℝ≥0∞} (h : Almost p P δ)
    (next : ∀ a ∈ p.support, P a → Almost (f a) Q ε) :
    Almost (p >>= f) Q (δ + ε) := by
  let bad : Set A := {a | ¬P a}
  let fails : Set B := {b | ¬Q b}
  change (p.bind f).toOuterMeasure fails ≤ δ + ε
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    (∑' a, p a * (f a).toOuterMeasure fails) ≤
        (∑' a, (bad.indicator p a + p a * ε)) := by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases good : P a
      · rw [Set.indicator_of_notMem (show a ∉ bad from fun hbad => hbad good), zero_add]
        by_cases supported : a ∈ p.support
        · exact mul_le_mul_right (next a supported good) _
        · simp only [(p.apply_eq_zero_iff a).2 supported, zero_mul, le_refl]
      · rw [Set.indicator_of_mem (show a ∈ bad from good)]
        have total : (f a).toOuterMeasure fails ≤ 1 := by
          rw [PMF.toOuterMeasure_apply, ← (f a).tsum_coe]
          exact ENNReal.tsum_le_tsum fun _ => Set.indicator_apply_le fun _ => le_rfl
        calc
          p a * (f a).toOuterMeasure fails ≤ p a * 1 := mul_le_mul_right total _
          _ ≤ p a + p a * ε := by simp
    _ = p.toOuterMeasure bad + ε := by
      rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, p.tsum_coe,
        one_mul]
    _ ≤ δ + ε := add_le_add h le_rfl

/-- Keep the possible outcomes of a distribution. -/
def outcomes (p : PMF A) : SetM A := p.support

@[simp] theorem outcomes_pure (a : A) : outcomes (pure a : PMF A) = pure a :=
  PMF.support_pure a

@[simp] theorem outcomes_bind (p : PMF A) (f : A → PMF B) :
    outcomes (p >>= f) = (outcomes p >>= fun a => outcomes (f a)) :=
  PMF.support_bind p f

theorem possible_outcomes (p : PMF A) : Possible (outcomes p) := p.support_nonempty

@[simp] theorem almost_zero {p : PMF A} {P : A → Prop} :
    Almost p P 0 ↔ Guarantees (outcomes p) P := by
  simp only [Almost, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left,
    Set.mem_setOf_eq, not_not, Guarantees, outcomes, SetM.run]

namespace Method

variable {X I : Type} {Response : I → Type}

theorem outcomes_interpret (p : Method Response X) (provide : ∀ i, PMF (Response i)) :
    outcomes (p.interpret provide) = p.interpret (fun i => outcomes (provide i)) := by
  induction p with
  | done => exact outcomes_pure _
  | call i k ih => simp only [interpret, outcomes_bind, ih]

theorem Ensures.random {p : Method Response X} {P : X → Prop} (h : p.Ensures P)
    (provide : ∀ i, PMF (Response i)) : Almost (p.interpret provide) P 0 := by
  rw [almost_zero, outcomes_interpret]
  exact h.interpret _

end Method
end Engine
