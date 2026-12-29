import Engine.Stochastic
import Engine.Selection

/-! Deterministic selection from the same local certificate used for IID draws. -/

namespace Engine.GreedyPolicy

open Engine.Stochastic Engine.Independent
open scoped BigOperators

variable {Ω C S : Type*}

/-- Choose an action with minimum masked successor potential. -/
def choose (p : Process Ω C) (project : C → S) (potential : S → ℚ)
    (actions : List Ω) (c : C) : Option Ω :=
  Selection.chooseMin (fun x => masked p project potential (p.step c x)) actions

/-- Take at most the allowed number of actions, returning early on acceptance. -/
def run (p : Process Ω C) (project : C → S) (potential : S → ℚ) (actions : List Ω) :
    ℕ → C → C
  | 0, c => c
  | n + 1, c =>
    if p.stop c then c else
      match choose p project potential actions c with
      | none => c
      | some x => run p project potential actions n (p.step c x)

variable [Fintype Ω] {p : Process Ω C} {law : Law Ω}

/-- Each minimum over a covering list satisfies the certificate's expected
one-step bound, regardless of action order or ties. -/
theorem step_le (cert : Certificate p law S) {actions : List Ω}
    (cover : ∀ x, x ∈ actions) {c : C} (failed : p.stop c = false) {x : Ω}
    (chosen : choose p cert.project cert.potential actions c = some x) :
    masked p cert.project cert.potential (p.step c x) ≤
      cert.factor * masked p cert.project cert.potential c := by
  let key (y : Ω) := masked p cert.project cert.potential (p.step c y)
  have least := (Selection.chooseMin_spec key chosen).2
  have weighted : key x ≤ ∑ y, law.mass y * key y := by
    calc
      key x = ∑ y, law.mass y * key x := by rw [← Finset.sum_mul, law.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (least y (cover y)) (law.nonneg y)
  simpa only [key, masked, failed, Bool.false_eq_true, if_false] using
    weighted.trans (cert.step_bound c failed)

private theorem actions_ne_nil {actions : List Ω} (cover : ∀ x, x ∈ actions)
    (law : Law Ω) : actions ≠ [] := by
  intro empty
  have zero : ∑ x, law.mass x = 0 := Finset.sum_eq_zero fun x _ =>
    False.elim (by simpa [empty] using cover x)
  rw [law.total] at zero
  exact one_ne_zero zero

/-- The greedy run obeys the geometric bound for every covering list. -/
theorem potential_le (cert : Certificate p law S) {actions : List Ω}
    (cover : ∀ x, x ∈ actions) (n : ℕ) (c : C) :
    masked p cert.project cert.potential (run p cert.project cert.potential actions n c) ≤
      masked p cert.project cert.potential c * cert.factor ^ n := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    cases hs : p.stop c with
    | true => simp [run, masked, hs]
    | false =>
      cases h : choose p cert.project cert.potential actions c with
      | none =>
        exact False.elim (actions_ne_nil cover law ((Selection.chooseMin_eq_none _ _).mp h))
      | some x =>
        simp only [run, hs, Bool.false_eq_true, if_false, h]
        calc
          _ ≤ masked p cert.project cert.potential (p.step c x) * cert.factor ^ n := ih _
          _ ≤ (cert.factor * masked p cert.project cert.potential c) * cert.factor ^ n :=
            mul_le_mul_of_nonneg_right (step_le cert cover hs h) (pow_nonneg cert.factor_nonneg n)
          _ = _ := by rw [pow_succ]; ring

/-- Once the initial geometric envelope is below one, every covering action
ordering yields acceptance within the supplied number of steps. -/
theorem run_correct (cert : Certificate p law S) {actions : List Ω} (cover : ∀ x, x ∈ actions)
    {n : ℕ} {c : C} (enough : cert.potential (cert.project c) * cert.factor ^ n < 1) :
    p.stop (run p cert.project cert.potential actions n c) = true := by
  by_contra failure
  have h := cert.failure_floor _ (Bool.eq_false_iff.mpr failure)
  have upper := potential_le cert cover n c
  have initial : masked p cert.project cert.potential c ≤ cert.potential (cert.project c) := by
    unfold masked
    split
    · exact cert.nonneg _
    · exact le_rfl
  have final := upper.trans_lt
    ((mul_le_mul_of_nonneg_right initial (pow_nonneg cert.factor_nonneg n)).trans_lt enough)
  simp only [masked, Bool.eq_false_iff.mpr failure, Bool.false_eq_true, if_false] at final
  exact (not_lt_of_ge h) final

end Engine.GreedyPolicy
