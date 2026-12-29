import Engine.Progress

/-! Executable bounded iteration for logarithmic descent certificates. -/

namespace Engine.IterationDriver
open Engine.Progress

/-- A concrete implementation of an abstract certified transition system. -/
structure Implementation {S : Type*} {Transition : S → S → Prop} {Success : S → Prop}
    (cert : LogDescent Transition Success) (C : Type*) where
  project : C → S
  initial : C
  stop : C → Bool
  step : C → C
  initial_valid : cert.invariant (project initial)
  stop_iff : ∀ c, stop c = true ↔ Success (project c)
  step_sound : ∀ c, cert.invariant (project c) → stop c = false →
    Transition (project c) (project (step c))

/-- Execute at most the given number of steps, returning early on success.
The evaluator depends only on the concrete operations. -/
def runBounded {C : Type*} (stop : C → Bool) (step : C → C) : ℕ → C → C
  | 0, c => c
  | n + 1, c => if stop c then c else runBounded stop step n (step c)

namespace Implementation

variable {S C D : Type*} {Transition : S → S → Prop} {Success : S → Prop}
variable {cert : LogDescent Transition Success}

@[macro_inline] def runFrom (impl : Implementation cert C) (fuel : ℕ) (start : C) : C :=
  runBounded impl.stop impl.step fuel start

@[macro_inline] def run (impl : Implementation cert C) (fuel : ℕ) : C :=
  impl.runFrom fuel impl.initial

theorem runFrom_succ (impl : Implementation cert C) (n : ℕ) (c : C) :
    impl.runFrom (n + 1) c =
      if impl.stop (impl.runFrom n c) then impl.runFrom n c else impl.step (impl.runFrom n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    by_cases h : impl.stop c = true
    · simp [runFrom, runBounded, h]
    · simpa [runFrom, runBounded, h] using ih (impl.step c)

theorem run_succ (impl : Implementation cert C) (n : ℕ) :
    impl.run (n + 1) = if impl.stop (impl.run n) then impl.run n else impl.step (impl.run n) :=
  impl.runFrom_succ n impl.initial

theorem run_valid (impl : Implementation cert C) (n : ℕ) :
    cert.invariant (impl.project (impl.run n)) := by
  induction n with
  | zero => exact impl.initial_valid
  | succ n ih =>
    rw [run_succ]
    split
    · exact ih
    · rename_i h
      have h' : impl.stop (impl.run n) = false := Bool.eq_false_iff.mpr h
      exact (cert.progress ih (fun hs => h ((impl.stop_iff _).mpr hs))
        (impl.step_sound _ ih h')).1

theorem run_stays (impl : Implementation cert C) {i n : ℕ} (hi : i ≤ n)
    (h : impl.stop (impl.run i) = true) : impl.run n = impl.run i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [run_succ, ih, h]

/-- Any budget above the certified bound yields a successful, valid state. -/
theorem run_correct (impl : Implementation cert C) {upper : ℝ} {fuel : ℕ}
    (initial_le : cert.potential (impl.project impl.initial) ≤ upper)
    (budget : (Real.log upper - Real.log cert.floor) / cert.rate < (fuel : ℝ)) :
    Success (impl.project (impl.run fuel)) ∧ cert.invariant (impl.project (impl.run fuel)) := by
  obtain ⟨i, hi, hs⟩ := cert.exists_success (impl.project ∘ impl.run)
    impl.initial_valid initial_le (fun t _ ht => by
      have h : impl.stop (impl.run t) = false :=
        Bool.eq_false_iff.mpr (fun h => ht ((impl.stop_iff _).mp h))
      simpa only [Function.comp_apply, run_succ, h, Bool.false_eq_true, if_false]
        using impl.step_sound _ (impl.run_valid t) h) budget
  exact ⟨by rwa [impl.run_stays hi.le ((impl.stop_iff _).mpr hs)], impl.run_valid fuel⟩

/-- This fuel choice uses a real ceiling. The bounded driver accepts any
explicit natural-number budget and is executable when its operations are. -/
noncomputable def budget (impl : Implementation cert C) : ℕ :=
  ⌈(Real.log (cert.potential (impl.project impl.initial)) - Real.log cert.floor) / cert.rate⌉₊ + 1

theorem run_budget_correct (impl : Implementation cert C) :
    Success (impl.project (impl.run impl.budget)) ∧
      cert.invariant (impl.project (impl.run impl.budget)) := by
  apply impl.run_correct le_rfl
  unfold budget
  rw [Nat.cast_succ]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

/-- Transfer the certificate through a representation map by proving the
initial-state, stop-test and continuing-step equations locally. -/
@[macro_inline] def refine (coarse : Implementation cert C) (forget : D → C)
    (initial : D) (stop : D → Bool) (step : D → D)
    (initial_eq : forget initial = coarse.initial)
    (stop_eq : ∀ d, coarse.stop (forget d) = stop d)
    (step_eq : ∀ d, stop d = false → forget (step d) = coarse.step (forget d)) :
    Implementation cert D where
  project := coarse.project ∘ forget
  initial := initial
  stop := stop
  step := step
  initial_valid := by simpa [initial_eq] using coarse.initial_valid
  stop_iff d := by rw [← stop_eq]; exact coarse.stop_iff (forget d)
  step_sound d hd hs := by
    change Transition (coarse.project (forget d)) (coarse.project (forget (step d)))
    rw [step_eq d hs]
    exact coarse.step_sound _ hd ((stop_eq d).trans hs)

/-- A commuting map between certified implementations also preserves the
bounded execution. -/
structure Refines (fine : Implementation cert D) (coarse : Implementation cert C) where
  forget : D → C
  project_eq : ∀ d, coarse.project (forget d) = fine.project d
  initial_eq : forget fine.initial = coarse.initial
  stop_eq : ∀ d, coarse.stop (forget d) = fine.stop d
  step_eq : ∀ d, fine.stop d = false → forget (fine.step d) = coarse.step (forget d)

@[macro_inline] def refines_refine (coarse : Implementation cert C) (forget : D → C)
    (initial : D) (stop : D → Bool) (step : D → D)
    (initial_eq : forget initial = coarse.initial)
    (stop_eq : ∀ d, coarse.stop (forget d) = stop d)
    (step_eq : ∀ d, stop d = false → forget (step d) = coarse.step (forget d)) :
    Refines (coarse.refine forget initial stop step initial_eq stop_eq step_eq) coarse :=
  ⟨forget, fun _ => rfl, initial_eq, stop_eq, step_eq⟩

theorem Refines.runFrom_eq {fine : Implementation cert D} {coarse : Implementation cert C}
    (r : Refines fine coarse) (fuel : ℕ) (d : D) :
    r.forget (fine.runFrom fuel d) = coarse.runFrom fuel (r.forget d) := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    cases h : fine.stop d with
    | false =>
      simp only [runFrom] at ih
      simp [runFrom, runBounded, r.stop_eq, h, ih, r.step_eq d h]
    | true => simp [runFrom, runBounded, r.stop_eq, h]

theorem Refines.run_eq {fine : Implementation cert D} {coarse : Implementation cert C}
    (r : Refines fine coarse) (fuel : ℕ) :
    r.forget (fine.run fuel) = coarse.run fuel := by
  simpa [run, r.initial_eq] using r.runFrom_eq fuel fine.initial

def Refines.trans {F : Type*} {fine : Implementation cert F}
    {middle : Implementation cert D} {coarse : Implementation cert C}
    (r : Refines fine middle) (s : Refines middle coarse) : Refines fine coarse where
  forget := s.forget ∘ r.forget
  project_eq f := (s.project_eq (r.forget f)).trans (r.project_eq f)
  initial_eq := by simp [r.initial_eq, s.initial_eq]
  stop_eq f := (s.stop_eq (r.forget f)).trans (r.stop_eq f)
  step_eq f h := by
    simp only [Function.comp_apply, r.step_eq f h, s.step_eq _ ((r.stop_eq f).trans h)]

end Implementation
end Engine.IterationDriver
