import Engine.Order

/-! Author-facing adaptive recurrence rules. Construction and observation
are ordinary kernel operations; progress and work need only be proved on
states satisfying an invariant for the original input. -/
namespace Engine.Kernel

variable {A S B : Type}

/-- Initialize an internal state, update it while active, and observe the result. -/
def recurrenceFrom (setup : Kernel A S) (g : S → Prop) (body : Kernel S S)
    (result : S → B) : Kernel A B :=
  (setup.thenDo (loop g body)).map result

/-- A recurrence initialized by an ordinary input-dependent function. -/
def recurrence (init : A → S) (g : S → Prop) (body : Kernel S S) (result : S → B) : Kernel A B :=
  recurrenceFrom (act init) g body result

/-- A decreasing rank pays for control flow, while a uniform multiple of
that same rank pays for the variable work of each body run. Construction
may take its own input-dependent work and produce any related initial state.
All progress obligations are restricted to the invariant. -/
theorem runs_recurrenceFrom (setup : Kernel A S) (g : S → Prop) (body : Kernel S S)
    (result : S → B) (I : A → S → Prop) (rank : A → S → Nat) (C : Nat)
    {build estimate : A → Nat} {goal : A → B → Prop}
    (initial : setup.RunsIn (fun x s => I x s ∧ rank x s ≤ estimate x) build)
    (step : ∀ x s, I x s → g s → ∃ t k,
      body.run s t k ∧ I x t ∧ rank x t < rank x s ∧ k + C * rank x t ≤ C * rank x s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrenceFrom setup g body result).RunsIn goal (fun x => build x + estimate x) := by
  obtain ⟨K, hk⟩ := initial
  refine ⟨K + (C + 1) + 2, ?_⟩
  intro x
  have advance : ∀ s, I x s → g s → ∃ t k,
      body.run s t k ∧ I x t ∧ 1 + k + (C + 1) * rank x t ≤ (C + 1) * rank x s := by
    intro s hs hg
    obtain ⟨t, k, hr, ht, hd, hcost⟩ := step x s hs hg
    refine ⟨t, k, hr, ht, ?_⟩
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
    omega
  have started : (setup.thenDo (loop g body)).Meets x (fun s => I x s ∧ ¬ g s)
      (K * (build x + 1) + ((C + 1) * estimate x + 1)) :=
    (hk x).thenDo (fun s hs =>
      (meets_loop (I x) (fun s => (C + 1) * rank x s) advance hs.1).weaken
        (fun _ ht => ht) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs.2) _))
  refine (started.map result (fun s hs => finish x s hs.1 hs.2)).weaken (fun _ hy => hy) ?_
  change K * (build x + 1) + ((C + 1) * estimate x + 1) + 1 ≤
    (K + (C + 1) + 2) * (build x + estimate x + 1)
  have hb := Nat.mul_le_mul_left K (show build x + 1 ≤ build x + estimate x + 1 by omega)
  have he := Nat.mul_le_mul_left (C + 1) (show estimate x ≤ build x + estimate x + 1 by omega)
  have hover : 2 ≤ 2 * (build x + estimate x + 1) := by omega
  calc
    _ ≤ K * (build x + estimate x + 1) + (C + 1) * (build x + estimate x + 1) +
        2 * (build x + estimate x + 1) := by omega
    _ = _ := by simp only [Nat.add_mul]

/-- Pure initialization contributes only constant abstract work. -/
theorem runs_recurrence (init : A → S) (g : S → Prop) (body : Kernel S S) (result : S → B)
    (I : A → S → Prop) (rank : A → S → Nat) (C : Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (step : ∀ x s, I x s → g s → ∃ t k,
      body.run s t k ∧ I x t ∧ rank x t < rank x s ∧ k + C * rank x t ≤ C * rank x s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g body result).RunsIn goal (fun x => rank x (init x)) := by
  have setup : (act init).RunsIn (fun x s => I x s ∧ rank x s ≤ rank x (init x)) (fun _ => 0) :=
    ⟨1, fun x => meets_act init ⟨initial x, Nat.le_refl _⟩⟩
  simpa only [recurrence, Nat.zero_add] using
    runs_recurrenceFrom (act init) g body result I rank C setup step finish

/-- For uniformly bounded operations, strict rank decrease pays for each
iteration. The local proof supplies a body run satisfying the next invariant. -/
theorem runs_recurrence_rank (init : A → S) (g : S → Prop) (body : Kernel S S) (result : S → B)
    (I : A → S → Prop) (rank : A → S → Nat) (work : Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (step : ∀ x s, I x s → g s → body.Meets s (fun t => I x t ∧ rank x t < rank x s) work)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g body result).RunsIn goal (fun x => rank x (init x)) := by
  apply runs_recurrence init g body result I rank work initial _ finish
  intro x s hs hg
  obtain ⟨t, k, hrun, ⟨hi, hd⟩, hk⟩ := step x s hs hg
  have hpay := Nat.mul_le_mul_left work (Nat.succ_le_of_lt hd)
  rw [Nat.mul_succ] at hpay
  exact ⟨t, k, hrun, hi, hd, by omega⟩

/-- Ordinary mathematical updates need only an invariant and a strict
rank decrease, plus initialization and the result law. -/
theorem runs_recurrence_action (init : A → S) (g : S → Prop) (next : S → S) (result : S → B)
    (I : A → S → Prop) (rank : A → S → Nat) {goal : A → B → Prop}
    (initial : ∀ x, I x (init x))
    (step : ∀ x s, I x s → g s → I x (next s) ∧ rank x (next s) < rank x s)
    (finish : ∀ x s, I x s → ¬ g s → goal x (result s)) :
    (recurrence init g (act next) result).RunsIn goal (fun x => rank x (init x)) :=
  runs_recurrence_rank init g (act next) result I rank 1 initial
    (fun x s hs hg => meets_act next (step x s hs hg)) finish

end Engine.Kernel
