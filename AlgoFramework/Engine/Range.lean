import Engine.KernelLaws

/-! Indexed loops are ordinary kernel compositions. The counter is local to
the body and its update is part of the same abstract step. -/
namespace Engine.Kernel
variable {A B : Type}

/-- Save a local counter alongside the state, and project it away on exit. -/
def withCounter (start : A → Nat) (body : Kernel (A × Nat) (B × Nat)) : Kernel A B :=
  (act (fun x => (x, start x))).thenDo (body.thenDo (act Prod.fst))

/-- Scan while the counter is below the current length. The body can choose
its own counter update, including advancing by more than one. -/
def rangeLoop (len : A → Nat) (step : Kernel (A × Nat) (A × Nat)) : Kernel A A :=
  withCounter (fun _ => 0) (loop (fun s => s.2 < len s.1) step)

/-- A unit-work update at each successive index. -/
def forRange (len : A → Nat) (update : A → Nat → A) : Kernel A A :=
  rangeLoop len (act (fun s => (update s.1 s.2, s.2 + 1)))

/-- Initialization and projection each cost one unit. -/
theorem Meets.withCounter {start : A → Nat} {body : Kernel (A × Nat) (B × Nat)}
    {x : A} {P : B → Prop} {budget : Nat}
    (h : body.Meets (x, start x) (fun y => P y.1) budget) :
    (withCounter start body).Meets x P (budget + 2) := by
  have init : (act (fun x => (x, start x))).Meets x (fun s => s = (x, start x)) 1 :=
    meets_act _ rfl
  have finish : (body.thenDo (act Prod.fst)).Meets (x, start x) P (budget + 1) :=
    h.thenDo (fun _ hy => meets_act Prod.fst hy)
  exact (init.thenDo (by rintro _ rfl; exact finish)).weaken (fun _ h => h) (by omega)

/-- Use any invariant and credit function on the counter-augmented state. -/
theorem meets_counter {g : A × Nat → Prop} {body : Kernel (A × Nat) (A × Nat)}
    (start : A → Nat) (I : A × Nat → Prop) (credit work : A × Nat → Nat)
    (step : ∀ s, I s → g s → body.Meets s
      (fun t => I t ∧ 1 + work s + credit t ≤ credit s) (work s))
    {x : A} (initial : I (x, start x)) {P : A → Prop}
    (finish : ∀ s, I s → ¬ g s → P s.1) :
    (withCounter start (loop g body)).Meets x P (credit (x, start x) + 3) := by
  have h := meets_loop_of_meets I credit work step initial
  have h' := h.weaken (fun s hs => finish s hs.1 hs.2) (Nat.le_refl _)
  simpa only [Nat.add_assoc] using h'.withCounter

/-- A length-preserving step that advances the index pays for the body and
its guard with the remaining distance. -/
theorem meets_rangeLoop (len : A → Nat) (I : A × Nat → Prop) (c : Nat)
    {body : Kernel (A × Nat) (A × Nat)}
    (step : ∀ s, I s → s.2 < len s.1 → body.Meets s
      (fun t => I t ∧ len t.1 = len s.1 ∧ s.2 < t.2) c)
    {x : A} (initial : I (x, 0)) {P : A → Prop}
    (finish : ∀ s, I s → len s.1 ≤ s.2 → P s.1) :
    (rangeLoop len body).Meets x P ((1 + c) * len x + 3) := by
  let credit (s : A × Nat) := (1 + c) * (len s.1 - s.2)
  have pay (s : A × Nat) (hi : I s) (hg : s.2 < len s.1) :
      body.Meets s (fun t => I t ∧ 1 + c + credit t ≤ credit s) c := by
    apply (step s hi hg).weaken _ (Nat.le_refl _)
    rintro t ⟨ht, he, hlt⟩
    have hdrop : (len t.1 - t.2) + 1 ≤ len s.1 - s.2 := by omega
    have hmul := Nat.mul_le_mul_left (1 + c) hdrop
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact ⟨ht, by dsimp [credit]; omega⟩
  exact meets_counter (fun _ => 0) I credit (fun _ => c) pay initial
    (fun s hi hg => finish s hi (Nat.le_of_not_lt hg))

/-- For a unit-work update, an invariant indexed by the number of completed
iterations suffices. The initial length is retained throughout the scan. -/
theorem meets_forRange (len : A → Nat) (update : A → Nat → A) (I : Nat → A → Prop)
    {x : A} (initial : I 0 x)
    (step : ∀ i s, I i s → len s = len x → i < len x →
      len (update s i) = len x ∧ I (i + 1) (update s i)) :
    (forRange len update).Meets x (I (len x)) (2 * len x + 3) := by
  let inv (s : A × Nat) := I s.2 s.1 ∧ len s.1 = len x ∧ s.2 ≤ len x
  refine meets_rangeLoop len inv 1 ?_ ⟨initial, rfl, Nat.zero_le _⟩ ?_
  · intro s hs hg
    obtain ⟨hi, he, hbound⟩ := hs
    have hlt : s.2 < len x := by omega
    obtain ⟨hlen, hi'⟩ := step s.2 s.1 hi he hlt
    have hnext : s.2 + 1 ≤ len x := by omega
    apply meets_act
    exact ⟨⟨hi', hlen, hnext⟩, hlen.trans he.symm, Nat.lt_succ_self _⟩
  · intro s hs hg
    obtain ⟨hi, hlen, hbound⟩ := hs
    have he : s.2 = len x := by omega
    exact he ▸ hi

/-- The run witness, including its final invariant and work bound, is
available to adapters without unfolding the loop's representation. -/
theorem forRange_run (len : A → Nat) (update : A → Nat → A) (I : Nat → A → Prop)
    {x : A} (initial : I 0 x)
    (step : ∀ i s, I i s → len s = len x → i < len x →
      len (update s i) = len x ∧ I (i + 1) (update s i)) :
    ∃ y k, (forRange len update).run x y k ∧ I (len x) y ∧ k ≤ 2 * len x + 3 :=
  meets_forRange len update I initial step

end Engine.Kernel
