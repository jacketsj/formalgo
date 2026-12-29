import Engine.IterationDriver

/-! Bounded execution for oracles that return either a certified successor or
a proof that the current state satisfies the goal. -/

namespace Engine.Decision

open Engine.Progress Engine.IterationDriver

variable {S : Type*} {Transition : S → S → Prop} {Success : S → Prop}

/-- The continuing and accepting cases of an oracle call. -/
abbrev Oracle (Transition : S → S → Prop) (Success : S → Prop) :=
  (s : S) → {s' : S // Transition s s'} ⊕ PLift (Success s)

/-- Call the oracle once per iteration, stopping early on acceptance. -/
def run (oracle : Oracle Transition Success) : ℕ → S → S
  | 0, s => s
  | fuel + 1, s =>
    match oracle s with
    | .inl next => run oracle fuel next.val
    | .inr _ => s

/-- Keep the oracle result with its state for the stop and step interface. -/
private abbrev Cached (T : S → S → Prop) (G : S → Prop) :=
  (s : S) × ({s' : S // T s s'} ⊕ PLift (G s))

private def accepted (c : Cached Transition Success) : Prop :=
  ∃ h, c.2 = .inr h

private def liftCertificate (cert : LogDescent Transition (fun _ => False)) :
    LogDescent (fun a b : Cached Transition Success => Transition a.1 b.1) accepted where
  invariant c := cert.invariant c.1
  potential c := cert.potential c.1
  floor := cert.floor
  ratio := cert.ratio
  rate := cert.rate
  floor_pos := cert.floor_pos
  ratio_pos := cert.ratio_pos
  rate_pos := cert.rate_pos
  log_ratio := cert.log_ratio
  floor_le c := cert.floor_le c.1
  progress h _ ht := cert.progress h id ht

private def implementation (oracle : Oracle Transition Success)
    (cert : LogDescent Transition (fun _ => False)) (s : S) (valid : cert.invariant s) :
    Implementation (liftCertificate (Success := Success) cert) (Cached Transition Success) where
  project := id
  initial := ⟨s, oracle s⟩
  stop c := c.2.isRight
  step c := match c.2 with
    | .inl next => ⟨next.val, oracle next.val⟩
    | .inr _ => c
  initial_valid := valid
  stop_iff c := by cases h : c.2 <;> simp [accepted, h]
  step_sound c _ hs := by
    change c.2.isRight = false at hs
    cases h : c.2 with
    | inl next => exact next.property
    | inr yes => simp [h] at hs

private theorem run_eq (oracle : Oracle Transition Success)
    (cert : LogDescent Transition (fun _ => False)) (s : S) (valid : cert.invariant s)
    (fuel : ℕ) :
    ((implementation oracle cert s valid).run fuel).1 = run oracle fuel s := by
  let impl := implementation oracle cert s valid
  change (impl.runFrom fuel ⟨s, oracle s⟩).1 = _
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases h : oracle s with
    | inl next =>
      simpa [Implementation.runFrom, runBounded, impl, implementation, run, h]
        using ih next.val (cert.progress valid id next.property).1
    | inr yes => simp [Implementation.runFrom, runBounded, impl, implementation, run, h]

/-- The invariant holds under any bound on oracle calls. -/
theorem run_valid (oracle : Oracle Transition Success)
    (cert : LogDescent Transition (fun _ => False)) {s : S} (valid : cert.invariant s)
    (fuel : ℕ) : cert.invariant (run oracle fuel s) := by
  rw [← run_eq oracle cert s valid]
  exact (implementation oracle cert s valid).run_valid fuel

/-- A strict bound on the number of continuing iterations guarantees success. -/
theorem run_correct (oracle : Oracle Transition Success)
    (cert : LogDescent Transition (fun _ => False)) {s : S} (valid : cert.invariant s)
    {upper : ℝ} {fuel : ℕ} (initial_le : cert.potential s ≤ upper)
    (enough : (Real.log upper - Real.log cert.floor) / cert.rate < (fuel : ℝ)) :
    Success (run oracle fuel s) ∧ cert.invariant (run oracle fuel s) := by
  let impl := implementation oracle cert s valid
  have proof := impl.run_correct initial_le enough
  obtain ⟨acceptedProof, _⟩ := proof.1
  rw [← run_eq oracle cert s valid]
  exact ⟨acceptedProof.down, proof.2⟩

/-- A sufficient fuel choice using the initial potential and a real ceiling. -/
noncomputable def budget (cert : LogDescent Transition (fun _ => False)) (s : S) : ℕ :=
  ⌈(Real.log (cert.potential s) - Real.log cert.floor) / cert.rate⌉₊ + 1

theorem run_budget_correct (oracle : Oracle Transition Success)
    (cert : LogDescent Transition (fun _ => False)) {s : S} (valid : cert.invariant s) :
    Success (run oracle (budget cert s) s) ∧ cert.invariant (run oracle (budget cert s) s) := by
  apply run_correct oracle cert valid le_rfl
  unfold budget
  rw [Nat.cast_succ]
  exact (Nat.le_ceil _).trans_lt (lt_add_one _)

end Engine.Decision
