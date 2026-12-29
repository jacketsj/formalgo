import Engine.Method

namespace Engine.Method

/-- An admissible path through a method can return the given answer. -/
inductive Returns {Q A : Type} {R : Q → Type} : Method R A → A → Prop where
  | done (a : A) : Returns (.done a) a
  | call {q : Q} {k : R q → Method R A} {a : A} (r : R q) :
    Returns (k r) a → Returns (.call q k) a

variable {Q J A B : Type} {R : Q → Type} {T : J → Type}

theorem ensures_iff (p : Method R A) (P : A → Prop) :
    p.Ensures P ↔ ∀ a, p.Returns a → P a := by
  induction p with
  | done x =>
    constructor
    · intro h a ha
      cases ha
      exact h
    · intro h
      exact h x (.done x)
  | call q k ih =>
    constructor
    · intro h a ha
      cases ha with
      | call r hr => exact (ih r).mp (h r) a hr
    · intro h r
      exact (ih r).mpr fun a ha => h a (.call r ha)

@[simp] theorem returns_pure (x a : A) :
    (pure x : Method R A).Returns a ↔ x = a := by
  change Returns (.done x : Method R A) a ↔ x = a
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .done x

@[simp] theorem returns_ask (q : Q) (r : R q) :
    (ask q : Method R (R q)).Returns r :=
  .call r (.done r)

theorem returns_bind (p : Method R A) (f : A → Method R B) (b : B) :
    (p >>= f).Returns b ↔ ∃ a, p.Returns a ∧ (f a).Returns b := by
  induction p with
  | done x =>
    constructor
    · intro h
      exact ⟨x, .done x, h⟩
    · rintro ⟨a, ha, h⟩
      cases ha
      exact h
  | call q k ih =>
    change Returns (.call q fun r => k r >>= f) b ↔ _
    constructor
    · intro h
      cases h with
      | call r hr =>
        obtain ⟨a, ha, hb⟩ := (ih r).mp hr
        exact ⟨a, .call r ha, hb⟩
    · rintro ⟨a, ha, hb⟩
      cases ha with
      | call r hr => exact .call r ((ih r).mpr ⟨a, hr, hb⟩)

theorem Returns.link {p : Method R A} {f : Reduction R T} {a : A}
    (h : (p.link f).Returns a) : p.Returns a := by
  induction p with
  | done x =>
    cases h
    exact .done _
  | call q k ih =>
    change ((f q) >>= fun r => (k r).link f).Returns a at h
    obtain ⟨r, _, hr⟩ := (returns_bind _ _ _).mp h
    exact .call r (ih r hr)

theorem returns_map (f : A → B) (p : Method R A) (b : B) :
    (f <$> p).Returns b ↔ ∃ a, p.Returns a ∧ f a = b := by
  rw [← bind_pure_comp, returns_bind]
  simp

end Engine.Method
