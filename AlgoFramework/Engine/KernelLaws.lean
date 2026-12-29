import Engine.Kernel

/-! Interface specifications and replacement of kernels by implementations
that preserve outputs within the specified work. -/
namespace Engine.Kernel

variable {A B C D : Type}

/-- A single input-dependent specification for all inputs. -/
def Solves (p : Kernel A B) (goal : A → B → Prop) (budget : A → Nat) : Prop :=
  ∀ x, p.Meets x (goal x) (budget x)

variable {p q : Kernel A B} {P Q : A → B → Prop} {a b : A → Nat}

theorem Solves.refine (h : p.Solves P a) (imp : ∀ x y, P x y → Q x y) : p.Solves Q a :=
  fun x => (h x).weaken (imp x) (Nat.le_refl _)

theorem Solves.bound (h : p.Solves P a) (bound : ∀ x, a x ≤ b x) : p.Solves P b :=
  fun x => (h x).weaken (fun _ hy => hy) (bound x)

/-- The second component's allowance may depend on the intermediate result. -/
theorem Meets.thenBudget {r : Kernel B C} {x : A} {Post : B → Prop} {Goal : C → Prop}
    {n total : Nat} {rest : B → Nat} (h : p.Meets x Post n)
    (next : ∀ y, Post y → r.Meets y Goal (rest y))
    (bound : ∀ y, Post y → n + rest y ≤ total) : (p.thenDo r).Meets x Goal total := by
  obtain ⟨y, i, hp, hy, hi⟩ := h
  obtain ⟨z, j, hr, hz, hj⟩ := next y hy
  exact ⟨z, i + j, ⟨y, i, j, hp, hr, rfl⟩, hz,
    Nat.le_trans (Nat.add_le_add hi hj) (bound y hy)⟩

theorem Solves.thenDo {r : Kernel B C} {R : B → C → Prop} {rest : B → Nat}
    {total : A → Nat} (h : p.Solves P a) (next : r.Solves R rest)
    (bound : ∀ x y, P x y → a x + rest y ≤ total x) :
    (p.thenDo r).Solves (fun x z => ∃ y, P x y ∧ R y z) total := by
  intro x
  exact (h x).thenBudget
    (fun y hy => (next y).weaken (fun z hz => ⟨y, hy, hz⟩) (Nat.le_refl _)) (bound x)

theorem Solves.first (h : p.Solves P a) (C : Type) :
    (p.first C).Solves (fun x y => P x.1 y.1 ∧ y.2 = x.2) (fun x => a x.1) :=
  fun x => (h x.1).first x.2

theorem Solves.second (h : p.Solves P a) (C : Type) :
    (p.second C).Solves (fun x y => P x.2 y.2 ∧ y.1 = x.1) (fun x => a x.2) :=
  fun x => (h x.2).second x.1

theorem solves_branch {g : A → Prop}
    (hp : ∀ x, g x → p.Meets x (P x) (a x))
    (hq : ∀ x, ¬ g x → q.Meets x (P x) (a x)) :
    (branch g p q).Solves P (fun x => 1 + a x) := by
  intro x
  by_cases hg : g x
  · exact (hp x hg).branch_true hg
  · exact (hq x hg).branch_false hg

/-- Use a separately proved bounded body specification in the loop rule. -/
theorem meets_loop_of_meets {g : A → Prop} {body : Kernel A A}
    (I : A → Prop) (credit work : A → Nat)
    (step : ∀ x, I x → g x → body.Meets x
      (fun y => I y ∧ 1 + work x + credit y ≤ credit x) (work x))
    {x : A} (hx : I x) :
    (loop g body).Meets x (fun y => I y ∧ ¬ g y) (credit x + 1) := by
  apply meets_loop I credit _ hx
  intro x hi hg
  obtain ⟨y, k, hr, ⟨hy, hc⟩, hk⟩ := step x hi hg
  exact ⟨y, k, hr, hy, by omega⟩

theorem thenDo_assoc (p : Kernel A B) (q : Kernel B C) (r : Kernel C D) :
    (p.thenDo q).thenDo r = p.thenDo (q.thenDo r) := by
  unfold thenDo
  congr 1
  funext x z k
  apply propext
  constructor
  · rintro ⟨y, i, j, ⟨v, l, m, hp, hq, rfl⟩, hr, rfl⟩
    exact ⟨v, l, m + j, hp, ⟨y, m, j, hq, hr, rfl⟩, Nat.add_assoc l m j⟩
  · rintro ⟨v, l, i, hp, ⟨y, m, j, hq, hr, rfl⟩, rfl⟩
    exact ⟨y, l + m, j, ⟨v, l, m, hp, hq, rfl⟩, hr, (Nat.add_assoc l m j).symm⟩

/-- Every abstract run has a concrete run with the same output and no more work. -/
def Implements (concrete abstract : Kernel A B) : Prop :=
  ∀ x y k, abstract.run x y k → ∃ j, concrete.run x y j ∧ j ≤ k

theorem Implements.refl (p : Kernel A B) : p.Implements p :=
  fun _ _ k hr => ⟨k, hr, Nat.le_refl _⟩

theorem Implements.trans {r : Kernel A B} (h : p.Implements q) (s : q.Implements r) :
    p.Implements r := by
  intro x y k hr
  obtain ⟨i, hq, hi⟩ := s x y k hr
  obtain ⟨j, hp, hj⟩ := h x y i hq
  exact ⟨j, hp, Nat.le_trans hj hi⟩

theorem Implements.meets (h : p.Implements q) {x : A} {Post : B → Prop} {n : Nat}
    (s : q.Meets x Post n) : p.Meets x Post n :=
  s.transport fun y k hr hy => by
    obtain ⟨j, hj, hbound⟩ := h x y k hr
    exact ⟨y, j, hj, hy, hbound⟩

theorem Solves.transfer (s : q.Solves P a) (h : p.Implements q) : p.Solves P a :=
  fun x => h.meets (s x)

theorem Implements.thenDo {r s : Kernel B C} (h : p.Implements q) (next : r.Implements s) :
    (p.thenDo r).Implements (q.thenDo s) := by
  intro x z k hr
  obtain ⟨y, i, j, hq, hs, rfl⟩ := hr
  obtain ⟨i', hp, hi⟩ := h x y i hq
  obtain ⟨j', hr, hj⟩ := next y z j hs
  exact ⟨i' + j', ⟨y, i', j', hp, hr, rfl⟩, Nat.add_le_add hi hj⟩

theorem Implements.branch {r s : Kernel A B} (h : p.Implements q) (next : r.Implements s)
    (g : A → Prop) : (branch g p r).Implements (branch g q s) := by
  intro x y k hr
  rcases hr with ⟨hg, i, hq, rfl⟩ | ⟨hg, i, hs, rfl⟩
  · obtain ⟨j, hp, hj⟩ := h x y i hq
    exact ⟨1 + j, Or.inl ⟨hg, j, hp, rfl⟩, by omega⟩
  · obtain ⟨j, hr, hj⟩ := next x y i hs
    exact ⟨1 + j, Or.inr ⟨hg, j, hr, rfl⟩, by omega⟩

theorem Implements.loop {p q : Kernel A A} (h : p.Implements q) (g : A → Prop) :
    (loop g p).Implements (loop g q) := by
  intro x y k hr
  change Repeat g q x y k at hr
  induction hr with
  | stop hg => exact ⟨1, Repeat.stop hg, Nat.le_refl _⟩
  | step hg hb _ ih =>
    obtain ⟨i', hi, hib⟩ := h _ _ _ hb
    obtain ⟨j', hj, hjb⟩ := ih
    exact ⟨1 + i' + j', Repeat.step hg hi hj, by omega⟩

theorem Implements.first (h : p.Implements q) (C : Type) :
    (p.first C).Implements (q.first C) := by
  intro x y k hr
  obtain ⟨j, hp, hj⟩ := h _ _ _ hr.1
  exact ⟨j, ⟨hp, hr.2⟩, hj⟩

theorem Implements.second (h : p.Implements q) (C : Type) :
    (p.second C).Implements (q.second C) := by
  intro x y k hr
  obtain ⟨j, hp, hj⟩ := h _ _ _ hr.1
  exact ⟨j, ⟨hp, hr.2⟩, hj⟩

end Engine.Kernel
