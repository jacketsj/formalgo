import Engine.Pays

/-! Hoare triples with a logical context and a time estimate. At any
point the context can include the original input, a mathematical model
of mutable state, or arbitrary evidence computed only in a proof.
The same context connects adjacent statements. -/
namespace Engine.Kernel
variable {A B C X Y : Type} {p q : Kernel A B} {P : X → A → Prop}
  {Q : X → B → Prop} {R : X → C → Prop} {cost time : X → Nat}

/-- On every represented input, produce a result with the promised
property. One constant works for all contexts and representatives. -/
def Triple (p : Kernel A B) (P : X → A → Prop) (Q : X → B → Prop) (time : X → Nat) :=
  ∃ K : Nat, ∀ x a, P x a → p.Meets a (Q x) (K * (time x + 1))

/-- An assertion with no stored credit. -/
def Free (P : X → A → Prop) (x : X) (a : A) (k : Nat) := P x a ∧ k = 0

theorem Pays.forget (h : p.Pays (Free P) (Free Q) cost) : p.Triple P Q cost := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  intro x a ha
  obtain ⟨b, n, _, hr, ⟨hb, rfl⟩, hn⟩ := hk x a 0 ⟨ha, rfl⟩
  exact ⟨b, n, hr, hb, by omega⟩

theorem RunsIn.triple {goal : A → B → Prop} {t : A → Nat}
    (h : p.RunsIn goal t) : p.Triple Eq goal t := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, by rintro x _ rfl; exact hk x⟩

namespace Triple

/-- Close a proof starting at the identity representation. -/
theorem close {goal : A → B → Prop} {t : A → Nat}
    (h : p.Triple Eq goal t) : p.RunsIn goal t := by
  obtain ⟨K, hk⟩ := h
  exact ⟨K, fun x => hk x x rfl⟩

/-- Ordinary contracts also compose with amortized contracts. -/
theorem paid (h : p.Triple P Q cost) : p.Pays (Free P) (Free Q) cost := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  rintro x a _ ⟨ha, rfl⟩
  obtain ⟨b, n, hr, hb, hn⟩ := hk x a ha
  exact ⟨b, n, 0, hr, ⟨hb, rfl⟩, by omega⟩

theorem of_meets (h : ∀ x a, P x a → p.Meets a (Q x) (cost x)) :
    p.Triple P Q cost :=
  ⟨1, fun x a ha => (h x a ha).weaken (fun _ hb => hb) (by simp)⟩

theorem action (f : A → B) (post : ∀ x a, P x a → Q x (f a)) :
    (act f).Triple P Q (fun _ => 0) :=
  ⟨1, fun x a ha => meets_act f (post x a ha)⟩

theorem thenDo {r : Kernel B C} (h : p.Triple P Q cost) (next : r.Triple Q R time) :
    (p.thenDo r).Triple P R (fun x => cost x + time x) :=
  (h.paid.thenDo next.paid).forget

theorem within (h : p.Triple P Q cost) (le : Dominated cost time) :
    p.Triple P Q time := (h.paid.within le).forget

/-- Use a known proof in a caller with a different logical context.
The caller selects one valid context for the callee at each invocation. -/
theorem use {U : Y → A → Prop} {V : Y → B → Prop} {price : Y → Nat}
    (h : p.Triple P Q cost)
    (link : ∀ y a, U y a → ∃ x, P x a ∧ cost x ≤ price y ∧ ∀ b, Q x b → V y b) :
    p.Triple U V price := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  intro y a hu
  obtain ⟨x, ha, ht, post⟩ := link y a hu
  exact (hk x a ha).weaken post (Nat.mul_le_mul_left K (Nat.add_le_add_right ht 1))

theorem refine {S : X → B → Prop} (h : p.Triple P Q cost) (post : ∀ x b, Q x b → S x b) :
    p.Triple P S cost :=
  h.use (fun x _ ha => ⟨x, ha, le_rfl, post x⟩)

theorem pull {U : Y → A → Prop} (h : p.Triple P Q cost)
    (select : Y → X) (input : ∀ y a, U y a → P (select y) a) :
    p.Triple U (fun y => Q (select y)) (fun y => cost (select y)) :=
  h.use (fun y a ha => ⟨select y, input y a ha, le_rfl, fun _ hb => hb⟩)

theorem map (h : p.Triple P Q cost) (f : B → C) (post : ∀ x b, Q x b → R x (f b)) :
    (p.map f).Triple P R cost :=
  h.thenDo (.action f post)

theorem prepare {U : X → C → Prop} (h : p.Triple P Q cost) (f : C → A)
    (pre : ∀ x c, U x c → P x (f c)) : (p.prepare f).Triple U Q cost :=
  ((action f pre).thenDo h).within (.of_le (fun _ => by simp))

theorem branch (g : A → Prop)
    (yes : p.Triple (fun x a => P x a ∧ g a) Q cost)
    (no : q.Triple (fun x a => P x a ∧ ¬ g a) Q time) :
    (Kernel.branch g p q).Triple P Q (fun x => max (cost x) (time x)) := by
  apply Pays.forget
  apply Pays.branch g
  · exact yes.paid.use (by
      rintro x a k ⟨⟨ha, hk⟩, hg⟩
      exact ⟨x, k, ⟨⟨ha, hg⟩, hk⟩, le_rfl, le_rfl, fun _ j h => ⟨j, h, by omega⟩⟩)
  · exact no.paid.use (by
      rintro x a k ⟨⟨ha, hk⟩, hg⟩
      exact ⟨x, k, ⟨⟨ha, hg⟩, hk⟩, le_rfl, le_rfl, fun _ j h => ⟨j, h, by omega⟩⟩)

/-- Analyze the evolution of a purely logical state. The exit theorem
sees a finite path of the caller's own relation, including the case of
no iterations. Intermediate states need no representation outside P. -/
theorem loop {body : Kernel A A} (g : A → Prop)
    (next : X → X → Prop) (rank : X → Nat)
    (step : body.Triple (fun x a => P x a ∧ g a)
      (fun x b => ∃ y, next x y ∧ P y b) cost)
    (progress : ∀ x y, next x y → rank y < rank x ∧ cost x + rank y ≤ rank x) :
    (Kernel.loop g body).Triple P
      (fun x b => ¬ g b ∧ ∃ y, Relation.ReflTransGen next x y ∧ P y b) rank := by
  have paid : body.Pays (fun x a i => Free P x a i ∧ g a)
      (fun x b j => ∃ y, next x y ∧ Free P y b j) cost := by
    apply step.paid.use
    rintro x a k ⟨⟨ha, hk⟩, hg⟩
    refine ⟨x, k, ⟨⟨ha, hg⟩, hk⟩, le_rfl, le_rfl, ?_⟩
    rintro b j ⟨⟨y, hy, hb⟩, hj⟩
    exact ⟨j, ⟨y, hy, hb, hj⟩, by omega⟩
  apply Pays.forget
  apply (Pays.loop g next rank paid progress).use
  intro x a k ha
  refine ⟨x, k, ha, le_rfl, le_rfl, ?_⟩
  rintro b j ⟨hg, y, path, hb, hj⟩
  exact ⟨j, ⟨⟨hg, y, path, hb⟩, hj⟩, by omega⟩

end Triple
end Engine.Kernel
