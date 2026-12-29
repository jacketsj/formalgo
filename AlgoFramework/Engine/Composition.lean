import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Functor

/-! Compose mathematical results using Mathlib's SetM. A computation is
specified by its possible observations. Inputs are ordinary arguments.
Use Guarantees for partial correctness, Possible for existence, and Matches
to replace a component even when its representation changes. -/
namespace Engine
universe u
variable {A B C D : Type u}

def Guarantees (p : SetM A) (P : A → Prop) := ∀ a ∈ p.run, P a
def Possible (p : SetM A) := p.run.Nonempty

/-- Every concrete observation has a related abstract observation.
A relation can hide private state or retain witnesses for later calls. -/
def Matches (p : SetM A) (q : SetM B) (R : A → B → Prop) :=
  ∀ a ∈ p.run, ∃ b ∈ q.run, R a b

variable {p : SetM A} {q : SetM B} {r : SetM C} {P : A → Prop}
    {R : A → B → Prop} {T : C → D → Prop}

theorem mem_bind {f : A → SetM B} {b : B} :
    b ∈ (p >>= f).run ↔ ∃ a ∈ p.run, b ∈ (f a).run := by
  change b ∈ (⋃ a ∈ p.run, (f a).run) ↔ _
  simp

@[simp] theorem guarantees_pure {a : A} : Guarantees (pure a) P ↔ P a :=
  ⟨fun h => h a rfl, by rintro h _ rfl; exact h⟩

@[simp] theorem guarantees_bind {f : A → SetM B} {Q : B → Prop} :
    Guarantees (p >>= f) Q ↔ Guarantees p (fun a => Guarantees (f a) Q) :=
  ⟨fun h a ha b hb => h b (mem_bind.mpr ⟨a,ha,hb⟩), by
    intro h b hb
    obtain ⟨a,ha,hb⟩ := mem_bind.mp hb
    exact h a ha b hb⟩

@[simp] theorem guarantees_map {f : A → B} {Q : B → Prop} :
    Guarantees (f <$> p) Q ↔ Guarantees p (fun a => Q (f a)) := by
  simp only [← bind_pure_comp, guarantees_bind, guarantees_pure]

theorem Guarantees.weaken {Q : A → Prop} (h : Guarantees p P)
    (imp : ∀ a, P a → Q a) : Guarantees p Q :=
  fun a ha => imp a (h a ha)

theorem Guarantees.bind {f : A → SetM B} {Q : B → Prop} (h : Guarantees p P)
    (next : ∀ a, P a → Guarantees (f a) Q) : Guarantees (p >>= f) Q :=
  guarantees_bind.mpr (h.weaken next)

theorem Guarantees.map {f : A → B} {Q : B → Prop} (h : Guarantees p P)
    (imp : ∀ a, P a → Q (f a)) : Guarantees (f <$> p) Q := by
  rw [← bind_pure_comp]
  exact h.bind fun a ha => guarantees_pure.mpr (imp a ha)

@[simp] theorem possible_pure (a : A) : Possible (pure a) := ⟨a,rfl⟩

theorem Possible.map (h : Possible p) (f : A → B) : Possible (f <$> p) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_,a,ha,rfl⟩

theorem Possible.bind {f : A → SetM B} (h : Possible p)
    (next : ∀ a ∈ p.run, Possible (f a)) : Possible (p >>= f) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := next a ha
  exact ⟨b,mem_bind.mpr ⟨a,ha,hb⟩⟩

theorem Possible.witness (h : Possible p) (g : Guarantees p P) : ∃ a, P a :=
  h.imp g

theorem Matches.refl (p : SetM A) : Matches p p Eq := fun a ha => ⟨a,ha,rfl⟩

theorem Matches.pure {a : A} {b : B} (h : R a b) : Matches (pure a) (pure b) R := by
  rintro _ rfl
  exact ⟨b,rfl,h⟩

theorem Matches.trans {U : B → C → Prop} (h : Matches p q R) (g : Matches q r U) :
    Matches p r (fun a c => ∃ b, R a b ∧ U b c) := by
  intro a ha
  obtain ⟨b,hb,ab⟩ := h a ha
  obtain ⟨c,hc,bc⟩ := g b hb
  exact ⟨c,hc,b,ab,bc⟩

theorem Matches.bind {f : A → SetM C} {g : B → SetM D} (h : Matches p q R)
    (next : ∀ a b, R a b → Matches (f a) (g b) T) :
    Matches (p >>= f) (q >>= g) T := by
  intro c hc
  obtain ⟨a,ha,hc⟩ := mem_bind.mp hc
  obtain ⟨b,hb,ab⟩ := h a ha
  obtain ⟨d,hd,cd⟩ := next a b ab c hc
  exact ⟨d,mem_bind.mpr ⟨b,hb,hd⟩,cd⟩

/-- Reuse the same caller after replacing a component. -/
theorem Matches.thenDo {spec : SetM A} (h : Matches p spec Eq) (f : A → SetM B) :
    Matches (p >>= f) (spec >>= f) Eq :=
  h.bind (by rintro _ _ rfl; exact .refl _)

/-- Only reachable outputs need to satisfy the replacement condition. -/
theorem Matches.restrict {P' : B → Prop} (h : Matches p q R) (post : Guarantees q P') :
    Matches p q (fun a b => R a b ∧ P' b) := by
  intro a ha
  obtain ⟨b,hb,rel⟩ := h a ha
  exact ⟨b,hb,rel,post b hb⟩

theorem Matches.map {f : A → C} {g : B → D} (h : Matches p q R)
    (imp : ∀ a b, R a b → T (f a) (g b)) : Matches (f <$> p) (g <$> q) T := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun a b hab => .pure (imp a b hab)

theorem Matches.transfer {Q : B → Prop} (h : Matches p q R) (proof : Guarantees q Q)
    (imp : ∀ a b, R a b → Q b → P a) : Guarantees p P := by
  intro a ha
  obtain ⟨b,hb,ab⟩ := h a ha
  exact imp a b ab (proof b hb)

theorem Guarantees.refine {impl : SetM A} (h : Guarantees p P) (sub : Matches impl p Eq) :
    Guarantees impl P :=
  sub.transfer h fun _ _ he => he.symm ▸ id

/-- Two traversals can use different inputs, accumulators and operations. -/
theorem Matches.foldlM {f : A → C → SetM A} {g : B → D → SetM B}
    {xs : List C} {ys : List D} (inputs : List.Forall₂ T xs ys)
    (step : ∀ a b x y, R a b → T x y → Matches (f a x) (g b y) R)
    {a : A} {b : B} (init : R a b) :
    Matches (xs.foldlM f a) (ys.foldlM g b) R := by
  induction inputs generalizing a b with
  | nil => exact .pure init
  | cons head _ ih =>
    simp only [List.foldlM_cons]
    exact (step _ _ _ _ init head).bind fun _ _ => ih

end Engine
