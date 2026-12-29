import Engine.Composition
import Mathlib.Control.Monad.Writer

namespace Engine

universe u

/-- Nondeterministic results with observations accumulated in execution order. -/
abbrev Recording (W A : Type u) := WriterT W SetM A

variable {W V A B C D : Type u}

/-- Every possible result and its accumulated observation satisfy the specification. -/
def Records (p : Recording W A) (P : A → W → Prop) : Prop :=
  Guarantees p.run fun x => P x.1 x.2

namespace Records

variable {p : Recording W A} {P : A → W → Prop}

theorem weaken {Q : A → W → Prop} (h : Records p P)
    (imp : ∀ a w, P a w → Q a w) : Records p Q :=
  Guarantees.weaken h fun x => imp x.1 x.2

section Certificate
variable {valid : A → Prop} {bill : W → Prop}

/-- Offer the postcondition to a dependent caller as part of its reply. -/
def certify (h : Records p (fun a w => valid a ∧ bill w)) : Recording W {a // valid a} :=
  WriterT.mk (fun x => ∃ a w, ∃ ha : (a,w) ∈ p.run.run,
    x = (⟨a,(h (a,w) ha).1⟩,w))

theorem certified_bill (h : Records p (fun a w => valid a ∧ bill w)) :
    Records h.certify (fun _ w => bill w) := by
  rintro _ ⟨a,w,ha,rfl⟩
  exact (h (a,w) ha).2

/-- Erasure gives the original computation, including every possible bill.
In particular, certification cannot discard an expensive outcome. -/
@[simp] theorem erase_certify [Monoid W] (h : Records p (fun a w => valid a ∧ bill w)) :
    Subtype.val <$> h.certify = p := by
  apply WriterT.ext
  rw [WriterT.run_map 1 (· * ·)]
  apply Set.ext
  rintro ⟨a,w⟩
  constructor
  · rintro ⟨_,⟨x,v,hx,rfl⟩,e⟩
    change (x,v) = (a,w) at e
    cases e
    exact hx
  · intro ha
    exact ⟨_,⟨a,w,ha,rfl⟩,rfl⟩

end Certificate

variable [Monoid W]

theorem pure {a : A} (h : P a 1) : Records (pure a) P :=
  guarantees_pure.mpr h

theorem map {f : A → B} {Q : B → W → Prop} (h : Records p P)
    (imp : ∀ a w, P a w → Q (f a) w) : Records (f <$> p) Q := by
  unfold Records at h ⊢
  rw [WriterT.run_map 1 (· * ·)]
  exact h.map fun ⟨a, w⟩ => imp a w

theorem bind {f : A → Recording W B} {Q : B → W → Prop} (h : Records p P)
    (next : ∀ a w, P a w → Records (f a) (fun b v => Q b (w * v))) :
    Records (p >>= f) Q := by
  unfold Records at h next ⊢
  rw [WriterT.run_bind 1 (· * ·)]
  exact h.bind fun ⟨a, w⟩ ha =>
    (next a w ha).map fun ⟨_, _⟩ hb => hb

end Records

/-- Compose simulations using the relation on the accumulated observations. -/
theorem Matches.recordBind [Monoid W] [Monoid V]
    {p : Recording W A} {q : Recording V B}
    {f : A → Recording W C} {g : B → Recording V D}
    {R : A × W → B × V → Prop} {T : C × W → D × V → Prop}
    (h : Matches p.run q.run R)
    (next : ∀ a b, R a b → Matches (f a.1).run (g b.1).run
      (fun c d => T (c.1, a.2 * c.2) (d.1, b.2 * d.2))) :
    Matches (p >>= f).run (q >>= g).run T := by
  rw [WriterT.run_bind 1 (· * ·), WriterT.run_bind 1 (· * ·)]
  exact h.bind fun ⟨a, w⟩ ⟨b, v⟩ hab =>
    (next (a, w) (b, v) hab).map fun ⟨_, _⟩ ⟨_, _⟩ hcd => hcd

namespace Recording

/-- Project a recording onto its possible results. -/
def outputs (p : Recording W A) : SetM A :=
  Prod.fst <$> p.run

@[simp] theorem outputs_pure [Monoid W] (a : A) :
    (pure a : Recording W A).outputs = pure a := by
  simp [outputs]

@[simp] theorem outputs_bind [Monoid W] (p : Recording W A) (f : A → Recording W B) :
    (p >>= f).outputs = (p.outputs >>= fun a => (f a).outputs) := by
  simp only [outputs, WriterT.run_bind, ← bind_pure_comp, bind_assoc, pure_bind]

end Recording

@[simp] theorem guarantees_outputs {p : Recording W A} {P : A → Prop} :
    Guarantees p.outputs P ↔ Records p (fun a _ => P a) := by
  simp only [Recording.outputs, ← bind_pure_comp, guarantees_bind, guarantees_pure, Records]

theorem Matches.outputs {p : Recording W A} {q : Recording V B}
    {R : A × W → B × V → Prop} {T : A → B → Prop}
    (h : Matches p.run q.run R) (imp : ∀ a b, R a b → T a.1 b.1) :
    Matches p.outputs q.outputs T :=
  h.map imp

end Engine
