import Engine.PlanDomain
import Engine.InclusionLaws
import Mathlib.Logic.Function.Iterate

/-! An implementation need agree with a mathematical function only on
represented inputs. Stages can change representation independently. -/
namespace Engine

variable {A B X Y : Type}

namespace Domain

/-- The public behavior of an implementation on all represented inputs.
Outside the image of the domain, its behavior is unconstrained. -/
def Presents (d : Domain A X) (f : A → B) (g : X → B) : Prop :=
  ∀ a, f a = g (d.encode a)

variable {d : Domain A X} {e : Domain X Y} {f : A → B} {g : X → B} {k : Y → B}

theorem Presents.of_decode (d : Domain A X) (f : A → B) (g : X → B)
    (agree : ∀ x, f (d.decode x) = g x) : d.Presents f g := by
  intro a
  simpa only [d.left] using agree (d.encode a)

theorem Presents.trans (h : d.Presents f g) (j : e.Presents g k) :
    (d.comp e).Presents f k :=
  fun a => (h a).trans (j (d.encode a))

theorem Presents.congr (h : d.Presents f g) (k : X → B)
    (agree : ∀ a, g (d.encode a) = k (d.encode a)) : d.Presents f k :=
  fun a => (h a).trans (agree a)

theorem Presents.solves (h : d.Presents f g) (spec : A → B → Prop)
    (correct : ∀ a, spec a (f a)) (plan : Algorithm g) :
    plan.kernel.SolvesOn d spec plan.cost := by
  intro a
  apply (plan.correct (d.encode a)).weaken _ (Nat.le_refl _)
  rintro _ rfl
  rw [← h a]
  exact correct a

end Domain

namespace Inclusion

theorem presents [Inhabited A] (d : Inclusion A X) (f : A → B) (g : X → B)
    (h : ∀ a, f a = g (d.encode a)) : d.domain.Presents f g := h

/-- Lift the representation of one update to every number of steps. -/
theorem iterate (d : Inclusion A X) (f : A → A) (g : X → X)
    (h : ∀ a, d.encode (f a) = g (d.encode a)) (n : Nat) (a : A) :
    d.encode (f^[n] a) = g^[n] (d.encode a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

/-- A transformation of each item can change its representation. -/
theorem map (d : Inclusion A X) (e : Inclusion B Y) (f : A → B) (g : X → Y)
    (h : ∀ a, e.encode (f a) = g (d.encode a)) (xs : List A) :
    e.list.encode (xs.map f) = (d.list.encode xs).map g := by
  change (xs.map f).map e.encode = (xs.map d.encode).map g
  rw [List.map_map, List.map_map]
  exact congrArg (fun f => xs.map f) (funext h)

/-- If the result has a uniform type, the transformation need not
introduce a representation for it. -/
theorem mapResult (d : Inclusion A X) (f : A → B) (g : X → B)
    (h : ∀ a, f a = g (d.encode a)) (xs : List A) :
    xs.map f = (d.list.encode xs).map g := by
  change _ = (xs.map d.encode).map g
  rw [List.map_map]
  exact congrArg (fun f => xs.map f) (funext h)

end Inclusion
end Engine
