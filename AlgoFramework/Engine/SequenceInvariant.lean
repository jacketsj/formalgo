import Engine.RightFold
import Mathlib.Data.List.Chain

/-! Local conditions on sequences. A first-element edit need only
preserve its outgoing relation. Interior edits preserve both sides. -/

namespace Engine

variable {A : Type} {P : A → Prop} {R : A → A → Prop} {xs ys : List A} {a b : A}

/-- Every element satisfies `P`, and each adjacent pair satisfies `R`. -/
structure Linked (P : A → Prop) (R : A → A → Prop) (xs : List A) : Prop where
  valid : ∀ a ∈ xs, P a
  chain : xs.IsChain R

namespace Linked

@[simp] theorem nil : Linked P R [] := ⟨by simp, by simp⟩

@[simp] theorem single : Linked P R [a] ↔ P a :=
  ⟨fun h => h.valid _ (by simp), fun h => ⟨by simpa using h, by simp⟩⟩

theorem cons (h : Linked P R xs) (ha : P a) (join : ∀ b ∈ xs.head?, R a b) :
    Linked P R (a :: xs) :=
  ⟨by simpa only [List.forall_mem_cons] using And.intro ha h.valid, h.chain.cons join⟩

theorem prepend (h : Linked P R (b :: xs)) (ha : P a) (join : R a b) :
    Linked P R (a :: b :: xs) := h.cons ha (by simpa using join)

theorem head (h : Linked P R (a :: xs)) : P a := h.valid _ (by simp)

theorem tail (h : Linked P R (a :: xs)) : Linked P R xs :=
  ⟨fun b hb => h.valid b (List.mem_cons_of_mem _ hb), (List.isChain_cons.mp h.chain).2⟩

theorem edge (h : Linked P R (a :: b :: xs)) : R a b :=
  (List.isChain_cons_cons.mp h.chain).1

theorem replace (h : Linked P R (a :: xs)) (hb : P b)
    (keep : ∀ c, R a c → R b c) : Linked P R (b :: xs) :=
  h.tail.cons hb fun c hc => keep _ ((List.isChain_cons.mp h.chain).1 c hc)

theorem append (h : Linked P R xs) (k : Linked P R ys)
    (join : ∀ a ∈ xs.getLast?, ∀ b ∈ ys.head?, R a b) : Linked P R (xs ++ ys) := by
  induction xs with
  | nil => exact k
  | cons a xs ih =>
    cases xs with
    | nil => exact k.cons h.head (join a (by simp))
    | cons b xs =>
      exact (ih h.tail (by simpa using join)).prepend h.head h.edge

end Linked
end Engine
