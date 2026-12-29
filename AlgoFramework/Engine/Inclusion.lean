import Engine.AnswerDomain

/-! Representation of collections with indices of a possibly empty type.
There need not be any value suitable for an individual out-of-range
index. Entire collections, including the empty collection, can still be
represented with a total inverse. -/

namespace Engine

structure Inclusion (A X : Type) where
  encode : A → X
  injective : Function.Injective encode

namespace Inclusion

variable {A B X Y : Type}

def id (A : Type) : Inclusion A A := ⟨fun a => a, fun _ _ h => h⟩

def index (n : Nat) : Inclusion (Fin n) Nat := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

def pair (d : Inclusion A X) (e : Inclusion B Y) : Inclusion (A × B) (X × Y) where
  encode a := (d.encode a.1, e.encode a.2)
  injective _ _ h := Prod.ext (d.injective (congrArg Prod.fst h))
    (e.injective (congrArg Prod.snd h))

def list (d : Inclusion A X) : Inclusion (List A) (List X) where
  encode := List.map d.encode
  injective := List.map_injective_iff.mpr d.injective

def option (d : Inclusion A X) : Inclusion (Option A) (Option X) where
  encode := Option.map d.encode
  injective := by
    intro a b h
    cases a <;> cases b <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at h ⊢
    exact d.injective h

noncomputable def domain [Inhabited A] (d : Inclusion A X) : Domain A X :=
  Domain.ofInjective d.encode d.injective

@[simp] theorem encode_domain [Inhabited A] (d : Inclusion A X) (a : A) :
    d.domain.encode a = d.encode a := rfl

@[simp] theorem valid_list (d : Inclusion A X) (xs : List X) :
    d.list.domain.valid xs ↔ ∀ x ∈ xs, ∃ a, d.encode a = x := by
  rw [Domain.valid_iff]
  change (∃ as : List A, as.map d.encode = xs) ↔ _
  constructor
  · rintro ⟨as, rfl⟩ x hx
    obtain ⟨a, _, h⟩ := List.mem_map.mp hx
    exact ⟨a, h⟩
  · induction xs with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons x xs ih =>
      intro h
      obtain ⟨a, ha⟩ := h x List.mem_cons_self
      obtain ⟨as, has⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨a :: as, by rw [List.map_cons, ha, has]⟩

@[simp] theorem valid_indices (n : Nat) (xs : List Nat) :
    (index n).list.domain.valid xs ↔ ∀ x ∈ xs, x < n := by
  rw [valid_list]
  exact forall_congr' fun x => forall_congr' fun _ =>
    ⟨fun ⟨i, h⟩ => h ▸ i.isLt, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end Inclusion
end Engine
