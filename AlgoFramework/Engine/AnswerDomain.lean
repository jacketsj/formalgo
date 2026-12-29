import Engine.Domain
import Engine.FiniteCoordinates

/-! Domains describe valid typed results, including the exact length of
materialized finite coordinate functions. -/

namespace Engine.Domain

/-- Encode a finite coordinate function as an exactly sized list. -/
def coords (n : Nat) (α : Type) [Inhabited α] : Domain (Fin n → α) (List α) where
  encode := Coordinates.materialize
  decode := Coordinates.vector n
  left := Coordinates.vector_materialize

@[simp] theorem encode_coords {n : Nat} {α : Type} [Inhabited α] (f : Fin n → α) :
    (coords n α).encode f = Coordinates.materialize f := rfl

@[simp] theorem decode_coords (n : Nat) {α : Type} [Inhabited α] (xs : List α) :
    (coords n α).decode xs = Coordinates.vector n xs := rfl

/-- Valid coordinate lists have exactly the prescribed length. -/
@[simp] theorem valid_coords (n : Nat) {α : Type} [Inhabited α] (xs : List α) :
    (coords n α).valid xs ↔ xs.length = n := by
  change Coordinates.materialize (Coordinates.vector n xs) = xs ↔ xs.length = n
  constructor
  · intro h
    rw [← h, Coordinates.length_materialize]
  · exact Coordinates.materialize_vector

variable {A B C X Y : Type}

@[simp] theorem encode_id (a : A) : (Domain.id A).encode a = a := rfl

@[simp] theorem decode_id (a : A) : (Domain.id A).decode a = a := rfl

@[simp] theorem valid_id (a : A) : (Domain.id A).valid a := rfl

@[simp] theorem encode_prod (d : Domain A X) (e : Domain B Y) (a : A × B) :
    (d.prod e).encode a = (d.encode a.1, e.encode a.2) := rfl

@[simp] theorem decode_prod (d : Domain A X) (e : Domain B Y) (x : X × Y) :
    (d.prod e).decode x = (d.decode x.1, e.decode x.2) := rfl

/-- Validity of a pair is validity of each of its two components. -/
@[simp] theorem valid_prod (d : Domain A X) (e : Domain B Y) (x : X × Y) :
    (d.prod e).valid x ↔ d.valid x.1 ∧ e.valid x.2 := by
  rcases x with ⟨x, y⟩
  simp [valid]

@[simp] theorem encode_comp (d : Domain A B) (e : Domain B C) (a : A) :
    (d.comp e).encode a = e.encode (d.encode a) := rfl

@[simp] theorem decode_comp (d : Domain A B) (e : Domain B C) (c : C) :
    (d.comp e).decode c = d.decode (e.decode c) := rfl

/-- Validity in a composed domain requires a valid outer representation
and a valid representation in the decoded inner domain. -/
@[simp] theorem valid_comp (d : Domain A B) (e : Domain B C) (c : C) :
    (d.comp e).valid c ↔ e.valid c ∧ d.valid (e.decode c) := by
  change e.encode (d.encode (d.decode (e.decode c))) = c ↔
    e.encode (e.decode c) = c ∧ d.encode (d.decode (e.decode c)) = e.decode c
  constructor
  · intro h
    have hd : d.encode (d.decode (e.decode c)) = e.decode c := by
      simpa only [e.left] using congrArg e.decode h
    exact ⟨(congrArg e.encode hd).symm.trans h, hd⟩
  · rintro ⟨he, hd⟩
    rw [hd, he]

/-- A representation reports a mathematical result when the
representation is valid and its decoded value meets the predicate. -/
def reports (d : Domain A B) (P : A → Prop) (out : B) : Prop :=
  d.valid out ∧ P (d.decode out)

@[simp] theorem reports_encode (d : Domain A B) (P : A → Prop) (a : A) :
    d.reports P (d.encode a) ↔ P a := by
  simp only [reports, d.valid_encode, d.left, true_and]

/-- Reporting through composed domains means that the outer valid
representation reports an inner valid representation of the result. -/
@[simp] theorem reports_comp (d : Domain A B) (e : Domain B C) (P : A → Prop) (out : C) :
    (d.comp e).reports P out ↔ e.reports (d.reports P) out := by
  simp only [reports, valid_comp, decode_comp, and_assoc]

/-- A reported result is exactly an encoding of some value satisfying
the mathematical predicate. -/
theorem reports_iff (d : Domain A B) (P : A → Prop) (out : B) :
    d.reports P out ↔ ∃ a, out = d.encode a ∧ P a := by
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨d.decode out, hv.symm, hp⟩
  · rintro ⟨a, rfl, hp⟩
    exact (d.reports_encode P a).mpr hp

end Engine.Domain

