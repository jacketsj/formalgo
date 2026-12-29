import Engine.AnswerDomain

/-! A family of represented values is represented pointwise. Products
of its entries can then be stored in separate coordinate columns. -/

namespace Engine.Domain

variable {A X Y : Type}

/-- Apply a representation independently at every index. -/
def pointwise (ι : Type) (d : Domain A X) : Domain (ι → A) (ι → X) where
  encode f i := d.encode (f i)
  decode f i := d.decode (f i)
  left f := funext fun i => d.left (f i)

@[simp] theorem encode_pointwise {ι : Type} (d : Domain A X) (f : ι → A) :
    (pointwise ι d).encode f = fun i => d.encode (f i) := rfl

@[simp] theorem decode_pointwise {ι : Type} (d : Domain A X) (f : ι → X) :
    (pointwise ι d).decode f = fun i => d.decode (f i) := rfl

/-- Validity of a represented family means validity at every index. -/
@[simp] theorem valid_pointwise {ι : Type} (d : Domain A X) (f : ι → X) :
    (pointwise ι d).valid f ↔ ∀ i, d.valid (f i) := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    exact funext h

/-- Separate a family of pairs into a pair of families, with zipping as
its inverse. -/
def split (ι A B : Type) : Domain (ι → A × B) ((ι → A) × (ι → B)) where
  encode f := (fun i => (f i).1, fun i => (f i).2)
  decode f i := (f.1 i, f.2 i)
  left _ := funext fun _ => Prod.ext rfl rfl

@[simp] theorem encode_split {ι A B : Type} (f : ι → A × B) :
    (split ι A B).encode f = (fun i => (f i).1, fun i => (f i).2) := rfl

@[simp] theorem decode_split {ι A B : Type} (f : (ι → A) × (ι → B)) :
    (split ι A B).decode f = fun i => (f.1 i, f.2 i) := rfl

@[simp] theorem valid_split {ι A B : Type} (f : (ι → A) × (ι → B)) :
    (split ι A B).valid f := by
  cases f
  rfl

variable [Inhabited X] [Inhabited Y]

/-- Represent each finite coordinate by a pair, materializing its fields
into separate equally sized lists. -/
def columns (n : Nat) (d : Domain A (X × Y)) : Domain (Fin n → A) (List X × List Y) :=
  ((pointwise (Fin n) d).comp (split (Fin n) X Y)).comp ((coords n X).prod (coords n Y))

@[simp] theorem columns_encode {n : Nat} (d : Domain A (X × Y)) (f : Fin n → A) :
    (columns n d).encode f =
      (Coordinates.materialize (fun i => (d.encode (f i)).1),
        Coordinates.materialize (fun i => (d.encode (f i)).2)) := rfl

@[simp] theorem columns_decode {n : Nat} (d : Domain A (X × Y)) (out : List X × List Y) :
    (columns n d).decode out = fun i => d.decode
      (Coordinates.vector n out.1 i, Coordinates.vector n out.2 i) := rfl

/-- Valid columns have exactly the prescribed lengths and represent valid
entries at every coordinate. -/
@[simp] theorem valid_columns {n : Nat} (d : Domain A (X × Y)) (out : List X × List Y) :
    (columns n d).valid out ↔ out.1.length = n ∧ out.2.length = n ∧
      ∀ i : Fin n, d.valid (Coordinates.vector n out.1 i, Coordinates.vector n out.2 i) := by
  simp [columns, and_assoc]

/-- In valid columns, decoding and re-encoding a coordinate recovers
both of its stored entries. -/
theorem columns_valid {n : Nat} (d : Domain A (X × Y)) (out : List X × List Y)
    (h : (columns n d).valid out) : out.1.length = n ∧ out.2.length = n ∧
      ∀ i : Fin n, d.encode ((columns n d).decode out i) =
        (Coordinates.vector n out.1 i, Coordinates.vector n out.2 i) := by
  obtain ⟨hl, hr, hv⟩ := (valid_columns d out).mp h
  exact ⟨hl, hr, fun i => hv i⟩

end Engine.Domain
