import Engine.Domain

/-! Local encodings for finite choices. Tags are internal to these
representations. A payload need only have an inhabited representation,
even if the mathematical type itself is not inhabited. -/

namespace MachineKit.Variant
open Engine

/-- A response with no payload still occupies one slot in a response stream. -/
def unit : Domain Unit Nat where
  encode _ := 0
  decode _ := ()
  left _ := rfl

def boolean : Domain Bool Nat where
  encode b := if b then 1 else 0
  decode n := if n = 0 then false else true
  left b := by cases b <;> decide

variable {A B X Y : Type}

/-- A finite constructor family described by its checked encoding and
reconstruction functions. The tag and all payload slots are ordinary
physical fields. -/
def custom (encode : A → X) (decode : X → A) (left : ∀ x, decode (encode x) = x) :
    Domain A X := ⟨encode, decode, left⟩

def optional [Inhabited X] (a : Domain A X) : Domain (Option A) (Nat × X) where
  encode
    | none => (0, default)
    | some v => (1, a.encode v)
  decode x := if x.1 = 0 then none else some (a.decode x.2)
  left v := by cases v <;> simp [a.left]

def either [Inhabited X] [Inhabited Y] (a : Domain A X) (b : Domain B Y) :
    Domain (Sum A B) (Nat × X × Y) where
  encode
    | .inl v => (0, a.encode v, default)
    | .inr w => (1, default, b.encode w)
  decode x := if x.1 = 0 then .inl (a.decode x.2.1) else .inr (b.decode x.2.2)
  left v := by cases v <;> simp [a.left, b.left]

/-- An absent cell is read through the canonical default entry. -/
theorem getEncoded (a : Domain A X) (xs : List X) (i : Nat) (fallback : A) :
    ((xs.map a.decode)[i]?).getD fallback =
      a.decode ((xs[i]?).getD (a.encode fallback)) := by
  rw [List.getElem?_map, ← Option.getD_map a.decode (a.encode fallback), a.left]

/-- Make conditional choices independently observable on each field. -/
theorem components (p : Prop) [Decidable p] (x x' : A) (y y' : B) :
    (if p then (x,y) else (x',y')) =
      ((if p then x else x'), (if p then y else y')) := by
  split <;> rfl

theorem fstChoice (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).1 = if p then x.1 else y.1 := by split <;> rfl

theorem sndChoice (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).2 = if p then x.2 else y.2 := by split <;> rfl

/-- A list's optional head is a test of its length and a total read. -/
theorem headOption [Inhabited A] (xs : List A) :
    xs.head? = if xs.length = 0 then none else some (xs.headD default) := by
  cases xs <;> simp

end MachineKit.Variant
