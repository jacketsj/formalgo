import MachineKit.Growth

/-! Monotone polynomial bounds on local numeric values, parameterized by
the initial value bound and the abstract step budget. -/

namespace MachineKit.Control

structure Envelope where
  eval : Nat → Nat → Nat
  mono : ∀ {m n i j}, m ≤ n → i ≤ j → eval m i ≤ eval n j
  covers : ∀ m i, m ≤ eval m i
  small : ∀ {A : Type} [Formalgo.Code A Nat] {f g : A → Nat},
    Growth f → Growth g → Growth (fun x => eval (f x) (g x))

namespace Envelope

def stable : Envelope where
  eval m _ := m
  mono hm _ := hm
  covers _ _ := le_rfl
  small hf _ := hf

def linear (d : Nat) : Envelope where
  eval m i := m + d * i
  mono hm hi := Nat.add_le_add hm (Nat.mul_le_mul_left d hi)
  covers _ _ := Nat.le_add_right _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    exact Growth.add (f := f) (g := fun x => d * g x)

def thenDo (a b : Envelope) : Envelope where
  eval m i := b.eval (a.eval m i) i
  mono hm hi := b.mono (a.mono hm hi) hi
  covers m i := (a.covers m i).trans (b.covers (a.eval m i) i)
  small hf hg := b.small (a.small hf hg) hg

def join (a b : Envelope) : Envelope where
  eval m i := max (a.eval m i) (b.eval m i)
  mono hm hi := max_le_max (a.mono hm hi) (b.mono hm hi)
  covers m i := (a.covers m i).trans (le_max_left _ _)
  small := by
    intro A _ f g hf hg
    letI := a.small hf hg
    letI := b.small hf hg
    exact Growth.max

def square : Envelope where
  eval m _ := m * m + m
  mono hm _ := Nat.add_le_add (Nat.mul_le_mul hm hm) hm
  covers _ _ := Nat.le_add_left _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    exact Growth.add (f := fun x => f x * f x) (g := f)

def plus : Envelope where
  eval m _ := m + m
  mono hm _ := Nat.add_le_add hm hm
  covers _ _ := Nat.le_add_left _ _
  small hf _ := by
    letI := hf
    exact Growth.add

/-- A single positive-budget invocation increases the initial bound by
at most a fixed amount per abstract step. -/
def Rate (a : Envelope) (d : Nat) : Prop :=
  ∀ m i, 0 < i → a.eval m i ≤ m + d * i

namespace Rate

theorem stable : Rate Envelope.stable 0 := by
  intro m i _
  simp [Envelope.stable]

theorem linear (d : Nat) : Rate (Envelope.linear d) d :=
  fun _ _ _ => le_rfl

theorem thenDo {a b : Envelope} {d e : Nat} (ha : Rate a d) (hb : Rate b e) :
    Rate (a.thenDo b) (d + e) := by
  intro m i hi
  change b.eval (a.eval m i) i ≤ m + (d + e) * i
  calc
    _ ≤ a.eval m i + e * i := hb _ _ hi
    _ ≤ m + d * i + e * i := Nat.add_le_add_right (ha m i hi) _
    _ = _ := by rw [Nat.add_mul, Nat.add_assoc]

theorem join {a b : Envelope} {d e : Nat} (ha : Rate a d) (hb : Rate b e) :
    Rate (a.join b) (max d e) := by
  intro m i hi
  exact max_le
    ((ha m i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_right i (le_max_left _ _)) m))
    ((hb m i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_right i (le_max_right _ _)) m))

end Rate
end Envelope
end MachineKit.Control
