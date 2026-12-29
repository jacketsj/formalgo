import Engine.Projection
import Engine.Collect
import Engine.Fold

/-! Representation alignment after a charged operation is a constant-factor
expansion. Positivity concerns the abstract run relation, so it composes with
control flow independently of the machine implementation. -/
namespace Engine.Kernel

variable {A B C : Type}

/-- Every successful run of a charged kernel has positive work. -/
class Charged (p : Kernel A B) : Prop where
  positive : ∀ {x y k}, p.run x y k → 0 < k

namespace Charged

instance act (f : A → B) : Charged (Kernel.act f) where
  positive h := by obtain ⟨_, rfl⟩ := h; decide

/-- The first kernel alone suffices to ensure positive work in sequence. -/
instance thenDo (p : Kernel A B) (q : Kernel B C) [Charged p] : Charged (p.thenDo q) where
  positive h := by
    obtain ⟨_, _, _, hp, _, rfl⟩ := h
    have := positive hp
    omega

instance branch (g : A → Prop) (p q : Kernel A B) : Charged (Kernel.branch g p q) where
  positive h := by
    rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> omega

instance loop (g : A → Prop) (p : Kernel A A) : Charged (Kernel.loop g p) where
  positive := by
    intro x y k h
    change Repeat g p x y k at h
    cases h <;> omega

instance first (p : Kernel A B) (C : Type) [Charged p] : Charged (p.first C) where
  positive h := positive h.1

instance second (p : Kernel A B) (C : Type) [Charged p] : Charged (p.second C) where
  positive h := positive h.1

instance map (p : Kernel A B) (f : B → C) [Charged p] : Charged (p.map f) :=
  thenDo p (Kernel.act f)

instance prepare (p : Kernel A B) (f : C → A) : Charged (p.prepare f) :=
  thenDo (Kernel.act f) p

instance allocate (len init : A → Nat) : Charged (Kernel.allocate len init) where
  positive h := by obtain ⟨_, rfl⟩ := h; omega

instance allocateRows (O : Type) [Inhabited O] (len : A → Nat) :
    Charged (Kernel.allocateRows O len) where
  positive h := by obtain ⟨_, rfl⟩ := h; omega

instance localArray (len init : A → Nat) (body : Kernel (A × List Nat) (B × List Nat)) :
    Charged (Kernel.localArray len init body) where
  positive h := by obtain ⟨_, _, _, rfl⟩ := h; omega

instance fold (f : C → A → C) : Charged (Kernel.fold f) where
  positive h := by obtain ⟨_, rfl⟩ := h; omega

instance scan (f : C → A → C × B) : Charged (Kernel.scan f) where
  positive h := by obtain ⟨_, rfl⟩ := h; omega

instance batch (p : Kernel (C × A) (C × B)) : Charged p.batch where
  positive := by
    intro x y k h
    have hp := Conversation.length_add_one_le h
    omega

end Charged

namespace Projection
variable {X Y Z : Type} {read : X → A} {out : Y → B}
  {p : Kernel A B} {q : Kernel X Y} {c : Nat}

/-- Rearrange a concrete output so that a new observer sees the same public
value. The extra abstract action costs at most the preceding charged run. -/
theorem align (h : Projection read out p q c) [Charged q]
    (target : Z → B) (f : Y → Z) (eq : ∀ y, target (f y) = out y) :
    Projection read target p (q.map f) (2 * c) where
  run := by
    intro x y k hp
    obtain ⟨z, j, hq, hz, hj⟩ := h.run hp
    have hpos := Charged.positive hq
    refine ⟨f z, j + 1, ⟨z, j, 1, hq, ⟨rfl, rfl⟩, rfl⟩, (eq z).trans hz, ?_⟩
    calc
      j + 1 ≤ 2 * j := by omega
      _ ≤ 2 * (c * k) := Nat.mul_le_mul_left 2 hj
      _ = (2 * c) * k := (Nat.mul_assoc 2 c k).symm

end Projection
end Engine.Kernel
