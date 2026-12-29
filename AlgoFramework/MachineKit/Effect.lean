import MachineKit.Drift
import Engine.Kernel

/-! An effect tracks the cap of selected preserved data alongside a bound
on the growth of the whole live state. Effects compose through control flow
without requiring a nested call to preserve every field of its input. -/
namespace MachineKit.Control
open Engine

namespace Envelope

/-- Add the live-value allowances of consecutive components. -/
def add (a b : Envelope) : Envelope where
  eval m k := a.eval m k + b.eval m k
  mono hm hk := Nat.add_le_add (a.mono hm hk) (b.mono hm hk)
  covers m k := (a.covers m k).trans (Nat.le_add_right _ _)
  small := by
    intro A _ f g hf hg
    letI := a.small hf hg
    letI := b.small hf hg
    exact Growth.add

/-- Every positive amount of loop work pays for at most that many uses of
the component allowance. The zero case also satisfies the envelope laws. -/
def repeated (delta : Envelope) : Envelope where
  eval m k := max 1 k * delta.eval m k
  mono hm hk := Nat.mul_le_mul (max_le_max le_rfl hk) (delta.mono hm hk)
  covers m k := (delta.covers m k).trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (delta.eval m k) (Nat.le_max_left 1 k))
  small := by
    intro A _ f g hf hg
    letI := hg
    letI := delta.small hf hg
    exact Growth.mul (f := fun x => max 1 (g x)) (g := fun x => delta.eval (f x) (g x))

end Envelope

/-- Record the effect of a run relative to its initial cap and the
selected portions of its input and output that must stay within that cap. -/
structure Effect {A B : Type} [Layout A] [Layout B]
    (keep : A → A) (out : B → B) (p : Kernel A B) where
  delta : Envelope
  sound : ∀ {m n x y k}, 1 < m → m ≤ n → SizeOK n x → SizeOK m (keep x) →
    p.run x y k → SizeOK (n + delta.eval m k) y ∧ SizeOK m (out y)

namespace Effect
variable {A B C : Type} [Layout A] [Layout B] [Layout C]
  {keep : A → A} {out : B → B} {p : Kernel A B}

/-- The first component's protected output supplies the next component's
protected input. Both growth bounds still refer to the original cap. -/
def thenDo {q : Kernel B C} {finish : C → C}
    (h : Effect keep out p) (next : Effect out finish q) : Effect keep finish (p.thenDo q) where
  delta := h.delta.add next.delta
  sound := by
    intro m n x z k hm hmn hs hk hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := hr
    obtain ⟨hsize, hprotected⟩ := h.sound hm hmn hs hk hp
    obtain ⟨hfinal, hout⟩ := next.sound hm (hmn.trans (Nat.le_add_right _ _))
      hsize hprotected hq
    have hi : h.delta.eval m i ≤ h.delta.eval m (i + j) :=
      h.delta.mono le_rfl (Nat.le_add_right _ _)
    have hj : next.delta.eval m j ≤ next.delta.eval m (i + j) :=
      next.delta.mono le_rfl (Nat.le_add_left _ _)
    refine ⟨hfinal.widen ?_, hout⟩
    change n + h.delta.eval m i + next.delta.eval m j ≤
      n + (h.delta.eval m (i + j) + next.delta.eval m (i + j))
    omega

/-- Either branch preserves the required output and fits its joined
allowance after accounting for the guard. -/
def branch {q : Kernel A B} (h : Effect keep out p) (next : Effect keep out q) (g : A → Prop) :
    Effect keep out (Kernel.branch g p q) where
  delta := h.delta.join next.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    rcases hr with ⟨_, i, hp, rfl⟩ | ⟨_, i, hq, rfl⟩
    · obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hp
      have hi : h.delta.eval m i ≤ (h.delta.join next.delta).eval m (1 + i) :=
        (h.delta.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_left _ _)
      exact ⟨hsize.widen (Nat.add_le_add_left hi n), hout⟩
    · obtain ⟨hsize, hout⟩ := next.sound hm hmn hs hk hq
      have hi : next.delta.eval m i ≤ (h.delta.join next.delta).eval m (1 + i) :=
        (next.delta.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_right _ _)
      exact ⟨hsize.widen (Nat.add_le_add_left hi n), hout⟩

/-- Iteration preserves the original protected portion. Each iteration
can spend its own allowance and the entire loop work pays for those uses. -/
def loop {p : Kernel A A} (h : Effect keep keep p) (g : A → Prop) :
    Effect keep keep (Kernel.loop g p) where
  delta := h.delta.repeated
  sound := by
    intro m n x y k hm hmn hs hk hr
    change Kernel.Repeat g p x y k at hr
    induction hr generalizing n with
    | stop => exact ⟨hs.widen (Nat.le_add_right _ _), hk⟩
    | @step x y z i j _ hb tail ih =>
      obtain ⟨hsize, hprotected⟩ := h.sound hm hmn hs hk hb
      obtain ⟨hfinal, hout⟩ := ih (hmn.trans (Nat.le_add_right _ _)) hsize hprotected
      have hjpos : 1 ≤ j := by cases tail <;> omega
      have hi : h.delta.eval m i ≤ h.delta.eval m (1 + i + j) :=
        h.delta.mono le_rfl (by omega)
      have hj : h.delta.eval m j ≤ h.delta.eval m (1 + i + j) :=
        h.delta.mono le_rfl (by omega)
      have hjmul := Nat.mul_le_mul_left j hj
      have hsum : h.delta.eval m (1 + i + j) + j * h.delta.eval m (1 + i + j) ≤
          (1 + i + j) * h.delta.eval m (1 + i + j) := by
        have hm := Nat.mul_le_mul_right (h.delta.eval m (1 + i + j))
          (show 1 + j ≤ 1 + i + j by omega)
        simpa only [Nat.add_mul, Nat.one_mul] using hm
      refine ⟨hfinal.widen ?_, hout⟩
      change n + h.delta.eval m i + max 1 j * h.delta.eval m j ≤
        n + max 1 (1 + i + j) * h.delta.eval m (1 + i + j)
      rw [max_eq_right hjpos, max_eq_right (show 1 ≤ 1 + i + j by omega)]
      omega

/-- A state-preserving effect supplies the drift invariant of a loop.
The implication accounts for the fact that a Drift start has no positivity
premise, while each of its steps does. -/
def drift {p : Kernel A A} (h : Effect keep keep p)
    (start : ∀ {m x}, 1 < m → SizeOK m x → SizeOK m (keep x)) : Drift p where
  invariant m x := 1 < m → SizeOK m (keep x)
  delta := h.delta
  start hs hm := start hm hs
  step := by
    intro m n x y k hm hmn hs hi hr
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs (hi hm) hr
    exact ⟨hsize, fun _ => hout⟩

/-- Require only a smaller protected part of the output. This lets a
composition forget data that no later component needs to keep bounded. -/
def restrict (h : Effect keep out p) (out' : B → B)
    (weaken : ∀ {m y}, 1 < m → SizeOK m (out y) → SizeOK m (out' y)) :
    Effect keep out' p where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hr
    exact ⟨hsize, weaken hm hout⟩

end Effect
end MachineKit.Control
