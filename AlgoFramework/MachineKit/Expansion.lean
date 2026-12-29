import Engine.Expansion
import MachineKit.Pass

/-! Proof-preserving expansions of a kernel before compilation. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR

namespace Envelope

/-- A constant-factor increase in the abstract work supplied to an envelope. -/
def scale (e : Envelope) (f : Nat) : Envelope where
  eval m k := e.eval m (f * k)
  mono hm hk := e.mono hm (Nat.mul_le_mul_left f hk)
  covers m k := e.covers m (f * k)
  small := by
    intro A _ a b ha hb
    letI := hb
    exact e.small ha (Growth.mul (f := fun _ => f) (g := b))

theorem Rate.scale {e : Envelope} {d : Nat} (r : e.Rate d) (f : Nat) :
    (e.scale f).Rate (d * max 1 f) := by
  intro m i hi
  have hp : 0 < max 1 f * i := Nat.mul_pos
    (Nat.lt_of_lt_of_le (by decide) (le_max_left _ _)) hi
  calc
    e.eval m (f * i) ≤ e.eval m (max 1 f * i) :=
      e.mono le_rfl (Nat.mul_le_mul_right i (le_max_right _ _))
    _ ≤ m + d * (max 1 f * i) := r m _ hp
    _ = m + (d * max 1 f) * i := by rw [Nat.mul_assoc]

end Envelope

variable {A B : Type} [Layout A] [Layout B] {limit : Nat}
  {p q : Kernel A B} {factor : Nat}

/-- Reuse a compiled growing pass through a proof of a metered expansion. -/
def Pass.expand (c : Pass q limit) (h : Kernel.Expansion p q factor) : Pass p limit where
  stmt := c.stmt
  formed := c.formed
  factor := factor * c.factor
  range := c.range.scale factor
  sound := by
    intro W x y k st hp hr
    obtain ⟨j, hq, hj⟩ := h.run x y k hp
    obtain ⟨out, steps, he, hs, ht⟩ := c.sound hq hr
    have hle : c.range.eval W j ≤ (c.range.scale factor).eval W k :=
      c.range.mono le_rfl hj
    refine ⟨out, steps, widen_exec he hle, hs.widen hle, ?_⟩
    calc
      steps ≤ c.factor * j := ht
      _ ≤ c.factor * (factor * k) := Nat.mul_le_mul_left c.factor hj
      _ = (factor * c.factor) * k := by rw [← Nat.mul_assoc, Nat.mul_comm c.factor factor]

/-- The same replacement for a stable compilation. -/
def Compiled.expand (c : Compiled q limit) (h : Kernel.Expansion p q factor) :
    Compiled p limit where
  stmt := c.stmt
  formed := c.formed
  factor := factor * c.factor
  sound := by
    intro W x y k st hp hr
    obtain ⟨j, hq, hj⟩ := h.run x y k hp
    obtain ⟨out, steps, he, hs, ht⟩ := c.sound hq hr
    refine ⟨out, steps, he, hs, ?_⟩
    calc
      steps ≤ c.factor * j := ht
      _ ≤ c.factor * (factor * k) := Nat.mul_le_mul_left c.factor hj
      _ = (factor * c.factor) * k := by rw [← Nat.mul_assoc, Nat.mul_comm c.factor factor]

end MachineKit.Control
