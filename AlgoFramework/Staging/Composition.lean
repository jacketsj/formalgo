import Staging.Rules

/-!
# Composition of valid compiler passes

LLM-generated; not checked by a human.

A valid pass simulates a complete run with its step multiplier and the available credits.
Composing passes scales the first pass's credits by the second pass's multiplier.
-/

namespace Staging

variable {O G S P H T Q J U : Type}

/-- A valid pass carries a run to the lowered program and accounts for its remaining credits. -/
theorem Valid.run {A : Model O G S} {B : Model P H T} {p : Pass O G P H}
    {R : S → T → Nat → Prop} {k : Nat} (h : Valid A B p R k)
    {a s u n} (hr : Run A a s u n) {t c} (hs : R s t c) :
    ∃ v d m, Run B (p.lower a) t v m ∧ R u v d ∧ m + d ≤ k * n + c := by
  have hk := h.positive
  induction hr generalizing t c with
  | act ha => exact h.op hs ha
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨w, b, m₁, h₁, hw, hb₁⟩ := ih₁ hs
    obtain ⟨v, d, m₂, h₂, hv, hb₂⟩ := ih₂ hw
    refine ⟨v, d, m₁ + m₂, Run.seq h₁ h₂, hv, ?_⟩
    rw [Nat.mul_add]
    omega
  | yes hguard _ ih =>
    obtain ⟨v, d, m, hrun, hv, hb⟩ := ih hs
    refine ⟨v, d, m + 1, Run.yes (h.test hs hguard) hrun, hv, ?_⟩
    rw [Nat.mul_succ]
    omega
  | no hguard _ ih =>
    obtain ⟨v, d, m, hrun, hv, hb⟩ := ih hs
    refine ⟨v, d, m + 1, Run.no (h.test hs hguard) hrun, hv, ?_⟩
    rw [Nat.mul_succ]
    omega
  | stop hguard =>
    exact ⟨t, c, 1, Run.stop (h.test hs hguard), hs, by simp; omega⟩
  | more hguard _ _ ih₁ ih₂ =>
    obtain ⟨w, b, m₁, h₁, hw, hb₁⟩ := ih₁ hs
    obtain ⟨v, d, m₂, h₂, hv, hb₂⟩ := ih₂ hw
    refine ⟨v, d, 1 + m₁ + m₂, Run.more (h.test hs hguard) h₁ h₂, hv, ?_⟩
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- The second pass lowers each replacement program emitted by the first pass. -/
def Pass.comp (second : Pass P H Q J) (first : Pass O G P H) : Pass O G Q J where
  emit o := second.lower (first.emit o)
  guard g := second.guard (first.guard g)

theorem Pass.lower_comp (second : Pass P H Q J) (first : Pass O G P H) :
    (second.comp first).lower = second.lower ∘ first.lower := by
  funext a
  change (second.comp first).lower a = second.lower (first.lower a)
  induction a with
  | act => rfl
  | seq a b ih₁ ih₂ => simp only [Pass.lower, ih₁, ih₂]
  | branch g a b ih₁ ih₂ =>
    simp only [Pass.lower, ih₁, ih₂]
    rfl
  | loop g a ih =>
    simp only [Pass.lower, ih]
    rfl

/-- An intermediate state carries credits for both passes. -/
def composeRelation (R₁ : S → T → Nat → Prop) (R₂ : T → U → Nat → Prop)
    (k₂ : Nat) (s : S) (t : U) (c : Nat) : Prop :=
  ∃ z c₁ c₂, R₁ s z c₁ ∧ R₂ z t c₂ ∧ c = k₂ * c₁ + c₂

/-- Validity composes with the product of the step multipliers. -/
theorem Valid.comp {A : Model O G S} {B : Model P H T} {C : Model Q J U}
    {first : Pass O G P H} {second : Pass P H Q J}
    {R₁ : S → T → Nat → Prop} {R₂ : T → U → Nat → Prop} {k₁ k₂ : Nat}
    (h₂ : Valid B C second R₂ k₂) (h₁ : Valid A B first R₁ k₁) :
    Valid A C (second.comp first) (composeRelation R₁ R₂ k₂) (k₂ * k₁) := by
  refine ⟨Nat.mul_pos h₂.positive h₁.positive, ?_, ?_⟩
  · intro s t c g b hrel hcheck
    obtain ⟨z, c₁, c₂, hz, ht, _⟩ := hrel
    exact h₂.test ht (h₁.test hz hcheck)
  · intro s t c o u n hrel haction
    obtain ⟨z, c₁, c₂, hz, ht, rfl⟩ := hrel
    obtain ⟨w, d₁, m₁, hr₁, hw, hb₁⟩ := h₁.op hz haction
    obtain ⟨v, d₂, m₂, hr₂, hv, hb₂⟩ := h₂.run hr₁ ht
    refine ⟨v, k₂ * d₁ + d₂, m₂, hr₂, ⟨w, d₁, d₂, hw, hv, rfl⟩, ?_⟩
    have hscaled := Nat.mul_le_mul_left k₂ hb₁
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hscaled
    omega

end Staging
