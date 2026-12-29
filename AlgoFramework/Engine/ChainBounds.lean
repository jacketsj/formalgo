import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-! Local relations between consecutive list entries suffice to propagate
bounds across the full chain. -/

namespace Engine.ChainBounds

/-- Propagate a property from the initial entry through adjacent relations. -/
theorem propagate {A : Type*} {R : A → A → Prop} {P : A → Prop} {xs : List A}
    (chain : xs.IsChain R) (base : ∀ a ∈ xs.head?, P a)
    (step : ∀ a b, R a b → P a → P b) : ∀ a ∈ xs, P a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := base a (by simp)
    have htail := List.isChain_cons.mp chain
    have next : ∀ b ∈ xs.head?, P b := fun b hb => step a b (htail.1 b hb) ha
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih htail.2 next b hb

section Ordered

variable {A B : Type*} [AddMonoid B] [Preorder B] [AddLeftMono B] [AddRightMono B]

private theorem nextBound (stamp span : A → B) {a b : A}
    (h : span a + span a ≤ span b ∧ stamp a ≤ stamp b + span b) :
    stamp a + (span a + span a) ≤ stamp b + (span b + span b) := by
  calc
    _ ≤ (stamp b + span b) + span b := add_le_add h.2 h.1
    _ = _ := add_assoc _ _ _

/-- Doubling spans and adjacent stamp bounds propagate a strict bound
on the doubled span from the initial entry. -/
theorem overlap (stamp span : A → B) {now : B} {xs : List A}
    (chain : xs.IsChain (fun a b => span a + span a ≤ span b ∧ stamp a < stamp b + span b))
    (first : ∀ a ∈ xs.head?, now < stamp a + span a)
    (positive : ∀ a ∈ xs, 0 < span a) :
    ∀ a ∈ xs, now < stamp a + (span a + span a) := by
  refine propagate (P := fun a => now < stamp a + (span a + span a)) chain ?_ ?_
  · intro a ha
    exact (first a ha).trans_le (add_le_add (le_refl (stamp a))
      (le_add_of_nonneg_right (positive a (List.mem_of_mem_head? ha)).le))
  · exact fun a b hab ha => ha.trans_le (nextBound stamp span ⟨hab.1, hab.2.le⟩)

/-- With weak adjacent and initial bounds, the propagated bound is weak.
Nonnegativity is sufficient for the initial doubling. -/
theorem overlap_le (stamp span : A → B) {now : B} {xs : List A}
    (chain : xs.IsChain (fun a b => span a + span a ≤ span b ∧ stamp a ≤ stamp b + span b))
    (first : ∀ a ∈ xs.head?, now ≤ stamp a + span a)
    (nonneg : ∀ a ∈ xs, 0 ≤ span a) :
    ∀ a ∈ xs, now ≤ stamp a + (span a + span a) := by
  refine propagate (P := fun a => now ≤ stamp a + (span a + span a)) chain ?_ ?_
  · intro a ha
    exact (first a ha).trans (add_le_add (le_refl (stamp a))
      (le_add_of_nonneg_right (nonneg a (List.mem_of_mem_head? ha))))
  · exact fun a b hab ha => ha.trans (nextBound stamp span hab)

end Ordered
end Engine.ChainBounds
