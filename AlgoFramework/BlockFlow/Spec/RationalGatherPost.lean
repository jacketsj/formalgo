import BlockFlow.Spec.RationalPost
import Engine.MethodGatherWork

/-! Pointwise postconditions through the measured indexed gather.
Every pure vector replacement preserves a valid untouched cell.
This is independent of the callback's scalar execution trace. -/

namespace BlockFlow.Spec.RatPost
open Engine
variable {A : Type} {n : Nat} {P : Fin n → A → Prop}
variable {f : Fin n → Method (OpRet ℚ) (Charged A)}

theorem gatherWorkFrom (h : ∀ i, RatPost (f i) (fun z => P i z.value))
    (is : List (Fin n)) (a : Charged (Vector A n)) (ha : ∀ i, P i (Method.readVector a.value i)) :
    RatPost (Method.gatherWorkFrom f is a) (fun z => ∀ i, P i (z.value i)) := by
  induction is generalizing a with
  | nil => exact pure ha
  | cons i is ih =>
    rw [Method.gatherWorkFrom]
    refine RatPost.bind (f := fun z => Method.gatherWorkFrom f is
      ⟨a.value.set i.val z.value, a.cost + z.cost + 2⟩)
      (Q := fun z => ∀ j, P j (z.value j)) (h i) ?_
    intro z hz
    apply ih
    intro j
    simp only [Method.readVector_set]
    by_cases he : j = i
    · subst j; simpa using hz
    · simpa [Function.update_of_ne he] using ha j

theorem gatherWork (h : ∀ i, RatPost (f i) (fun z => P i z.value)) (init : A)
    (hi : ∀ i, P i init) : RatPost (Method.gatherWork f init) (fun z => ∀ i, P i (z.value i)) := by
  apply gatherWorkFrom h
  intro i
  simpa [Method.readVector,Charged.pay] using hi i

end BlockFlow.Spec.RatPost
