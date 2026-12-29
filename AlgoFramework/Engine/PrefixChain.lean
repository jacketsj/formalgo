import Engine.PrefixEdit
import Mathlib.Data.List.Chain

/-! A prefix edit can change the first untouched boundary as well as
internal pairs. Check the same relation on just two neighboring inputs
to maintain an ordering or a bound on successive differences. -/

namespace Engine.editPrefix
variable {A S : Type} (visit : S → A → A × S × Bool)

/-- The first entry is always visited if it exists. -/
theorem head (s : S) (xs : List A) :
    (editPrefix visit s xs).value.1.head? = xs.head?.map (fun a => (visit s a).1) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [cons]
    dsimp only
    split <;> rfl

/-- Maintain a relation at all adjacent pairs, including the pair
straddling the end of the edited prefix. -/
theorem isChain {R : A → A → Prop}
    (pair : ∀ s a b, R a b →
      R (visit s a).1 (if (visit s a).2.2 then (visit (visit s a).2.1 b).1 else b))
    (s : S) {xs : List A} (chain : xs.IsChain R) :
    (editPrefix visit s xs).value.1.IsChain R := by
  induction xs generalizing s with
  | nil => exact chain
  | cons a xs ih =>
    obtain ⟨first, rest⟩ := List.isChain_cons.mp chain
    rw [cons]
    dsimp only
    split
    · rename_i go
      refine List.isChain_cons.mpr ⟨?_, ih _ rest⟩
      intro y hy
      change y ∈ (editPrefix visit (visit s a).2.1 xs).value.1.head? at hy
      rw [head] at hy
      cases xs with
      | nil => simp at hy
      | cons b ys =>
        simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hy
        subst y
        simpa only [go, if_true] using pair s a b (first b (by simp))
    · rename_i stop
      refine List.isChain_cons.mpr ⟨?_, rest⟩
      intro b hb
      simpa [stop] using pair s a b (first b hb)

/-- Relate every entry to its successor, whether changed or untouched. -/
theorem related {R : A → A → Prop} (skip : ∀ a, R a a)
    (update : ∀ s a, R a (visit s a).1) (s : S) (xs : List A) :
    List.Forall₂ R xs (editPrefix visit s xs).value.1 := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons a xs ih =>
    rw [cons]
    dsimp only
    split
    · exact .cons (update s a) (ih _)
    · exact .cons (update s a) (List.forall₂_same.mpr fun b _ => skip b)

/-- An unchanged field has the same ordered list of values after the edit. -/
theorem map_eq {B : Type*} (f : A → B) (keep : ∀ s a, f (visit s a).1 = f a)
    (s : S) (xs : List A) :
    (editPrefix visit s xs).value.1.map f = xs.map f := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [cons]
    dsimp only
    split <;> simp only [Charged.pay_value, List.map_cons, keep, ih]

end Engine.editPrefix
