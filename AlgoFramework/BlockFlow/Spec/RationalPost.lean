import BlockFlow.Spec.RationalGather

/-!
# Postconditions for finite scalar execution

Prove properties of every successful rational evaluation without
assuming that unrelated requests are supported. Totality is supplied
independently by the simulation theorem for the enclosing method.
-/

namespace BlockFlow.Spec

open Engine

variable {A B : Type}

def RatPost (p : Method (OpRet ℚ) A) (P : A → Prop) : Prop :=
  ∀ a, evalRat p = some a → P a

namespace RatPost

variable {p : Method (OpRet ℚ) A} {P : A → Prop} {Q : B → Prop}

theorem pure {a : A} (h : P a) : RatPost (Pure.pure a) P := by
  intro b hb
  rw [evalRat_pure] at hb
  exact Option.some.inj hb ▸ h

theorem mono (h : RatPost p P) {Q : A → Prop} (g : ∀ a, P a → Q a) : RatPost p Q :=
  fun a ha => g a (h a ha)

theorem bind (h : RatPost p P) {f : A → Method (OpRet ℚ) B}
    (hk : ∀ a, P a → RatPost (f a) Q) : RatPost (p >>= f) Q := by
  intro b hb
  rw [evalRat_bind] at hb
  obtain ⟨a, ha, hf⟩ := Option.bind_eq_some_iff.mp hb
  exact hk a (h a ha) b hf

theorem next {f : A → Method (OpRet ℚ) B}
    (hk : ∀ a, RatPost (f a) Q) : RatPost (p >>= f) Q :=
  bind (P := fun _ => True) (fun _ _ => trivial) (fun a _ => hk a)

theorem atValue {f : A → Method (OpRet ℚ) B} (a : A)
    (h : evalRat p = some a) (hk : RatPost (f a) Q) : RatPost (p >>= f) Q := by
  intro b hb
  rw [evalRat_bind, h] at hb
  exact hk b hb

theorem fold {step : A → B → Method (OpRet ℚ) A}
    (h : ∀ a b, P a → RatPost (step a b) P) {a : A} (ha : P a) (xs : List B) :
    RatPost (xs.foldlM step a) P := by
  induction xs generalizing a with
  | nil => exact pure ha
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (h a x ha).bind fun _ he => ih he

theorem gather {n : ℕ} [Inhabited A] {f : Fin n → Method (OpRet ℚ) A}
    (hd : P default) (h : ∀ i, RatPost (f i) P) :
    RatPost (Method.gather f) (fun x => ∀ i, P (x i)) := by
  rw [Method.gather_eq]
  refine fold ?_ (fun _ => hd) _
  intro x i hx
  refine (h i).bind fun y hy => pure ?_
  intro j
  by_cases he : j = i
  · simpa [he] using hy
  · simpa [he] using hx j

end RatPost
end BlockFlow.Spec
