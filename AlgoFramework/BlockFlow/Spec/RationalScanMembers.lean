import BlockFlow.Spec.RationalScanBound

/-!
# Bounded scans over checked list members

A sparse list may contain only some of the possible records of its
type. The local bound needs to hold for the records actually visited.
-/

namespace BlockFlow.Spec.RatBounded

open Engine

variable {A X : Type} {P : OpQ ℚ → Prop}

-- Sketch: At every step the head is a member of the current list,
-- and every remaining member is also a member of the original list.
theorem foldCount_mem {step : A → X → Method (OpRet ℚ) A} {inv : ℕ → A → Prop}
    (N i : ℕ) (xs : List X) (hN : i + xs.length ≤ N)
    (hstep : ∀ j < N, ∀ a x, x ∈ xs → inv j a →
      RatBounded P (step a x) (inv (j+1)))
    {a : A} (ha : inv i a) :
    RatBounded P (xs.foldlM step a) (inv (i+xs.length)) := by
  induction xs generalizing i a with
  | nil => exact pure (by simpa using ha)
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine (hstep i (by simp at hN; omega) a x (by simp) ha).bind fun b hb => ?_
    have hi : i + 1 + xs.length ≤ N := by simp at hN; omega
    have he : i + 1 + xs.length = i + (x :: xs).length := by simp; omega
    rw [← he]
    exact ih (i+1) hi (fun j hj b y hy => hstep j hj b y (by simp [hy])) hb

end BlockFlow.Spec.RatBounded
