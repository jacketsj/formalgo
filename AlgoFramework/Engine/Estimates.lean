import Engine.Trajectory
import Mathlib.Algebra.Order.Ring.Basic

/-! Propagate bounds using whatever order the mathematical domain provides.
The update and the comparison sequence need only agree by inequalities. -/
namespace Engine.Dynamics.Tracks
variable {I S O R : Type*} {a : Dynamics S O} {init : I → S} {P : I → Nat → S → Prop}

/-- This also works for sets ordered by inclusion and pointwise bounds. -/
theorem compare [Preorder R] (h : a.Tracks init P) (value : S → R) (bound : I → Nat → R)
    (advance : I → Nat → R → R)
    (mono : ∀ i n, Monotone (advance i n))
    (start : ∀ i, value (init i) ≤ bound i 0)
    (step : ∀ i n s t, P i n s → a.step s t → value t ≤ advance i n (value s))
    (budget : ∀ i n, advance i n (bound i n) ≤ bound i (n + 1)) :
    a.Tracks init (fun i n s => value s ≤ bound i n) :=
  h.derive _ start fun i n s t hs le move =>
    (step i n s t hs move).trans ((mono i n le).trans (budget i n))

/-- An inexact contraction stays below its geometric envelope plus a
fixed allowance. The allowance can be chosen without dividing by 1 - q. -/
theorem affine [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (h : a.Tracks init P) (value : S → R) (seed : I → R)
    {q err slack : R} (nonneg : 0 ≤ q) (absorbs : q * slack + err ≤ slack)
    (start : ∀ i, value (init i) ≤ seed i + slack)
    (step : ∀ i n s t, P i n s → a.step s t → value t ≤ q * value s + err) :
    a.Tracks init (fun i n s => value s ≤ q ^ n * seed i + slack) := by
  apply h.compare value (fun i n => q ^ n * seed i + slack) (fun _ _ x => q * x + err)
  · exact fun _ _ _ _ le => add_le_add_left (mul_le_mul_of_nonneg_left le nonneg) _
  · simpa using start
  · exact step
  · intro i n
    rw [mul_add, add_assoc, ← mul_assoc, pow_succ']
    exact add_le_add_right absorbs _

end Engine.Dynamics.Tracks
