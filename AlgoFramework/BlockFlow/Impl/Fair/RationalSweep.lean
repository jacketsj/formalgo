import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.Sweep
import BlockFlow.Spec.RationalSort

/-!
# Rational sweep transfer

The ordering, group boundaries and early stopping position agree.
Thus the two calls return the same mask, including the failure case.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

variable (p err : Fin n → ℚ) (z : ℚ)

theorem gap (v : Fin n) (xs : List (Fin n)) :
    Mapped id (endGroupM p v xs) (endGroupM (tableMap real p) v xs) := by
  cases xs with
  | nil => exact Mapped.pure _
  | cons w xs =>
    rw [endGroupM, endGroupM]
    exact (le (p w) (p v)).bind fun h => Mapped.pure _

theorem scan (xs : List (Fin n)) (flags : Vector Bool n) (a : ℚ) :
    Mapped id (scanM p err z xs flags a)
      (scanM (tableMap real p) (tableMap real err) (real z) xs flags (real a)) := by
  induction xs generalizing flags a with
  | nil => exact Mapped.pure _
  | cons v xs ih =>
    rw [scanM, scanM]
    refine (add a (err v)).bind fun t => ?_
    refine (gap p v xs).bind fun h => ?_
    cases h
    · exact ih _ t
    · refine (le z t).bind fun ok => ?_
      cases ok
      · exact Mapped.pure _
      · exact ih _ t

theorem sweep :
    Mapped id (sweepM p err z) (sweepM (tableMap real p) (tableMap real err) (real z)) := by
  have hs : Mapped id (sortByM p (List.finRange n))
      (sortByM (tableMap real p) (List.finRange n)) :=
    sortByM_rat (f := p) (g := tableMap real p) (fun _ => rfl) _
  exact hs.bind fun xs => scan p err z xs _ z

end BlockFlow.Impl.Fair.Rational
