import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.Normalize

/-!
# Rational row normalization

Both scalar tests select the same branch. The reciprocal is taken
only on the selected positive denominator.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

theorem inverse (z o t : ℚ) (b : Fin n → ℚ) (c : Fin m → ℚ)
    (vs : List (Fin n)) (es : List (Fin m)) :
    Mapped real (inverseRow z o t b c vs es)
      (inverseRow (real z) (real o) (real t) (tableMap real b) (tableMap real c) vs es) := by
  unfold inverseRow
  refine (sum z b vs).bind fun d => ?_
  refine (sum z c es).bind fun u => ?_
  refine (abs d).bind fun a => ?_
  refine (le a u).bind fun h => ?_
  cases h <;> simp only [id, Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine (mul t _).bind fun den => ?_
    refine (le den z).bind fun e => ?_
    cases e
    · exact div o den
    · exact Mapped.pure _

theorem inverses (d : RowData n m L) (z o t : ℚ) (b : Fin n → ℚ)
    (c : Fin L → Fin m → ℚ) :
    Mapped (tableMap real) (inversesM d z o t b c)
      (inversesM d (real z) (real o) (real t) (tableMap real b)
        (tableMap (tableMap real) c)) :=
  gatherReal fun i =>
    inverse z o t b (c i) (Buckets.row d.vertices i) (Buckets.row d.edges i)

end BlockFlow.Impl.Fair.Rational
