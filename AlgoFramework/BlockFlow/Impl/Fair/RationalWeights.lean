import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.Weights

/-!
# Exact transfer of multiplicative weights

The signed weight pair, row inverse and row sums are all rational.
The incidence tables are combinatorial and are shared literally.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

theorem coefficient (w : ℚ × ℚ) (v : ℚ) :
    Mapped real (coeffM w v) (coeffM (pair w) (real v)) :=
  (sub w.2 w.1).bind fun a => mul a v

theorem potential (d : RowData n m L) (ms : Vector (List (Fin L)) n)
    (z : ℚ) (v : Fin L → ℚ) (w : Fin L → ℚ × ℚ) :
    Mapped (tableMap real) (potentialM d ms z v w)
      (potentialM d ms (real z) (tableMap real v) (tableMap pair w)) := by
  unfold potentialM
  refine (gatherReal fun i => coefficient (w i) (v i)).bind fun a => ?_
  exact gatherReal fun i => sum z a (Buckets.row ms i)

theorem updateCell (z o ρ v : ℚ) (f : Fin n → ℚ) (vs : List (Fin n)) (w : ℚ × ℚ) :
    Mapped pair (updateRow z o ρ v f vs w)
      (updateRow (real z) (real o) (real ρ) (real v) (tableMap real f) vs (pair w)) := by
  unfold updateRow
  refine (sum z f vs).bind fun e => ?_
  refine (mul e v).bind fun g => ?_
  refine (mul ρ g).bind fun q => ?_
  refine (sub o q).bind fun a => ?_
  refine (add o q).bind fun b => ?_
  refine (mul w.1 a).bind fun u => ?_
  refine (mul w.2 b).bind fun t => ?_
  exact Mapped.pure _

theorem update (d : RowData n m L) (z o ρ : ℚ) (v : Fin L → ℚ)
    (f : Fin n → ℚ) (w : Fin L → ℚ × ℚ) :
    Mapped (tableMap pair) (updateM d z o ρ v f w)
      (updateM d (real z) (real o) (real ρ) (tableMap real v)
        (tableMap real f) (tableMap pair w)) :=
  gather default_pair fun i => updateCell z o ρ (v i) f (Buckets.row d.vertices i) (w i)

end BlockFlow.Impl.Fair.Rational
