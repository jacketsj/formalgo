import BlockFlow.Impl.BuildRat.Primitives

/-!
# Rational residual scans

The two list scans use the stored incidence and group membership
orders. Their branches depend only on finite indices.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

theorem inflow (v : Fin n) (z : ℚ) (es : List (Fin m)) :
    Mapped liftQ (l3a_sumInflowList x v z es) (l3a_sumInflowList x.real v z es) := by
  induction es with
  | nil => exact Mapped.pure _
  | cons e es ih =>
    rw [l3a_sumInflowList, l3a_sumInflowList]
    refine ih.bind fun r => ?_
    simp only [IpmIn.real]
    split_ifs
    · exact Mapped.pure _
    · exact add _ _
    · exact sub _ _
    · exact Mapped.pure _

theorem balance (z : ℚ) (v : Fin n) :
    Mapped liftQ (l3a_resBalVertex x z v) (l3a_resBalVertex x.real z v) :=
  (inflow x v z (x.inc v)).bind fun r => sub r (x.sDemand v)

theorem capacity (e : Fin m) :
    Mapped liftQ (l3a_resCap x e) (l3a_resCap x.real e) :=
  (add (x.flow e) (x.slack e)).bind fun r => sub r (x.cap e)

theorem members (z : ℚ) (es : List (Fin m)) :
    Mapped liftQ (l3a_Pmembers x z es) (l3a_Pmembers x.real z es) := by
  induction es with
  | nil => exact Mapped.pure _
  | cons e es ih =>
    rw [l3a_Pmembers, l3a_Pmembers]
    exact ih.bind fun r => (mul (x.coeff e) (x.flow e)).bind fun t => add t r

theorem load (z : ℚ) (j : Fin J) :
    Mapped liftQ (l3a_resLoadVertex x z j) (l3a_resLoadVertex x.real z j) :=
  (members x z (x.members j)).bind fun r => sub (x.load j) r

end BlockFlow.Impl.BuildRat
