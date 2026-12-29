import BlockFlow.Impl.BuildRat.Primitives

/-!
# Rational local coefficients

Each coordinate uses just one branch of the explicit index
equivalence. The auxiliary absolute-value table accumulates over
the same block indices in both interpretations.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

noncomputable def triple (z : ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ := (z.1, z.2.1, z.2.2)

theorem coefficient (u d : ℚ) (c : Fin (m + (m + J))) :
    Mapped triple (l3a_coefAt x u d c) (l3a_coefAt x.real u d c) := by
  unfold l3a_coefAt
  split
  · rename_i e _
    refine (div (x.flow e) d).bind fun a => ?_
    refine (sub (x.yBal (x.head e)) (x.yBal (x.tail e))).bind fun h => ?_
    refine (add h (x.yCap e)).bind fun b => ?_
    refine (mul (x.coeff e) (x.yLoad (x.group e))).bind fun g => ?_
    refine (sub b g).bind fun y => ?_
    refine (sub (x.cFlow e) y).bind fun v => ?_
    exact (div u (x.flow e)).bind fun k => Mapped.pure _
  · split
    · rename_i e _
      refine (div (x.slack e) d).bind fun a => ?_
      refine (sub (x.cSlack e) (x.yCap e)).bind fun b => ?_
      exact (div u (x.slack e)).bind fun k => Mapped.pure _
    · rename_i j _
      refine (div (x.load j) d).bind fun a => ?_
      refine (mul x.tau (x.w j)).bind fun t => ?_
      refine (add t (x.cLoad j)).bind fun v => ?_
      refine (sub v (x.yLoad j)).bind fun b => ?_
      refine (constant (x.groupSize j)).bind fun s => ?_
      exact (div s (x.load j)).bind fun k => Mapped.pure _

theorem f0 (a b k : ℚ) :
    Mapped liftQ (l3a_f0Coord a b k) (l3a_f0Coord a b k) :=
  (sub b k).bind fun d => (mul a d).bind fun m => abs m

theorem accumulate (blk : Fin N → Fin q) (v : Fin N → ℚ)
    (cs : List (Fin N)) (arr : Fin q → ℚ) :
    Mapped (tableMap liftQ) (l3a_f0Loop blk v cs arr)
      (l3a_f0Loop blk (tableMap liftQ v) cs (tableMap liftQ arr)) := by
  induction cs generalizing arr with
  | nil => exact Mapped.pure _
  | cons c cs ih =>
    rw [l3a_f0Loop, l3a_f0Loop]
    refine (add (arr (blk c)) (v c)).bind fun y => ?_
    rw [← tableMap_update]
    exact ih _

end BlockFlow.Impl.BuildRat
