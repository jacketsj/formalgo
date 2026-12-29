import BlockFlow.Impl.BuildRat.Crossing
import BlockFlow.Impl.BuildRat.CutTotals

/-!
# Rational second cut pass

A vertex or midpoint contributes the same crossing records in the
same order. Both orientations use the signed denominator supplied
by the first pass.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

variable (r : Rows ℚ (m + (m + J)) (L + J))
variable (c : Cols ℚ (L + J) (m + (m + K)))

variable (k : Fin L) (w d : ℚ)

theorem secondInc (v : Fin n) (es : List (Fin m)) :
    Mapped pair (l3a_cutIncPass2 x k w d v r c es)
      (l3a_cutIncPass2 x.real k w d v (rowsOf r) (colsOf c) es) := by
  induction es generalizing r c with
  | nil => exact Mapped.pure _
  | cons e es ih =>
    rw [l3a_cutIncPass2, l3a_cutIncPass2]
    refine (cond _ (crossFlow x r c k d e) (r, c)).bind fun y => ?_
    refine (cond _ (crossSlack x y.1 y.2 k d e) y).bind fun z => ?_
    exact ih z.1 z.2

theorem secondScan (us : List (Fin (n + m))) :
    Mapped pair (l3a_cutScan2 x k w d r c us)
      (l3a_cutScan2 x.real k w d (rowsOf r) (colsOf c) us) := by
  induction us generalizing r c with
  | nil => exact Mapped.pure _
  | cons i us ih =>
    rw [l3a_cutScan2, l3a_cutScan2]
    split
    · rename_i v _
      refine (secondInc x r c k w d v (x.inc v)).bind fun z => ?_
      exact ih z.1 z.2
    · rename_i e _
      refine (cond _ (crossFlow x r c k w e) (r, c)).bind fun y => ?_
      refine (cond _ (crossSlack x y.1 y.2 k w e) y).bind fun z => ?_
      exact ih z.1 z.2

variable (b : Fin n → ℚ) (u : Fin m → ℚ) (z : ℚ)

noncomputable def cutResult (o : ℚ × Rows ℚ N p × Cols ℚ p q) :=
  (liftQ o.1, pair o.2)

theorem process :
    Mapped cutResult (l3a_processCut x b u k z r c)
      (l3a_processCut x.real (tableMap liftQ b) (tableMap liftQ u) k z (rowsOf r) (colsOf c)) := by
  unfold l3a_processCut
  refine (firstScan x b u k z z false (x.cuts k)).bind fun y => ?_
  refine (cond _ ((div y.2.1 y.1).bind fun t => div t x.h) z).bind fun g => ?_
  refine (cond _ (sub z y.1) z).bind fun neg => ?_
  refine (cond _ (secondScan x r c k y.1 neg (x.cuts k)) (r, c)).bind fun s => ?_
  exact Mapped.pure _

theorem cutLoop (ks : List (Fin L)) (g : Fin (L + J) → ℚ) :
    Mapped state (l3a_cutLoop x b u z ks r c g)
      (l3a_cutLoop x.real (tableMap liftQ b) (tableMap liftQ u) z ks
        (rowsOf r) (colsOf c) (tableMap liftQ g)) := by
  induction ks generalizing r c g with
  | nil => exact Mapped.pure _
  | cons k ks ih =>
    rw [l3a_cutLoop, l3a_cutLoop]
    refine (process x r c k b u z).bind fun y => ?_
    have h := ih y.2.1 y.2.2 (Function.update g (l3a_pCut k) y.1)
    rw [tableMap_update] at h
    exact h

end BlockFlow.Impl.BuildRat
