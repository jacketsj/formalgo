import BlockFlow.Impl.BuildRat.Primitives

/-!
# Rational first cut pass

Membership tests depend on the structural arrays only. Each pass
produces the same support flag and the casts of the finite sums.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

theorem cond {A B : Type} {φ : A → B} (b : Bool)
    {u : Method (OpRet ℚ) A} {v : Method (OpRet ℝ) B}
    (h : Mapped φ u v) (a : A) :
    Mapped φ (l3a_cond b u a) (l3a_cond b v (φ a)) := by
  unfold l3a_cond
  split
  · exact h
  · exact Mapped.pure _

noncomputable def withFlag (z : ℚ × Bool) : ℝ × Bool := (z.1, z.2)

noncomputable def totals (z : ℚ × ℚ × Bool) : ℝ × ℝ × Bool := (z.1, z.2.1, z.2.2)

theorem bump (w f : ℚ) :
    Mapped withFlag (do let v ← l3a_add w f; pure (v, true))
      (do let v ← l3a_add w f; pure (v, true)) :=
  (add w f).bind fun t => Mapped.pure _

variable (b : Fin n → ℚ) (d : Fin m → ℚ) (k : Fin L)

theorem firstInc (v : Fin n) (w u : ℚ) (h : Bool) (es : List (Fin m)) :
    Mapped totals (l3a_cutIncPass1 x d k v w u h es)
      (l3a_cutIncPass1 x.real (tableMap liftQ d) k v w u h es) := by
  induction es generalizing w u h with
  | nil => exact Mapped.pure _
  | cons e es ih =>
    rw [l3a_cutIncPass1, l3a_cutIncPass1]
    refine (cond _ (sub u (d e)) u).bind fun a => ?_
    refine (cond _ (bump w (x.flow e)) (w, h)).bind fun y => ?_
    refine (cond _ (bump y.1 (x.slack e)) y).bind fun z => ?_
    exact ih z.1 a z.2

theorem firstScan (w u : ℚ) (h : Bool) (us : List (Fin (n + m))) :
    Mapped totals (l3a_cutScan1 x b d k w u h us)
      (l3a_cutScan1 x.real (tableMap liftQ b) (tableMap liftQ d) k w u h us) := by
  induction us generalizing w u h with
  | nil => exact Mapped.pure _
  | cons i us ih =>
    rw [l3a_cutScan1, l3a_cutScan1]
    split
    · rename_i v _
      refine (add u (b v)).bind fun a => ?_
      refine (firstInc x d k v w a h (x.inc v)).bind fun z => ?_
      exact ih z.1 z.2.1 z.2.2
    · rename_i e _
      refine (add u (d e)).bind fun a => ?_
      refine (cond _ (bump w (x.flow e)) (w, h)).bind fun y => ?_
      refine (cond _ (bump y.1 (x.slack e)) y).bind fun z => ?_
      exact ih z.1 a z.2

end BlockFlow.Impl.BuildRat
