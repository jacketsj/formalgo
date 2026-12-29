import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.Box

/-!
# Rational residual box

A frozen edge has both directions disabled. The freeze test is
shared even on equality with the threshold.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

theorem frozen (c f z k : ℚ) (s t : Bool) :
    Mapped id (frozenM c f z k s t)
      (frozenM (real c) (real f) (real z) (real k) s t) := by
  unfold frozenM
  split_ifs
  · exact (mul k c).bind fun a => le a f
  · exact (mul k c).bind fun a => (sub z f).bind fun b => le a b
  · exact Mapped.pure _

theorem edge (c f z k : ℚ) (s t : Bool) :
    Mapped pair (boxEdge c f z k s t)
      (boxEdge (real c) (real f) (real z) (real k) s t) := by
  unfold boxEdge
  refine (frozen c f z k s t).bind fun h => ?_
  cases h
  · refine (sub c f).bind fun a => ?_
    exact (add c f).bind fun b => Mapped.pure _
  · exact Mapped.pure _

theorem boxes (G : Digraph n m) (c f : Fin m → ℚ) (S : Vector Bool n) (θ : ℚ) :
    Mapped box (boxM G c f S θ)
      (boxM G (tableMap real c) (tableMap real f) S (real θ)) := by
  unfold boxM
  refine (const 0).bind fun z => ?_
  refine (const 1).bind fun o => ?_
  refine (sub o θ).bind fun k => ?_
  refine (gather default_pair fun e => edge (c e) (f e) z k
    S[(G.tail e).val] S[(G.head e).val]).bind fun y => ?_
  exact Mapped.pure _

end BlockFlow.Impl.Fair.Rational
