import Engine.ProjectedSums
import Engine.WeightedAverage
import Engine.IndexCut

/-! Centering finite increments by a rounded weighted mean provides
the local inequalities for truncated-coordinate accounting. -/

namespace Engine.Grid

open FinitePairing

/-- The bounded grid search computes the rounded weighted mean when the
search bound contains every value. -/
theorem bounded_mean {ι : Type*} [Fintype ι] (w v : ι → Nat) (B : Nat)
    (h : ∀ i, v i ≤ B) :
    bounded (pair w v) (total w) B = roundUp (pair w v) (total w) := by
  apply bounded_eq
  simpa only [Nat.mul_comm B (total w)] using pair_le w v B (fun _ => Nat.zero_le _) h

end Engine.Grid

namespace Engine.Quadratic

open scoped BigOperators
open FinitePairing

/-- Charging the same rounded weighted mean at every coordinate yields
a cumulative bound for each coordinate's excess above those charges. -/
theorem centered {ι : Type*} [Fintype ι] {w inc : Nat → ι → Nat} {fee : Nat → Nat}
    {B T : Nat}
    (initial : ∀ i, w 0 i = 0)
    (update : ∀ t < T, ∀ i, w (t + 1) i = w t i + inc t i - fee t)
    (center : ∀ t < T, fee t = Grid.roundUp (pair (w t) (inc t)) (total (w t)))
    (size : ∀ t < T, ∀ i, inc t i ≤ B)
    (rate : Fintype.card ι * B ^ 2 ≤ T) :
    ∀ i, (∑ t ∈ Finset.range T, inc t i) ≤ (∑ t ∈ Finset.range T, fee t) + T := by
  apply cumulative_rate (fee := fun t _ => fee t) initial update _ size _ rate
  · intro t ht
    change pair (w t) (inc t) ≤ pair (w t) (fun _ => fee t)
    rw [pair_const, Nat.mul_comm (total (w t)), center t ht]
    exact Grid.weighted_le_roundUp (w t) (inc t)
  · intro t ht _
    rw [center t ht]
    exact Grid.roundUp_le_max (w t) (inc t) B (size t ht)

end Engine.Quadratic

