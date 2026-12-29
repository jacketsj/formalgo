import BlockFlow.Impl.Finite.OuterPoint

/-! Primal coordinate update from the numbered finite solver
buffer. All three represented vectors are traversed exactly once. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket Engine.Library
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Saddle

namespace PointData

variable {n m J : ℕ}

/-- Read the numbered solver output in the original lifted
coordinate order and apply the one-quotient primal update. -/
def primalMovePlan (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts) : Charged (PointData n m J) :=
  (tabulatePlan (fun e : Fin m => Charged.pay 16
    (primalIndex N h p.flow[e.val] (r (l3a_cFlow e))))).thenDo fun f =>
  (tabulatePlan (fun e : Fin m => Charged.pay 16
    (primalIndex N h p.slack[e.val] (r (l3a_cSlack e))))).thenDo fun s =>
  (tabulatePlan (fun j : Fin J => Charged.pay 16
    (primalIndex N h p.load[j.val] (r (l3a_cLoad j))))).thenDo fun z =>
    Charged.pay 1 {p with flow := f, slack := s, load := z}

/-- Each stored primal numerator undergoes exactly one update
with the corresponding solver coordinate. -/
-- Sketch: Erase the actual vector tabulations and split the
-- original lifted coordinate index.
theorem primalMovePlan_num {I : BlockInstance} (p : PointData I.n I.m I.J)
    (N : ℕ) (h : Fraction) (r : Fin (I.m+(I.m+I.J)) → Parts) (i : I.Coord) :
    (p.primalMovePlan N h r).value.primalNum i = primalIndex N h (p.primalNum i) (r (numC I i)) := by
  rcases i with e | (e | j) <;>
    simp only [primalMovePlan,Charged.thenDo_value,tabulatePlan_value,Charged.pay_value,
      primalNum,Vector.getElem_ofFn] <;> rfl

/-- The primal rounding loses at most one grid unit against the
exact conceptual update, with downward direction. -/
-- Sketch: Apply the scalar quotient estimate at every coordinate.
theorem primalMovePlan_bounds {I : BlockInstance} (p : PointData I.n I.m I.J)
    (S N : ℕ) (hS : 0<S) (hN : 0<N) (h : Fraction)
    (r : Fin (I.m+(I.m+I.J)) → Parts) (i : I.Coord) :
    let X := moved I (p.primal S) h.model (fun i => value N (r (numC I i)))
    let Y := (p.primalMovePlan N h r).value.primal S
    Y i ≤ X i ∧ X i-Y i < 1/(S:ℝ) := by
  intro X Y
  unfold Y PointData.primal
  rw [primalMovePlan_num]
  exact primalIndex_bounds S N hS hN h (p.primalNum i) (r (numC I i))

/-- The represented prices are retained without any arithmetic. -/
-- Sketch: All three tabulations replace primal fields only.
theorem primalMovePlan_prices (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts) (i : Fin n ⊕ Fin m ⊕ Fin J) :
    (p.primalMovePlan N h r).value.priceNum i = p.priceNum i := by
  rcases i with v | (e | j) <;> rfl

/-- The update pays constant integer work per coordinate and the
actual vector materializations. -/
-- Sketch: Substitute the three finite tabulation costs.
theorem primalMovePlan_cost (p : PointData n m J) (N : ℕ) (h : Fraction)
    (r : Fin (m+(m+J)) → Parts) :
    (p.primalMovePlan N h r).cost = 20*(m+m+J)+7 := by
  simp only [primalMovePlan,Charged.thenDo_cost,tabulatePlan_cost,Charged.pay_cost,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

end PointData
end BlockFlow.Impl.Finite.Outer
