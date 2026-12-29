import BlockFlow.Impl.Fair.RationalScalar
import BlockFlow.Impl.Fair.Advance

/-!
# Rational cut uncrossing and augmentation

A cut reply updates the mask through two exact residual comparisons.
A flow reply changes only the represented flow and objective value.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

variable (G : Digraph n m) (u : BoxData ℚ m)

theorem residual (S : Vector Bool n) :
    Mapped real (residualM G u S) (residualM G (box u) S) := by
  unfold residualM
  refine (const 0).bind fun z => ?_
  refine ratLink_sumFold (List.finRange m) (a := residualVal G u S z)
    (b := residualVal G (box u) S (real z)) (z := z) rfl ?_
  intro e
  unfold residualVal
  split_ifs <;> rfl

theorem uncross (S X : Vector Bool n) :
    Mapped id (uncrossM G u S X) (uncrossM G (box u) S X) := by
  unfold uncrossM
  refine (residual G u (intersect S X)).bind fun a => ?_
  refine (residual G u (unite S X)).bind fun b => ?_
  refine (le a b).bind fun h => ?_
  exact Mapped.pure _

theorem target (s t : Fin n) (τ : ℚ) :
    Mapped (tableMap real) (targetM s t τ) (targetM s t (real τ)) := by
  unfold targetM
  refine (const 0).bind fun z => ?_
  refine (sub z τ).bind fun a => ?_
  unfold Mapped
  apply RatLink.pure
  funext v
  simp only [tableMap, apply_ite real]

noncomputable def iter (a : IterationData ℚ n m) : IterationData ℝ n m :=
  ⟨a.cut, tableMap real a.flow, a.value, a.count⟩

theorem advance (a : IterationData ℚ n m) (τ : ℚ) (r : Sum (Vector Bool n) (Fin m → ℚ)) :
    Mapped iter (advanceM G a u τ r)
      (advanceM G (iter a) (box u) (real τ) (r.map id (tableMap real))) := by
  cases r with
  | inl X => exact (uncross G u a.cut X).bind fun _ => Mapped.pure _
  | inr f =>
    refine (gatherReal fun e => add (a.flow e) (f e)).bind fun h => ?_
    exact (add a.value τ).bind fun v => Mapped.pure _

end BlockFlow.Impl.Fair.Rational
