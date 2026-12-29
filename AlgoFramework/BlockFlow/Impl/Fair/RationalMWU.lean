import BlockFlow.Impl.Fair.RationalResponse
import BlockFlow.Impl.Fair.Mean

/-!
# Rational multiplicative-weights run

An early return carries a cut independent of the representation.
Otherwise the two accumulated lists have the same length and the
arithmetic mean is computed with the identical divisor.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

variable (G : Digraph n m) (d : RowData n m L) (ms : Vector (List (Fin L)) n)
variable (u : BoxData ℚ m) (b : Fin n → ℚ) (z o ρ : ℚ) (v : Fin L → ℚ)

theorem run (k : ℕ) (w : Fin L → ℚ × ℚ) :
    Mapped (Sum.map id (List.map (tableMap real)))
      (runWeightsM G d ms u b z o ρ v k w)
      (runWeightsM G d ms (box u) (tableMap real b) (real z) (real o) (real ρ)
        (tableMap real v) k (tableMap pair w)) := by
  induction k generalizing w with
  | zero => exact Mapped.pure _
  | succ k ih =>
    rw [runWeightsM, runWeightsM]
    refine (response G u b z d ms v w).bind fun out => ?_
    cases out with
    | inl S => exact Mapped.pure _
    | inr a =>
      refine (update d z o ρ v a.error w).bind fun t => ?_
      refine (ih t).bind fun res => ?_
      cases res <;> exact Mapped.pure _

theorem sumFlow (xs : List (Fin m → ℚ)) (e : Fin m) :
    Mapped real (sumListM z (fun f => f e) xs)
      (sumListM (real z) (fun f => f e) (xs.map (tableMap real))) := by
  unfold sumListM
  induction xs generalizing z with
  | nil => exact Mapped.pure _
  | cons f xs ih =>
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons]
    exact (add z (f e)).bind fun t => ih t

theorem mean (xs : List (Fin m → ℚ)) :
    Mapped (tableMap real) (meanM z xs) (meanM (real z) (xs.map (tableMap real))) := by
  unfold meanM
  simp only [List.isEmpty_map]
  split
  · exact Mapped.pure _
  · rw [List.length_map]
    refine (const xs.length).bind fun c => ?_
    refine gatherReal fun e => ?_
    exact (sumFlow z xs e).bind fun t => div t c

theorem solve (k : ℕ) :
    Mapped (Sum.map id (tableMap real))
      (solveWeightsM G d ms u b z o ρ v k)
      (solveWeightsM G d ms (box u) (tableMap real b) (real z) (real o) (real ρ)
        (tableMap real v) k) := by
  unfold solveWeightsM
  refine (run G d ms u b z o ρ v k (fun _ => (o, o))).bind fun r => ?_
  cases r with
  | inl S => exact Mapped.pure _
  | inr xs => exact (mean z xs).bind fun f => Mapped.pure _

end BlockFlow.Impl.Fair.Rational
