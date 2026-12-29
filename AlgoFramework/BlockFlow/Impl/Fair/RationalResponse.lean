import BlockFlow.Impl.Fair.RationalWeights
import BlockFlow.Impl.Fair.RationalSweep
import BlockFlow.Impl.Fair.Response
import BlockFlow.Impl.CMGPrep.RationalWeights

/-!
# Rational response to a row weighting

Optimize the box coordinatewise and subtract the exact signed
inflow. A successful sweep returns the common cut, otherwise
both numerical tables are pointwise casts.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

open BlockFlow.Impl.CMGPrep

variable (G : Digraph n m) (u : BoxData ℚ m) (b : Fin n → ℚ) (z : ℚ)

theorem optimizer (p : Fin n → ℚ) :
    Mapped (tableMap real) (optimizerM G u z p)
      (optimizerM G (box u) (real z) (tableMap real p)) := by
  unfold optimizerM
  refine gatherReal fun e => ?_
  refine (le (p (G.head e)) (p (G.tail e))).bind fun h => ?_
  cases h
  · exact Mapped.pure _
  · exact sub z (u.back e)

theorem inflow (f : Fin m → ℚ) :
    Mapped (tableMap real) (inflowM G f) (inflowM G (tableMap real f)) :=
  (inflowM_rat G (c := f) (d := tableMap real f) (fun _ => rfl)).mono
    fun _ _ he => funext he

theorem remainder (f : Fin m → ℚ) :
    Mapped (tableMap real) (remainderM G b f) (remainderM G (tableMap real b) (tableMap real f)) :=
  (inflow G f).bind fun y => gatherReal fun i => sub (b i) (y i)

noncomputable def action (a : Action ℚ n m) : Action ℝ n m :=
  ⟨tableMap real a.flow, tableMap real a.error⟩

theorem response (d : RowData n m L) (ms : Vector (List (Fin L)) n)
    (v : Fin L → ℚ) (w : Fin L → ℚ × ℚ) :
    Mapped (Sum.map id action) (responseM G d ms u b z v w)
      (responseM G d ms (box u) (tableMap real b) (real z)
        (tableMap real v) (tableMap pair w)) := by
  unfold responseM
  refine (potential d ms z v w).bind fun p => ?_
  refine (optimizer G u z p).bind fun f => ?_
  refine (remainder G b f).bind fun e => ?_
  refine (sweep p e z).bind fun h => ?_
  cases h <;> exact Mapped.pure _

end BlockFlow.Impl.Fair.Rational
