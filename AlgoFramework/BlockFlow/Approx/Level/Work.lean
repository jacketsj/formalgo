import BlockFlow.Approx.Level.Result
import Engine.BinaryLawWork

/-!
# L10: total input size of the recursive calls

LRW §5.4. Count each active vertex and both incidences of each edge
at every visited subproblem. This charge includes leaves and failed
paths. A simulation must still bound its local work in these units.
-/

namespace BlockFlow.Approx.Level

open Engine Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Length of a vertex record with incoming and outgoing edges. -/
def vertexFee (G : Digraph n m) (v : Fin n) : ℕ :=
  1 + #{e | G.tail e = v} + #{e | G.head e = v}

-- Sketch: Each edge occurs once at its tail and once at its head,
-- including both occurrences when they refer to a single vertex.
theorem vertexFee_sum (G : Digraph n m) :
    ∑ v, vertexFee G v = n + 2 * m := by
  have hd (f : Fin m → Fin n) : ∑ v, #{e | f e = v} = m := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  simp only [vertexFee, sum_add_distrib, hd, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

variable (p : Params G c) (draw : Finset (Fin n) → PMF (Split n))

/-- Instrumented clustering law recording total incidence size. -/
noncomputable def measuredLevel : PMF ((Fin n → ℕ) × ℕ) :=
  ((clustering p draw).measured (fun A => ∑ v ∈ A, vertexFee G v)).run p.depth univ

-- Sketch: Erasing the charges recovers the original distribution.
theorem measuredLevel_value :
    (measuredLevel p draw).map Prod.fst = levelLaw p draw :=
  BinaryLaw.measured_value _ _ _ _

-- Sketch: Apply the disjoint recursion bound with positive vertex
-- charges, then evaluate the sum on the root.
theorem measuredLevel_le (y : (Fin n → ℕ) × ℕ) (hy : y ∈ (measuredLevel p draw).support) :
    y.2 ≤ (p.depth + 1) * (n + 2 * m) := by
  have hw := splits_mass p draw (vertexFee G) (by intro v; unfold vertexFee; omega)
  simpa only [vertexFee_sum] using
    (clustering p draw).measured_le _ hw p.depth univ y hy

end BlockFlow.Approx.Level
