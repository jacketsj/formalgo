import BlockFlow.Approx.CMGSparseProjectionUpdate
import BlockFlow.Approx.CMGMatrix
import BlockFlow.Approx.CMGDrop

/-!
# Sparse replay of the flow-matrix projection

LRW Appendix A, Claim `compute-projection`. For every sign vector, replay
the preceding sparse matching lists on the initial diagonal projection.
Linearity of the flow-matrix update shows that the resulting scalar
vector, divided by the vertex weights, is precisely the projection
used in the potential argument. No dense matrix is used by replay.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n : ℕ}

/-- Unnormalized scalar projection of a row of the analysis matrix. -/
def rowProjection (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool) (u : Fin n) : ℝ :=
  ∑ w, F u w * sgn (σ w)

-- Sketch: The same factor 1/d(u) appears at all coordinates of the row,
-- so it passes through the summation.
theorem fmProj_eq_rowProjection (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool) (u : Fin n) :
    fmProj d F σ u = rowProjection F σ u / d u := by
  unfold fmProj proj rowProjection
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro w _
  ring

-- Sketch: Diagonal matrix rows have exactly one nonzero coordinate.
theorem rowProjection_diagonal (d : Fin n → ℝ) (σ : Fin n → Bool) (u : Fin n) :
    rowProjection (fmDiagonal d) σ u = d u * sgn (σ u) := by
  simp [rowProjection, fmDiagonal, ite_mul]

-- Sketch: Exchange the coordinate and matching sums. The sign projection of
-- each weighted row difference is the corresponding difference of projected rows.
theorem rowProjection_update (d : Fin n → ℝ) (F M : Fin n → Fin n → ℝ) (σ : Fin n → Bool) (u : Fin n) :
    rowProjection (fmUpdate d F M) σ u = rowProjection F σ u +
      ∑ v, M u v / 2 * (rowProjection F σ v / d v - rowProjection F σ u / d u) := by
  unfold rowProjection fmUpdate
  simp_rw [add_mul, Finset.sum_mul]
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ)]
  congr 1
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ w, M u v / 2 * ((F v w * sgn (σ w)) / d v - (F u w * sgn (σ w)) / d u) := by
      apply sum_congr rfl
      intro w _
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]

-- Sketch: The scalar matching scan equals the projected matrix update by the
-- record-matrix formula and the rowProjection linearity identity.
theorem sparseProjectionUpdate_correct (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (es : List (Arc (Fin n))) :
    sparseProjectionUpdate d (rowProjection F σ) es = rowProjection (fmUpdate d F (symMass es)) σ := by
  funext u
  rw [sparseProjectionUpdate_eq, rowProjection_update]

/-- Replay a history on an already prepared unnormalized scalar vector. -/
noncomputable def projectionReplayFrom (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (z : Fin n → ℝ) : Fin n → ℝ := history.foldl (sparseProjectionUpdate d) z

/-- Dense analysis matrix specified by the same sparse matching history. -/
noncomputable def historyMatrix (d : Fin n → ℝ) (history : List (List (Arc (Fin n)))) :
    Fin n → Fin n → ℝ := history.foldl (fun F es => fmUpdate d F (symMass es)) (fmDiagonal d)

/-- Compute the normalized projection of a sparse history for a new sign vector. -/
noncomputable def projectionReplay (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (σ : Fin n → Bool) (v : Fin n) : ℝ :=
  projectionReplayFrom d history (fun u => d u * sgn (σ u)) v / d v

-- Sketch: Induct on the history and apply the one-round projection identity at
-- each step, using the updated analysis matrix in the induction hypothesis.
theorem projectionReplayFrom_correct (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (F : Fin n → Fin n → ℝ) (σ : Fin n → Bool) :
    projectionReplayFrom d history (rowProjection F σ) =
      rowProjection (history.foldl (fun F es => fmUpdate d F (symMass es)) F) σ := by
  induction history generalizing F with
  | nil => rfl
  | cons es history ih =>
    simp only [projectionReplayFrom, List.foldl_cons]
    rw [sparseProjectionUpdate_correct]
    exact ih _

-- Sketch: The replay starts at the diagonal's projection. Its unnormalized
-- output agrees with the full analysis matrix; normalizing gives fmProj.
theorem projectionReplay_correct (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (σ : Fin n → Bool) : projectionReplay d history σ = fmProj d (historyMatrix d history) σ := by
  funext v
  unfold projectionReplay historyMatrix
  have hstart : (fun u => d u * sgn (σ u)) = rowProjection (fmDiagonal d) σ := by
    funext u
    exact (rowProjection_diagonal d σ u).symm
  rw [hstart, projectionReplayFrom_correct, fmProj_eq_rowProjection]

end BlockFlow.Approx
