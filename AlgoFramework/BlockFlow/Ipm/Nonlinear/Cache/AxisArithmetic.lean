import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedBridge

/-!
# Exact dense arithmetic under a coordinate permutation

A physical block can use its own order of member coordinates.
The finite root bisection receives a scalar invariant under that
order, and the vector and matrix operations commute with the
corresponding simultaneous permutation.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open scoped BigOperators

variable {n : ℕ}

/-- Rename each dense coordinate using its index in the old order. -/
def permVec {V : Type} (e : Equiv.Perm (Fin n)) (a : Vec V n) : Vec V n := a ∘ e

def permMat {V : Type} (e : Equiv.Perm (Fin n)) (a : Mat V n) : Mat V n :=
  fun i j => a (e i) (e j)

def permFrame {V : Type} (e : Equiv.Perm (Fin n)) (s : Frame V n) : Frame V n :=
  (permVec e s.1,permMat e s.2)

-- Sketch: Finite sums are unchanged by bijective renaming.
theorem dot_perm (e : Equiv.Perm (Fin n)) (a b : Vec ℝ n) :
    ∑ i, permVec e a i * permVec e b i = ∑ i, a i*b i :=
  Equiv.sum_comp e (fun i => a i*b i)

-- Sketch: Permuting each matrix column is the same reindexing of
-- the dot product, and its row index is also renamed.
theorem matVec_perm (e : Equiv.Perm (Fin n)) (P : Mat ℝ n) (a : Vec ℝ n) :
    matVec (permMat e P) (permVec e a) = permVec e (matVec P a) := by
  funext i
  exact Equiv.sum_comp e (fun j => P (e i) j*a j)

-- Sketch: Both maxima are nonnegative, and each is either zero
-- or an actual coordinate magnitude bounded by the other's maximum.
theorem maxAbs_perm (e : Equiv.Perm (Fin n)) (a : Vec ℝ n) :
    maxAbs (permVec e a) = maxAbs a := by
  obtain ⟨ha,hb,hc⟩ := maxAbs_spec a
  obtain ⟨hd,he,hf⟩ := maxAbs_spec (permVec e a)
  apply le_antisymm
  · rcases hf with hz | ⟨i,hi⟩
    · rw [hz]; exact ha
    · rw [hi]; exact hb (e i)
  · rcases hc with hz | ⟨i,hi⟩
    · rw [hz]; exact hd
    · rw [hi]
      simpa [permVec] using he (e.symm i)

-- Sketch: Max normalization uses the same denominator in either order.
theorem normalizeM_perm (e : Equiv.Perm (Fin n)) (a : Vec ℝ n) :
    evalExact (normalizeM (permVec e a)) = permVec e (evalExact (normalizeM a)) := by
  rw [normalizeM_eval,normalizeM_eval,maxAbs_perm]
  rfl

-- Sketch: The matrix-vector product is renamed and the scalar
-- cut mass stays fixed, so pointwise center and shape corrections
-- commute with the permutation for any supplied scalar root.
theorem cutWithRoot_perm (e : Equiv.Perm (Fin n)) (s : Frame ℝ n) (a : Vec ℝ n) (z : ℝ) :
    cutWithRoot (permFrame e s) (permVec e a) z = permFrame e (cutWithRoot s a z) := by
  unfold cutWithRoot
  dsimp only [permFrame]
  rw [matVec_perm,dot_perm]
  rfl

-- Sketch: The finite root receives the same scalar mass. Its
-- output is therefore unchanged; the subsequent matrix scale is
-- entrywise and independent of the selected index order.
theorem roundedCutM_perm (e : Equiv.Perm (Fin n)) (M : ℕ) (s : Frame ℝ n) (a : Vec ℝ n) :
    evalExact (roundedCutM M (permFrame e s) (permVec e a)) =
      permFrame e (evalExact (roundedCutM M s a)) := by
  unfold roundedCutM
  simp only [evalExact_bind,normalizeM_perm,cutM_root_eval]
  have hmass : (∑ i, permVec e (evalExact (normalizeM a)) i *
      matVec (permFrame e s).2 (permVec e (evalExact (normalizeM a))) i) =
      ∑ i, evalExact (normalizeM a) i * matVec s.2 (evalExact (normalizeM a)) i := by
    change (∑ i, _ * matVec (permMat e s.2) _ i) = _
    rw [matVec_perm,dot_perm]
  rw [hmass,cutWithRoot_perm,inflateM_eval,inflateM_eval]
  rfl

end BlockFlow.Ipm.Nonlinear.Cache
