import BlockFlow.Applications.Circuit.Flow
import BlockFlow.Applications.Circuit.Curvature

/-! # Uniform curvature for the circuit problem (§8)

The maximum degree includes a floor of one, including when the
block index set is empty. The common parameter twice this degree
is sufficient for every block of the actual circuit instance.
-/
namespace BlockFlow.Applications.Circuit

open Gen.Curvature

variable {n m J K : ℕ} {P : Partition m J K}
  (C : ∀ B, BlockCost P.block B)

def maxDegree : ℕ := max 1 (Finset.univ.sup fun B => (C B).circuit.formalDegree)

def maxSize : ℕ := Finset.univ.sup fun B => (C B).circuit.size

theorem maxDegree_pos : 1 ≤ maxDegree C := le_max_left _ _

theorem degree_le_max (B : Fin K) : (C B).circuit.formalDegree ≤ maxDegree C :=
  (Finset.le_sup (f := fun B => (C B).circuit.formalDegree) (Finset.mem_univ B)).trans
    (le_max_right _ _)

theorem size_le_max (B : Fin K) : (C B).circuit.size ≤ maxSize C :=
  Finset.le_sup (f := fun B => (C B).circuit.size) (Finset.mem_univ B)

theorem maxDegree_le_pow : maxDegree C ≤ 2 ^ maxSize C := by
  unfold maxDegree
  refine max_le (Nat.one_le_two_pow) (Finset.sup_le fun B _ => ?_)
  exact (C B).circuit.formalDegree_le.trans
    (Nat.pow_le_pow_right (by decide) (size_le_max C B))

-- Sketch: Each individual circuit curvature parameter is
-- dominated by twice the maximum degree. Nonnegative costs
-- permit increasing the relative second-derivative coefficient.
theorem smooth (N : Network n m) :
    (problem P N C).SmoothCosts (2 * (maxDegree C : ℝ)) := by
  have hd : (1 : ℝ) ≤ maxDegree C := by exact_mod_cast maxDegree_pos C
  refine ⟨by linarith,fun B => ?_⟩
  change CurvatureBound (2 * (maxDegree C : ℝ)) (C B).circuit.cost
  have hle : (2 : ℝ) * (C B).circuit.formalDegree ≤ 2 * (maxDegree C : ℝ) := by
    have hdB : ((C B).circuit.formalDegree : ℝ) ≤ maxDegree C := by
      exact_mod_cast degree_le_max C B
    linarith
  exact (C B).curvature.mono hle

end BlockFlow.Applications.Circuit
