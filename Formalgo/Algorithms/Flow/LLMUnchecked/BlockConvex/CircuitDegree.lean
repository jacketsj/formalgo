import BlockFlow.Applications.Circuit.DegreeBound

set_option linter.all false

/-! # Uniform degree bound for all circuit gates

Finite evaluation processes every stored vertex, including unused
vertices. The maximum over all such degrees therefore supplies a
common precision parameter for the evaluator. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow.Applications BlockFlow.Applications.Circuit

variable {m J K : ℕ} {P : Partition m J K}
  (C : ∀ B, BlockCost P.block B)

/-- Maximum formal degree of every stored gate, with a floor of one. -/
def maxGateDegree : ℕ :=
  max 1 (Finset.univ.sup fun B : Fin K =>
    (Finset.univ : Finset (Fin (C B).circuit.size)).sup
      fun i => (C B).circuit.dag.degrees[i.val])

theorem maxGateDegree_pos : 1 ≤ maxGateDegree C := le_max_left _ _

-- Sketch: Each gate contributes to the maximum for its block and
-- each block contributes to the maximum for the family.
theorem gateDegree_le_max (B : Fin K) (i : Fin (C B).circuit.size) :
    (C B).circuit.dag.degrees[i.val] ≤ maxGateDegree C :=
  (Finset.le_sup (f := fun i : Fin (C B).circuit.size =>
    (C B).circuit.dag.degrees[i.val]) (Finset.mem_univ i)).trans
    ((Finset.le_sup (f := fun B : Fin K =>
      (Finset.univ : Finset (Fin (C B).circuit.size)).sup
        fun i => (C B).circuit.dag.degrees[i.val]) (Finset.mem_univ B)).trans
      (le_max_right _ _))

-- Sketch: The output vertex is one of the stored gates.
theorem maxDegree_le_maxGateDegree : maxDegree C ≤ maxGateDegree C := by
  unfold maxDegree
  exact max_le (maxGateDegree_pos C)
    (Finset.sup_le fun B _ => gateDegree_le_max C B (C B).circuit.out)

-- Sketch: Each gate degree is at most two to the power of its
-- circuit size, which is bounded by the family's maximum size.
theorem maxGateDegree_le_pow : maxGateDegree C ≤ 2 ^ maxSize C := by
  unfold maxGateDegree
  refine max_le Nat.one_le_two_pow (Finset.sup_le fun B _ => ?_)
  exact Finset.sup_le fun i _ =>
    ((C B).circuit.dag.degree_bounds i).2.trans
      (Nat.pow_le_pow_right (by decide) (size_le_max C B))

/-- The finite evaluator needs a bound on every stored vertex. A
separate comparison with the output degree lets the same evaluator
also serve circuits whose unused gates were removed in preprocessing. -/
theorem circuitEvaluationBounds (N : ℕ) (hN : maxSize C ≤ N)
    (hgate : maxGateDegree C ≤ maxDegree C) (B : Fin K) :
    let R := max N (maxDegree C)
    1 ≤ R ∧ (C B).circuit.size ≤ R ∧
      ∀ i : Fin (C B).circuit.size, (C B).circuit.dag.degrees[i.val] ≤ R :=
  ⟨(maxDegree_pos C).trans (le_max_right _ _),
    (size_le_max C B).trans (hN.trans (le_max_left _ _)),
    fun i => (gateDegree_le_max C B i).trans (hgate.trans (le_max_right _ _))⟩

end Formalgo.Algorithms.BlockConvexFlow
