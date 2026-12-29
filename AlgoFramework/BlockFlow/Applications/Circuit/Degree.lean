import BlockFlow.Applications.Circuit.Basic

/-! # Formal-degree envelope

Every source has degree one, addition takes the maximum, and
multiplication and division add degrees. Therefore adding one
topological vertex can at most double the maximum degree seen
so far, even when both operands share the same predecessor.
-/
namespace BlockFlow.Applications.Circuit

variable {J n : ℕ}

namespace Gate

-- Sketch: A vertex uses at most two previous formal degrees.
theorem degree_bounds (g : Gate J n) (v : Vector ℕ n) {B : ℕ} (hB : 1 ≤ B)
    (hv : ∀ i : Fin n, 1 ≤ v[i.val] ∧ v[i.val] ≤ B) :
    1 ≤ g.degree v ∧ g.degree v ≤ 2*B := by
  cases g with
  | input j => change 1 ≤ 1 ∧ 1 ≤ 2*B; omega
  | constant a ha => change 1 ≤ 1 ∧ 1 ≤ 2*B; omega
  | add i j =>
    exact ⟨(hv i).1.trans (le_max_left _ _),(max_le (hv i).2 (hv j).2).trans (by omega)⟩
  | mul i j =>
    have hi := hv i
    have hj := hv j
    change 1 ≤ v[i.val]+v[j.val] ∧ v[i.val]+v[j.val] ≤ 2*B
    omega
  | div i j =>
    have hi := hv i
    have hj := hv j
    change 1 ≤ v[i.val]+v[j.val] ∧ v[i.val]+v[j.val] ≤ 2*B
    omega

end Gate

namespace DAG

-- Sketch: The previous entries retain their values, while the
-- appended entry fits twice the previous maximum power bound.
theorem degree_bounds (d : DAG J n) (i : Fin n) :
    1 ≤ d.degrees[i.val] ∧ d.degrees[i.val] ≤ 2^n := by
  induction d with
  | empty => exact Fin.elim0 i
  | @snoc n earlier gate ih =>
    have hg := gate.degree_bounds earlier.degrees (B := 2^n) Nat.one_le_two_pow ih
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last,degrees_last]
      refine ⟨hg.1,?_⟩
      rw [pow_succ,Nat.mul_comm]
      exact hg.2
    | cast i =>
      simp only [Fin.val_castSucc,degrees_prior]
      exact ⟨(ih i).1,(ih i).2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

end DAG

theorem formalDegree_pos (c : Circuit J) : 1 ≤ c.formalDegree :=
  (c.dag.degree_bounds c.out).1

theorem formalDegree_le (c : Circuit J) : c.formalDegree ≤ 2^c.size :=
  (c.dag.degree_bounds c.out).2

end BlockFlow.Applications.Circuit
