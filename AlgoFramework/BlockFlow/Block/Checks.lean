import BlockFlow.Block.Statement
import BlockFlow.Block.CorrectedExit
import BlockFlow.Applications.EdgeCosts
import BlockFlow.Applications.Scaling.Relative
import BlockFlow.Applications.Circuit.Flow
import BlockFlow.Ipm.Nonlinear.StagePrecision
import BlockFlow.Ipm.Nonlinear.PrecisionBudget
import BlockFlow.Rbcd.Ellipsoid.Count
import BlockFlow.Rbcd.Ellipsoid.Separation

/-! # Block-convex flow integration checks

Parallel arcs with shifted capacities contribute to two overlapping
squares. A second example checks circuit safety and a shared operand.
-/
namespace BlockFlow.BlockTests
open Applications

private def net : Network 2 2 where
  graph := ⟨fun _ => 0, fun _ => 1⟩
  lower := fun _ => 1
  upper := fun _ => 5
  demand := ![-6,6]
  nonneg := fun _ => zero_le_one
  room := fun _ => by norm_num

private def groups : Partition 2 2 1 :=
  ⟨id, Function.surjective_id, fun _ => 1, fun _ => one_pos, fun _ => 0⟩

private def mix : Weights groups 2 where
  row _ i j := if i = 0 ∨ j = 0 then 1 else 0
  nonneg := by intros; split <;> norm_num
  support := by intro B i j h; exact (h (Subsingleton.elim _ _)).elim

-- Sketch: Each group reads one shifted arc. The first row uses both,
-- the second only the first arc.
theorem coupled (f : Fin 2 → ℝ) :
    (mix.problem net 2).objective f = (f 0 + f 1 - 2)^2 + (f 0 - 1)^2 := by
  rw [Weights.objective]
  have load (j : Fin 2) : groups.load net f j = f j - 1 := singleton_load net f j
  simp only [Weights.energy, load]
  simp [mix, Fin.sum_univ_two]
  ring

private theorem interior : net.Interior (fun _ => 3) := by
  constructor
  · intro e
    norm_num [net]
  · intro v
    fin_cases v <;> norm_num [net, Digraph.inflow, Fin.sum_univ_two]

-- Sketch: Use the actual strict start, with a boundary competitor (1,5).
theorem boundary_competitor (δ : ℝ) (hd : 0 < δ) :
    ∃ f, net.Feasible f ∧ (f 0 + f 1 - 2)^2 + (f 0 - 1)^2 ≤ 16 + δ := by
  have hb : net.Feasible ![1,5] := by
    constructor
    · intro e
      fin_cases e <;> norm_num [net]
    · intro v
      fin_cases v <;> norm_num [net, Digraph.inflow, Fin.sum_univ_two]
  obtain ⟨f,_,_,hf,h⟩ := mix.exists_solution net (by decide : 1 ≤ 2) interior
    (le_refl 0) zero_le_one hd
  refine ⟨f,hf,?_⟩
  have hs := h _ hb
  rw [← mix.objective, ← mix.objective, coupled, coupled] at hs
  norm_num at hs
  exact hs

/-- One shared vertex is used twice as the operands of the last gate. -/
private def ratio (a : ℝ) (ha : 0 ≤ a) : Circuit 1 :=
  ⟨2, .snoc (.snoc .empty (.constant a ha)) (.div 0 0), 1⟩

example : (ratio 1 zero_le_one).SafeAtZero := by
  unfold Circuit.SafeAtZero ratio
  norm_num [Circuit.DAG.Defined, Circuit.Gate.Defined, Circuit.DAG.values, Circuit.Gate.eval]

example : ¬ (ratio 0 le_rfl).SafeAtZero := by
  unfold Circuit.SafeAtZero ratio
  norm_num [Circuit.DAG.Defined, Circuit.Gate.Defined, Circuit.DAG.values, Circuit.Gate.eval]

example : (ratio 1 zero_le_one).formalDegree = 2 := by rfl

#print axioms blockFlowCertificate
#print axioms blockFlowStrongDuality
#print axioms BlockInstance.corrected_exit
#print axioms Circuit.exists_solution
#print axioms Rbcd.Ellipsoid.cut_bound
#print axioms boundary_competitor

end BlockFlow.BlockTests
