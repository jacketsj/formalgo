import Engine.NativeRealFold

/-! Native real division, a runtime input dimension, and a genuine
right-to-left traversal of indexed real rows. -/
namespace NativeRealFoldTest
open Engine.NativeReal Formalgo

private noncomputable def e : Expr :=
  .app .sub
    (.app .div (.app .mul (.slot 2) (.slot 3))
      (.app .add (.lit 1) (.app .mul (.slot 1) (.app .mul (.slot 2) (.slot 3)))))
    (.slot 0)

private noncomputable def layout := FoldLayout.forExpr 2 1 e

noncomputable def source (x : layout.Input) : ℝ :=
  x.order.foldr (fun i s =>
    let p := x.rows i ⟨0, by decide⟩ * x.rows i ⟨1, by decide⟩
    p / (1 + x.parameters ⟨0, by decide⟩ * p) - s) x.initial

theorem evaluate_source (x : layout.Input) : layout.evaluate e x = source x := rfl

theorem realMachine :
    letI := layout.coding
    RealRAM.withDivision.semantics.SolvableWithin
      ⟨fun x r => r = source x⟩ (fun x => x.order.length * (5 + 2 * 2 + e.work + 1) + 3) := by
  exact layout.solvable e (by decide) (Nat.le_refl _) _ evaluate_source

noncomputable def empty : layout.Input :=
  ⟨0, Fin.elim0, [], fun _ => 7, 17, []⟩

noncomputable def forward : layout.Input :=
  ⟨2, fun i j => if j.val = 0 then if i.val = 0 then 4 else 1 else 1,
    [0, 1], fun _ => 0, 0, [11, 13, 17]⟩

noncomputable def backward : layout.Input :=
  ⟨2, forward.rows, [1, 0], forward.parameters, forward.initial, []⟩

example : source empty = 17 := rfl
example : source forward = 3 := by
  change (4 : ℝ) * 1 / (1 + 0 * (4 * 1)) - (1 * 1 / (1 + 0 * (1 * 1)) - 0) = 3
  norm_num
example : source backward = -3 := by
  change (1 : ℝ) * 1 / (1 + 0 * (1 * 1)) - (4 * 1 / (1 + 0 * (4 * 1)) - 0) = -3
  norm_num

#print axioms realMachine
end NativeRealFoldTest
