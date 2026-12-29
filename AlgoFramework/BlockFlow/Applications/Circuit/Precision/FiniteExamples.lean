import BlockFlow.Applications.Circuit.Precision.FiniteService

/-! End-to-end scalar regressions on actual finite words. The
reciprocal example checks a negative derivative, including the
complementary split, signed transfer and three-step rescaling.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

#machine_check shareCompiled
#machine_check gridFloatCompiled
#machine_check rescaleCompiled

private def square : Circuit 1 :=
  ⟨2,.snoc (.snoc .empty (.input 0)) (.mul 0 0),1⟩

private def reciprocal : Circuit 1 :=
  ⟨4,.snoc (.snoc (.snoc (.snoc .empty (.constant 1 (by norm_num))) (.input 0))
    (.add 0 1)) (.div 0 2),3⟩

private def input : Fin 1 → Words := fun _ => ((1,0),12)
private def literal : ℝ → Words := fun _ => ((0,0),8)

-- x=3, x²=9, derivative 2x=6.
example : (finiteService 3 square literal input).cost = ((3,0),9) := by decide
example : (finiteService 3 square literal input).gradient[0] = (0,((2,0),12)) := by decide

-- x=3, 1/(1+x)=1/4, derivative -1/16.
example : (finiteService 3 reciprocal literal input).cost = ((0,2),8) := by decide
example : (finiteService 3 reciprocal literal input).gradient[0] = (1,((0,4),8)) := by decide

end BlockFlow.Applications.Circuit.Precision.FloatWords
