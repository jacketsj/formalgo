import BlockFlow.Applications.Circuit.Precision.FloatAddLower
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Actual word RAM implementations of the three finite floating
arithmetic plans. Growth is proved on arbitrary raw inputs, so
machine compilation cannot assume normalized mantissas or rely
on an unbounded exponentiation in the addition preparation.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine Engine.Library MachineKit.Control

theorem mul_request_growth (x : Input) : (mulRequest x).1.1 ≤ x.2.1.2*x.2.2.2 := by
  unfold mulRequest
  dsimp only
  split
  · simp [zeroRequest]
  · split <;> exact le_rfl

theorem div_request_growth (x : Input) : (divRequest x).1.1 ≤ 2*x.1*x.2.1.2 := by
  unfold divRequest
  dsimp only
  split
  · simp [zeroRequest]
  · split
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact le_rfl

instance : Growth (fun x : Input => (mulRequest x).1.1) :=
  Growth.of_le (g := fun x : Input => x.2.1.2*x.2.2.2) mul_request_growth

instance : Growth (fun x : Input => (divRequest x).1.1) :=
  Growth.of_le (g := fun x : Input => 2*x.1*x.2.1.2) div_request_growth

instance : Growth mulWork := by unfold mulWork finishWork; infer_instance
instance : Growth divWork := by unfold divWork finishWork; infer_instance
instance : Growth flatAddWork := by unfold flatAddWork dividendCap; infer_instance

theorem mulSolves : mulPlan.kernel.Solves (fun x y => y = mulWords x) mulWork :=
  mulPlan.correct.bound mul_cost

theorem divSolves : divPlan.kernel.Solves (fun x y => y = divWords x) divWork :=
  divPlan.correct.bound div_cost

theorem addSolves : flatAddPlan.kernel.Solves (fun x y => y = addWords x) flatAddWork :=
  flatAddPlan.correct.bound flat_add_cost

build_word mulCompiled from mulSolves
build_word divCompiled from divSolves
build_word addCompiled from addSolves

end BlockFlow.Applications.Circuit.Precision.FloatWords
