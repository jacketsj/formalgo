import Engine.RationalArithmeticPlan
import Engine.RationalReductionWord

/-! Verified word RAM certificates for canonical rational arithmetic.
The retained reduction region is shared by addition, subtraction,
multiplication, total division and absolute value. All functions take
only finite natural words. -/

namespace Engine.RationalWords
open MachineKit.Control

instance : Growth binaryWork := by unfold binaryWork bits FixedGrid.magnitude; infer_instance
instance : Growth unaryWork := by unfold unaryWork bits FixedGrid.magnitude; infer_instance
attribute [charge_atom] binaryWork unaryWork

theorem addSolves : addPlan.kernel.Solves (fun x y => y = add x) binaryWork :=
  addPlan.correct.bound addPlan_cost
theorem subSolves : subPlan.kernel.Solves (fun x y => y = sub x) binaryWork :=
  subPlan.correct.bound subPlan_cost
theorem mulSolves : mulPlan.kernel.Solves (fun x y => y = mul x) binaryWork :=
  mulPlan.correct.bound mulPlan_cost
theorem divSolves : divPlan.kernel.Solves (fun x y => y = div x) binaryWork :=
  divPlan.correct.bound divPlan_cost
theorem absSolves : absPlan.kernel.Solves (fun x y => y = abs x) unaryWork :=
  absPlan.correct.bound absPlan_cost

noncomputable def addTree : InvariantProgram addPlan.kernel := .thenDo (.infer _) cachedReduceTree
noncomputable def subTree : InvariantProgram subPlan.kernel := .thenDo (.infer _) cachedReduceTree
noncomputable def mulTree : InvariantProgram mulPlan.kernel := .thenDo (.infer _) cachedReduceTree
noncomputable def divTree : InvariantProgram divPlan.kernel := .thenDo (.infer _) cachedReduceTree
noncomputable def absTree : InvariantProgram absPlan.kernel := .thenDo (.infer _) cachedReduceTree

noncomputable def addCode := compile_invariant_region(addTree)
noncomputable def subCode := compile_invariant_region(subTree)
noncomputable def mulCode := compile_invariant_region(mulTree)
noncomputable def divCode := compile_invariant_region(divTree)
noncomputable def absCode := compile_invariant_region(absTree)

noncomputable def cachedAddTree : InvariantProgram addPlan.kernel := .cached addCode addTree
noncomputable def cachedSubTree : InvariantProgram subPlan.kernel := .cached subCode subTree
noncomputable def cachedMulTree : InvariantProgram mulPlan.kernel := .cached mulCode mulTree
noncomputable def cachedDivTree : InvariantProgram divPlan.kernel := .cached divCode divTree
noncomputable def cachedAbsTree : InvariantProgram absPlan.kernel := .cached absCode absTree

build_word addCompiled from (Mobile.certificate addCode addSolves)
build_word subCompiled from (Mobile.certificate subCode subSolves)
build_word mulCompiled from (Mobile.certificate mulCode mulSolves)
build_word divCompiled from (Mobile.certificate divCode divSolves)
build_word absCompiled from (Mobile.certificate absCode absSolves)
build_word leCompiled from lePlan.correct

end Engine.RationalWords
