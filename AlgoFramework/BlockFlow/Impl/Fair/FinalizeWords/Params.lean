import BlockFlow.Impl.Fair.FinalizeWords.Scalar

/-! # Compute the reserved fraction and correction rate once -/

namespace BlockFlow.Impl.Fair.FinalizeWords.Params
open Engine Engine.RationalWords MachineKit.Control

abbrev Input := Nat × Words × Words
abbrev Output := Words × Words

def prepare (x : Input) : Field × Field := ((x.1,x.2.2),x.1,x.2.1)
def store (x : Field × Field) : Output := (x.1.2,x.2.2)
def output (x : Input) := ((reserve (x.1,x.2.1)).2,(rate (x.1,x.2.2)).2)

def plan : Algorithm output :=
  ((((ratePlan.first Field).prepare prepare).map Prod.swap).thenDo
    (reservePlan.first Field)).map store

def work (x : Input) := 1+(fee x.1+fee x.1)+1+fee x.1+1
theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

instance : Growth work := by
  unfold work fee Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def reserveCode := compile_invariant_region(reserveTree)
noncomputable def rateCode := compile_invariant_region(rateTree)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer (Kernel.act prepare))
    (.retain rateCode rateTree Field)) (.infer (Kernel.act (@Prod.swap Field Field))))
      (.retain reserveCode reserveTree Field)) (.infer (Kernel.act store))

noncomputable def code := compile_invariant_region(tree)

end BlockFlow.Impl.Fair.FinalizeWords.Params
