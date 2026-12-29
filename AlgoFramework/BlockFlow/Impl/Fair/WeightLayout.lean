import BlockFlow.Impl.Fair.ResponseWord
import BlockFlow.Impl.Fair.UpdateWord

/-!
# Physical state of the multiplicative weights traversal

Use a retained forward and transpose incidence layout. The state
holds one signed pair per row and one running sum per edge. Each
round needs only the latest action, independent of the round count.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords

abbrev Column := List Words
abbrev Pairs := List (Nat × Words × Words)
abbrev Mask := Nat × List Nat
abbrev Layouts := ResponseWords.Static × PotentialWords.Transpose
abbrev Parameters := PotentialWords.Transpose × Words
abbrev Static := Layouts × Parameters × Column
abbrev Carry := Nat × Static × Mask × Column
abbrev State := Carry × Pairs

def cap (s : Static) : Nat := s.1.1.2.1
def rowCount (s : Static) : Nat := s.2.1.1.2.1

def advance (z : UpdateWords.Input × Carry) : State :=
  (z.2,(UpdateWords.output z.1).2.2)

def advancePlan : Algorithm advance :=
  (UpdateWords.plan.first Carry).map (fun z => (z.2,z.1.2.2))

end BlockFlow.Impl.Fair.WeightLoop
