import BlockFlow.Applications.Circuit.Precision.Physical.ScalarRegions
import BlockFlow.Applications.Circuit.Precision.Physical.Layout

/-! The forward request contains only a fixed number of scalar
words. The table executor supplies its selected input and two
predecessor entries. Dispatch runs exactly one arithmetic region,
or copies a represented leaf.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open FloatWords Engine MachineKit.Control

abbrev GateReq := Nat × Nat × Words × Words × Words × Words
-- scale, tag, constant, input, left, right

def tag (q : GateReq) : Nat := q.2.1
def literalValue (q : GateReq) : Words := q.2.2.1
def inputValue (q : GateReq) : Words := q.2.2.2.1
def operands (q : GateReq) : Input := (q.1,q.2.2.2.2.1,q.2.2.2.2.2)

def gateEval (q : GateReq) : Words :=
  if tag q=0 then inputValue q else
  if tag q=1 then literalValue q else
  if tag q=2 then addWords (operands q) else
  if tag q=3 then mulWords (operands q) else
  if tag q=4 then divWords (operands q) else zeroWord

noncomputable def operandsRegion : VerifiedRegion operands := verified_action(operands)
noncomputable def inputRegion : VerifiedRegion inputValue := verified_action(inputValue)
noncomputable def literalRegion : VerifiedRegion literalValue := verified_action(literalValue)
noncomputable def zeroRegion : VerifiedRegion (fun _ : GateReq => zeroWord) :=
  verified_action(fun _ : GateReq => zeroWord)

noncomputable def testTag0 : CheckedProbe (fun q : GateReq => tag q=0) :=
  compile_checked_probe(fun q : GateReq => tag q=0)
noncomputable def testTag1 : CheckedProbe (fun q : GateReq => tag q=1) :=
  compile_checked_probe(fun q : GateReq => tag q=1)
noncomputable def testTag2 : CheckedProbe (fun q : GateReq => tag q=2) :=
  compile_checked_probe(fun q : GateReq => tag q=2)
noncomputable def testTag3 : CheckedProbe (fun q : GateReq => tag q=3) :=
  compile_checked_probe(fun q : GateReq => tag q=3)
noncomputable def testTag4 : CheckedProbe (fun q : GateReq => tag q=4) :=
  compile_checked_probe(fun q : GateReq => tag q=4)

noncomputable def gateRegion : VerifiedRegion gateEval :=
  VerifiedRegion.branch (fun q => tag q=0) testTag0 inputRegion
    (VerifiedRegion.branch (fun q => tag q=1) testTag1 literalRegion
      (VerifiedRegion.branch (fun q => tag q=2) testTag2 (operandsRegion.thenDo additionRegion)
        (VerifiedRegion.branch (fun q => tag q=3) testTag3 (operandsRegion.thenDo productRegion)
          (VerifiedRegion.branch (fun q => tag q=4) testTag4
            (operandsRegion.thenDo divisionRegion) zeroRegion))))

theorem gate_cost (b : Nat) (q : GateReq) (hS : q.1 = scale b)
    (ha : Valid b (operands q).2.1) (hc : Valid b (operands q).2.2) :
    gateRegion.plan.cost q ≤ 10*b+40 := by
  have hEq : operands q = (scale b,(operands q).2.1,(operands q).2.2) := by
    simp [operands,hS]
  have h2 := flat_add_bits b (operands q).2.1 (operands q).2.2 ha hc
  have h3 := mul_work_bits b (operands q).2.1 (operands q).2.2 ha hc
  have h4 := div_work_bits b (operands q).2.1 (operands q).2.2 ha
  rw [← hEq] at h2 h3 h4
  change 1+(if tag q=0 then 1 else 1+(if tag q=1 then 1 else
    1+(if tag q=2 then 1+flatAddWork (operands q) else
    1+(if tag q=3 then 1+mulWork (operands q) else
    1+(if tag q=4 then 1+divWork (operands q) else 1))))) ≤ _
  split_ifs <;> omega

end BlockFlow.Applications.Circuit.Precision.Physical
