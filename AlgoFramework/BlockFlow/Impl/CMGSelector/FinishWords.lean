import BlockFlow.Impl.CMGSelector.PrefixWords
import BlockFlow.Impl.CMGSelector.ParameterWords
import BlockFlow.Impl.CMGSelector.ThresholdAssemble

/-! # Physical selector branch and cut materialization

Zero energy uses the same active order as the source. For
positive energy, a constant-size parameter tape supplies the
threshold circuit and the retained reverse gather. Each branch
returns two allocated cut cursors, the original selector
inputs, and the composite guarded success flag.
-/

namespace BlockFlow.Impl.CMGSelector.FinishWords

open Engine Engine.Library Engine.RationalWords MachineKit.Control
open PrefixWords (Input State)

abbrev ParamSaved := Input × Nat × Words
abbrev ParamOut := Registers.Input × ParamSaved
abbrev ThresholdFrame := ThresholdWords.Input × Nat × Words
abbrev ThresholdOut := ThresholdWords.Output × Nat × Words
abbrev AssembleSaved := MomentWords.Param × Nat
abbrev AssembleOut := ThresholdAssemble.Output × AssembleSaved
abbrev Output := Input × ThresholdAssemble.Cursors

def parameterPrepare (z : State) : ParameterWords.Input × ParamSaved :=
  ((z.1.1,z.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2),z.1,z.2.1,z.2.2.2.1)

def parameter (z : State) : ParamOut :=
  let x := parameterPrepare z
  (ParameterWords.output x.1,x.2)

def parameterPlan : Algorithm parameter :=
  (ParameterWords.plan.first ParamSaved).prepare parameterPrepare

def thresholdPrepare (z : ParamOut) : ThresholdFrame :=
  let a := ParameterWords.params z.1
  let x := z.2.1
  ((x.1,(x.2.1.1,x.2.1.2,z.2.2.2,a.2.2.1,a.2.2.2.1,a.2.1),x.2.2),min z.2.2.1 a.1,a.2.2.2.2)

def threshold (z : ParamOut) : ThresholdOut :=
  let x := thresholdPrepare z
  (ThresholdWords.build x.1,x.2)

def thresholdPlan : Algorithm threshold :=
  (ThresholdWords.plan.first (Nat × Words)).prepare thresholdPrepare

def assemblePrepare (z : ThresholdOut) : ThresholdAssemble.Input × AssembleSaved :=
  let x := z.1.1.1
  ((x.1,x.2.2.1,x.2.2.2,z.1.2.2,z.2.2),(x.2.1.1,x.2.1.2.1),z.2.1)

def assembleFinish (z : AssembleOut) : Output :=
  let x := z.1.1.1.1
  let c := z.1.2
  ((x.1,z.2.1,x.2.1,x.2.2.1),min z.2.2 c.1,c.2)

def assembled (z : ThresholdOut) : Output :=
  let a := assemblePrepare z
  assembleFinish (ThresholdAssemble.output a.1,a.2)

def assemblePlan : Algorithm assembled :=
  ((ThresholdAssemble.plan.first AssembleSaved).prepare assemblePrepare).map assembleFinish

def positive (z : State) : Output := assembled (threshold (parameter z))
def positivePlan : Algorithm positive := (parameterPlan.thenDo thresholdPlan).thenDo assemblePlan

def zeroCut (z : State) : Output :=
  (z.1,z.2.1,(0,[]),z.1.2.2.1,(List.range z.1.2.2.1).map (Coordinates.read z.1.2.2.2))

def zeroPlan : Algorithm zeroCut :=
  ((Algorithm.fillRows (fun z : State => z.1.2.2.1) (fun z i => Coordinates.read z.1.2.2.2 i)).thenDo
    (Algorithm.appendRowsNat (fun _ => 0) (fun _ => 0))).map
    (fun z => (z.1.1.1,z.1.1.2.1,(0,z.2),z.1.1.1.2.2.1,z.1.2))

def zeroEnergy (z : State) : Prop := ThresholdWords.wordLe z.2.2.2.2.1 RationalWords.zero
instance (z : State) : Decidable (zeroEnergy z) := by unfold zeroEnergy; infer_instance

def output (z : State) : Output := if zeroEnergy z then zeroCut z else positive z

def plan : Algorithm output := Algorithm.branch zeroEnergy zeroPlan positivePlan

def work (z : State) : Nat := ParameterWords.work (parameterPrepare z).1+
  ThresholdWords.work (z.1.1,(z.1.2.1.1,z.1.2.1.2,zero,zero,zero,0),z.1.2.2)+
  z.1.2.2.1*(Guard.work (z.1.1,0,zero,zero)+11)+20

-- Sketch: Positive energy uses the fixed parameter tape and
-- one active threshold circuit per header, then a guarded
-- near-mass sum and a reverse cut gather. The zero branch
-- copies only the actual active list to preserve its order.
theorem plan_cost (z : State) : plan.cost z ≤ work z := by
  have hp := Registers.Fixed.program_cost ParameterWords.cap 5 11 ParameterWords.instruction
    ParameterWords.reg (parameterPrepare z).1
  have ht : ThresholdWords.plan.cost (thresholdPrepare (parameter z)).1 ≤
      ThresholdWords.work (z.1.1,(z.1.2.1.1,z.1.2.1.2,zero,zero,zero,0),z.1.2.2) := by
    change (RegisterBatch.buildPlan 2 8 ThresholdWords.field ThresholdWords.observe ThresholdWords.instruction).cost _ ≤ _
    unfold RegisterBatch.buildPlan
    change 2+1+(2*2+3)+(8+1)+(z.1.2.2.1+1)+1+
      RegisterBatch.work 2 8 (RegisterBatch.allocated 2 8 ThresholdWords.instruction (thresholdPrepare (parameter z)).1) ≤ _
    unfold ThresholdWords.work RegisterBatch.buildWork RegisterBatch.work RegisterBatch.allocated
    dsimp only
    rw [show (thresholdPrepare (parameter z)).1.2.2.1 = z.1.2.2.1 from rfl,
      show (thresholdPrepare (parameter z)).1.1 = z.1.1 from rfl]
    omega
  have ha := ThresholdAssemble.plan_cost (assemblePrepare (threshold (parameter z))).1
  change ThresholdAssemble.plan.cost (assemblePrepare (threshold (parameter z))).1 ≤
      z.1.2.2.1*(Guard.work (z.1.1,0,zero,zero)+8)+14 at ha
  have hpos : positivePlan.cost z ≤ work z-1 := by
    change (1+ParameterWords.plan.cost (parameterPrepare z).1)+
      (1+ThresholdWords.plan.cost (thresholdPrepare (parameter z)).1)+
      (1+ThresholdAssemble.plan.cost (assemblePrepare (threshold (parameter z))).1+1) ≤ _
    change ParameterWords.plan.cost (parameterPrepare z).1 ≤ ParameterWords.work (parameterPrepare z).1 at hp
    unfold work
    have hk : 0 < ParameterWords.work (parameterPrepare z).1 := by unfold ParameterWords.work Registers.Fixed.charge; omega
    have hm := Nat.mul_le_mul_left z.1.2.2.1 (show Guard.work (z.1.1,0,zero,zero)+8 ≤ Guard.work (z.1.1,0,zero,zero)+11 by omega)
    omega
  have hz : zeroPlan.cost z ≤ work z-1 := by
    change z.1.2.2.1+1+(2*z.1.2.2.1+3)+(0+1)+1 ≤ _
    unfold work
    have hg := Nat.mul_le_mul_left z.1.2.2.1 (show 3 ≤ Guard.work (z.1.1,0,zero,zero)+11 by omega)
    omega
  change 1+max (zeroPlan.cost z) (positivePlan.cost z) ≤ _
  have hw : 0 < work z := by unfold work; omega
  omega

theorem solves : plan.kernel.Solves (fun z y => y = output z) work := plan.correct.bound plan_cost

end BlockFlow.Impl.CMGSelector.FinishWords
