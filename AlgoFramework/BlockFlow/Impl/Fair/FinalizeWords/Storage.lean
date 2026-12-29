import BlockFlow.Impl.Fair.FinalizeWords.BalancePass
import BlockFlow.Impl.Fair.FinalizeWords.Params
import BlockFlow.Impl.Fair.CorrectionWords.Full

/-! # Ownership transfer into the geometric correction machine

The retained mask for the final cut stays with the caller.
The contraction receives fresh zero arrays for its own mask
and prefix total. The only flow column retained across the
correction is the original one needed in the final rescaling.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.RationalWords MachineKit.Control WeightLoop

abbrev Config := Params.Input × Nat × Nat × Nat
abbrev Side := Config × ProgressWords.Tables × CorrectionWords.Leaf.Order × Column
abbrev Input := BalancePass.Input × Side
abbrev Balanced := Balance.Output × Side
abbrev Stage := Params.Output × Balanced
abbrev Buffer := (Stage × List Nat) × Column
abbrev Held := Field × Column
abbrev Ready := CorrectionWords.Full.Input × Held

def balance (x : Input) : Balanced := (BalancePass.output x.1,x.2)
def request (z : Balanced) : Params.Input := z.2.1.1
def stage (z : Balanced) : Stage := (Params.output (request z),z)
def vertices (z : Stage) := EndpointPack.vertexCount z.2.1.1
def edges (z : Stage) := EndpointPack.edgeCount z.2.1.1

def fill (z : Stage) : Buffer :=
  ((z,List.replicate (vertices z) 0),List.replicate (edges z) zero)

def transfer (x : Buffer) : Ready :=
  let z := x.1.1
  let g := z.2.1.1
  let s := z.2.2
  let c := s.1
  let h : CorrectionWords.Header := (z.1.2,c.2.1,c.1.1,g.1,c.2.2.1)
  let a : CorrectionWords.Input :=
    ((((x.1.2,EndpointPack.edges g),s.2.1),z.2.1.2.2),s.2.2.2,h,z.1.1,x.2)
  (((a,c.2.2.2,0),s.2.2.1),(c.1.1,c.1.2.1),EndpointPack.values g)

def ready (x : Input) := transfer (fill (stage (balance x)))

def balancePlan : Algorithm balance :=
  (⟨BalancePass.plan.kernel,BalancePass.work,BalancePass.solves⟩ :
    Algorithm BalancePass.output).first Side
def paramsPlan : Algorithm stage := (Params.plan.first Balanced).prepare (fun x => (request x,x))
def bufferPlan : Algorithm fill :=
  (Algorithm.appendRowsNat vertices (fun _ => 0)).thenDo
    (Algorithm.appendRows (fun x : Stage × List Nat => edges x.1) (fun _ => zero))

def prepare : Algorithm ready :=
  ((balancePlan.thenDo paramsPlan).thenDo bufferPlan).map transfer

def prepPrice (x : Input) :=
  let z := stage (balance x)
  let m := edges z
  BalancePass.work x.1+(1+Params.work x.2.1.1)+(vertices z+1+(m+1+(2*m+3)))+1

theorem prepares : prepare.kernel.Solves (fun x y => y = ready x) prepPrice := prepare.correct

end BlockFlow.Impl.Fair.FinalizeWords
