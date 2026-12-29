import BlockFlow.Impl.BuildWords.BuilderFrame
import BlockFlow.Impl.BuildWords.CoefficientBatchWord
import Engine.RationalGuardWord

/-! Compute the single shared alpha*h denominator with a guarded
rational operation, then materialize the coefficient tape's literal
and indexed source fields. Each coordinate performs the same fixed
tape; its flags are retained for final acceptance. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

def oneWord : Words := ((1,0),1)
def natWord (n : Nat) : Words := ((n,0),1)
def denomInput (x : Input) : Guard.Input := (C x,3,alpha x,step x)

def flowFields (x : Input) (i : Nat) : CoefficientBatch.Row :=
  let e := edge x i
  (flow e,(vertex x (head e)).2,(vertex x (tail e)).2,yCap e,coeff e,
    yLoad (group x (groupOf e)),cFlow e,oneWord)
def slackFields (x : Input) (i : Nat) : CoefficientBatch.Row :=
  let e := edge x i
  (slack e,yCap e,zero,zero,zero,zero,cSlack e,oneWord)
def loadFields (x : Input) (i : Nat) : CoefficientBatch.Row :=
  let g := group x i
  (load g,yLoad g,zero,zero,tau x,w g,cLoad g,natWord (groupSize g))
def coefRow (x : Input) (i : Nat) : CoefficientBatch.Row :=
  if i < m x then flowFields x i
  else if i-m x < m x then slackFields x (i-m x)
  else loadFields x (i-m x-m x)

def denomStage (x : Input) : Input × Service.Reply := (x,Guard.run (denomInput x))
def denomPlan : Algorithm denomStage :=
  ((Guard.plan.first Input).prepare (fun x => (denomInput x,x))).map Prod.swap

abbrev Coefficients := Nat × List CoefficientTape.Result

def coefInput (z : Input × Service.Reply) : CoefficientBatch.Env :=
  (C z.1,z.2.2.1,N z.1,(List.range (N z.1)).map (coefRow z.1))
abbrev CoefSaved := Input × Nat
def coefPrepare : Algorithm (fun z => (coefInput z,z.1,z.2.1)) :=
  (Algorithm.fillRows (fun z : Input × Service.Reply => N z.1) (fun z i => coefRow z.1 i)).map
    (fun z => ((C z.1.1,z.1.2.2.1,N z.1.1,z.2),z.1.1,z.1.2.1))

def coefficientStage (x : Input) : Input × Coefficients :=
  (x,(denomStage x).2.1,(CoefficientBatch.build (coefInput (denomStage x))).2.2)
def coefficientPlan : Algorithm coefficientStage :=
  ((denomPlan.thenDo coefPrepare).thenDo (CoefficientBatch.plan.first CoefSaved)).map
    (fun z => (z.2.1,z.2.2,z.1.2.2))

def coefficientWork (x : Input) := Guard.work (denomInput x)+3*N x+8+
  CoefficientBatch.work (coefInput (denomStage x))

theorem coefficientPlan_cost (x : Input) : coefficientPlan.cost x≤coefficientWork x := by
  have hg := Guard.plan_cost (denomInput x)
  change ((1+Guard.plan.cost (denomInput x))+1)+
    ((N x+1+(2*N x+3))+1)+CoefficientBatch.plan.cost (coefInput (denomStage x))+1≤_
  have hc : CoefficientBatch.plan.cost (coefInput (denomStage x)) =
    CoefficientBatch.work (coefInput (denomStage x)) := rfl
  rw [hc]
  unfold coefficientWork
  omega

-- The frame and the retained coefficient batch have nested word layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def denomTree : InvariantProgram denomPlan.kernel :=
  .thenDo (.thenDo (.infer _) (Guard.cachedTree.first Input)) (.infer _)
noncomputable def coefficientTree : InvariantProgram coefficientPlan.kernel :=
  .thenDo (.thenDo (.thenDo denomTree (.infer _)) (CoefficientBatch.cachedTree.first CoefSaved)) (.infer _)

end BlockFlow.Impl.BuildWords.BuilderFrame
