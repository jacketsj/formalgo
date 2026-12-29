import BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Examples

/-! # Packed vector transaction regressions
The fixtures supply local answer words and actual sparse row
records. Each regression computes the entire packed emission and
scatter, including the aggregate correction, caches, norm and heap.
The heap uses the complete padded shape with unused index zero. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionExamples
open Engine Engine.FixedGrid Engine.FixedGrid.Storage

set_option synthInstance.maxSize 4096

private def coupledOld : Mutable :=
  (([(0,0),(0,0)],[((64,0),((0,0),2097152)),((1025,0),((0,0),0))],1089),
    [0,1704140800,1704140800,0,1061888000,642252800,0,0,642252800,419635200,419430400,222822400,0,0,0,0])

private def coupledCols : List Incident.Column :=
  [(0,1024,[(0,1,(512,0)),(1,0,(0,512))]),(1,0,[(1,0,(0,0))])]

private def coupled : TransactionWords.Input :=
  (((64,(1,0),[((0,0),1024),((0,0),0)]),1024,coupledOld,[(0,512),(1024,0)],
    [(1,0,(0,0)),(0,1,(0,0))],IncidentWords.tableOf coupledCols),(2,1,3,8),0)

-- Reverse member order, positive and negative primal writes, and a
-- positive dot increment. The rounded-zero second incidence is
-- retained in the output and its price is rounded from 1025 to 1024.
theorem coupled_emits : (TransactionWords.updateInput coupled).2.2.2.1 =
    ([(0,(63,0),((786432,0),3670016),956620800,222617600),
      (1,(1024,0),((0,0),0),419430400,0)],734003200) := by decide

theorem coupled_transaction : (TransactionWords.output coupled).1 =
    (([(1024,0),(0,512)],[((63,0),((786432,0),3670016)),((1024,0),((0,0),0))],2623),
      [0,2332672000,2332672000,0,1376051200,956620800,0,0,956620800,419430400,734003200,222617600,0,0,0,0]) := by decide

private def singletonOld : Mutable :=
  (([(0,0)],[((0,7),((0,0),1048576))],7),
    [0,841728000,630579200,211148800,420864000,209715200,211148800,0])

private def singleton : TransactionWords.Input :=
  (((64,(1,0),[((0,0),1024)]),1024,singletonOld,[(0,1024)],
    [(0,0,(0,0))],IncidentWords.tableOf [(0,1024,[(0,0,(1024,0))])]),(1,1,2,4),0)

-- A negative dot increment and a genuine two-unit price correction.
theorem singleton_transaction : (TransactionWords.output singleton).1 =
    (([(0,1024)],[((0,5),((0,1048576),2097152))],1029),
      [0,1260339200,1049600000,210739200,630169600,419430400,210739200,0]) := by decide

private def emptyOld : Mutable :=
  (([],[((2,0),((0,0),0))],2),[0,16000,16000,0,16000,0,0,0])

private def empty : TransactionWords.Input :=
  (((64,(1,0),[((0,0),0)]),8,emptyOld,[],[],IncidentWords.tableOf []),(1,1,2,4),0)

-- An empty block has no member or incident column writes. Its zero
-- block base leaves the existing heap and state unchanged.
theorem empty_transaction : (TransactionWords.output empty).1=emptyOld := by decide

-- Each fixture has the full padded heap and space for all price,
-- block and conditional-column leaves.
private def shapeOK (x : TransactionWords.Input) : Prop :=
  x.2.1.2.2.2=2^x.2.1.2.2.1 ∧ x.2.1.1+x.2.1.2.1+x.2.1.1≤x.2.1.2.2.2 ∧
    x.1.2.2.1.2.length=2*x.2.1.2.2.2

example : shapeOK coupled ∧ shapeOK singleton ∧ shapeOK empty := by unfold shapeOK; decide

-- The three starting heaps also satisfy the exact recursive mass
-- invariant with their displayed leaf weights.
example : NaturalMassTree.Valid coupledOld.2
    (fun j => Storage.read [642252800,419635200,419430400,222822400,0,0,0,0] j) 3 1 0 := by
  simp only [NaturalMassTree.Valid]
  decide

example : NaturalMassTree.Valid singletonOld.2
    (fun j => Storage.read [420864000,209715200,211148800,0] j) 2 1 0 := by
  simp only [NaturalMassTree.Valid]
  decide

example : NaturalMassTree.Valid emptyOld.2
    (fun j => Storage.read [16000,0,0,0] j) 2 1 0 := by
  simp only [NaturalMassTree.Valid]
  decide

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionExamples
