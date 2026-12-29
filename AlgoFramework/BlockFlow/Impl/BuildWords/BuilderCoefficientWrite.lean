import BlockFlow.Impl.BuildWords.BuilderCoefficientActions
import MachineKit.Retain
import MachineKit.MobileRecode
import MachineKit.RowAccess
import Engine.RetainedFold

/-! Isolate the wide packed row write from the retained raw frame.
The local write receives only its one owned destination array,
index and already selected scalar record. The unchanged frame is
lifted using the checked mobile retaining operation. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev RowWrite := List CoefficientBatch.Row × Nat × CoefficientBatch.Row
abbrev WriteSaved := (Input × Service.Reply) × Nat

def writeRow (z : RowWrite) : List CoefficientBatch.Row := z.1.set z.2.1 z.2.2
def writeFinish (z : List CoefficientBatch.Row × WriteSaved) : CoefCursor :=
  ((z.2.1,z.1),z.2.2)

def flowWritePrepare (z : FlowPicked) : RowWrite × WriteSaved :=
  let e := z.2.1
  let r : CoefficientBatch.Row := (flow e,z.2.2.1.2,z.2.2.2.1.2,yCap e,coeff e,
    yLoad z.2.2.2.2,cFlow e,oneWord)
  ((z.1.1.2,z.1.2,r),z.1.1.1,z.1.2+1)
def slackWritePrepare (z : CoefCursor × Edge) : RowWrite × WriteSaved :=
  let r : CoefficientBatch.Row := (slack z.2,yCap z.2,zero,zero,zero,zero,cSlack z.2,oneWord)
  ((z.1.1.2,z.1.2,r),z.1.1.1,z.1.2+1)
def loadWritePrepare (z : CoefCursor × Group) : RowWrite × WriteSaved :=
  let g := z.2
  let r : CoefficientBatch.Row := (load g,yLoad g,zero,zero,tau z.1.1.1.1,w g,cLoad g,natWord (groupSize g))
  ((z.1.1.2,z.1.2,r),z.1.1.1,z.1.2+1)

private theorem isolate_write {A : Type} (f : A → CoefCursor) (prep : A → (RowWrite × WriteSaved))
    (he : ∀ x, writeFinish (writeRow (prep x).1,(prep x).2) = f x) :
    Kernel.Expansion (Kernel.act f)
      (((Kernel.act prep).thenDo ((Kernel.act writeRow).first WriteSaved)).thenDo (Kernel.act writeFinish)) 3 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  refine ⟨3,⟨(writeRow (prep x).1,(prep x).2),2,1,
    ⟨prep x,1,1,⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,⟨(he x).symm,rfl⟩,rfl⟩,by decide⟩

def flowWrite_isolate := isolate_write writeFlowPicked flowWritePrepare (fun _ => rfl)
def slackWrite_isolate := isolate_write writeSlackPicked slackWritePrepare (fun _ => rfl)
def loadWrite_isolate := isolate_write writeLoadPicked loadWritePrepare (fun _ => rfl)

-- The row layout is wide, but the destination update has no frame fields.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev PackedRowWrite := (Nat × List Nat) × Nat × CoefficientBatch.Row

def rowWriteView (z : RowWrite) : PackedRowWrite := (rows z.1,z.2)
def packedWrite (z : PackedRowWrite) : Nat × List Nat :=
  (z.1.1,Row.write z.1.2 (z.2.1*Layout.width (A := CoefficientBatch.Row)) z.2.2)

theorem writeRow_recode :
    Kernel.Recode rowWriteView rows (Kernel.act writeRow) (Kernel.act packedWrite) :=
  Kernel.Recode.action rowWriteView rows writeRow packedWrite (fun z =>
    (Row.replace z.1 z.2.1 z.2.2).symm)

theorem rowWrite_agrees : Layout.Agrees rowWriteView :=
  Layout.Agrees.pair (Layout.Agrees.via rows)
    (Layout.Agrees.refl (Nat × CoefficientBatch.Row))

theorem rowArray_agrees : Layout.Agrees (rows (A := CoefficientBatch.Row)) :=
  Layout.Agrees.via rows

def rowWord (r : CoefficientBatch.Row) (i : Nat) : Words :=
  if i=0 then r.1 else if i=1 then r.2.1 else if i=2 then r.2.2.1
  else if i=3 then r.2.2.2.1 else if i=4 then r.2.2.2.2.1
  else if i=5 then r.2.2.2.2.2.1 else if i=6 then r.2.2.2.2.2.2.1
  else r.2.2.2.2.2.2.2

def wordWrite (p : Nat × CoefficientBatch.Row) (s : Nat × List Nat) (i : Nat) : Nat × List Nat :=
  (s.1,Row.write s.2 (p.1*Layout.width (A := CoefficientBatch.Row)+i*3) (rowWord p.2 i))

set_option maxHeartbeats 2000000 in
theorem wordsWrite_exact (z : PackedRowWrite) :
    (List.range 8).foldl (wordWrite z.2) z.1=packedWrite z := by
  rfl

def packedWritePlan : Algorithm packedWrite :=
  (((Algorithm.rangeFoldKeeping wordWrite).prepare (fun z : PackedRowWrite => (8,z.2,z.1))).map Prod.snd).congr
    wordsWrite_exact

theorem packedWrite_expand : Kernel.Expansion (Kernel.act packedWrite) packedWritePlan.kernel 22 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  obtain ⟨z,k,hr,hy,hk⟩ := packedWritePlan.correct x
  subst z
  exact ⟨k,hr,hk.trans (show packedWritePlan.cost x ≤ 22*1 from Nat.le_refl _)⟩

noncomputable def packedWriteTree : InvariantProgram (Kernel.act packedWrite) :=
  .expand packedWrite_expand (.infer packedWritePlan.kernel)
set_option maxHeartbeats 4000000 in
-- Each iteration writes one three-word rational, avoiding a single wide
-- nested update of the full packed row.
noncomputable def packedWriteCode := compile_invariant_region(packedWriteTree)


noncomputable def writeRowCode :=
  Mobile.recodeLayout (p := Kernel.act writeRow) (q := Kernel.act packedWrite)
    packedWriteCode writeRow_recode rowWrite_agrees rowArray_agrees
noncomputable def writeRowTree : InvariantProgram (Kernel.act writeRow) :=
  .cached writeRowCode (.infer _)
noncomputable def retainedWrite : InvariantProgram ((Kernel.act writeRow).first WriteSaved) :=
  InvariantProgram.retain writeRowCode writeRowTree WriteSaved
noncomputable def flowWriteTree : InvariantProgram (Kernel.act writeFlowPicked) :=
  .expand flowWrite_isolate (.thenDo (.thenDo (.infer _) retainedWrite) (.infer _))
noncomputable def slackWriteTree : InvariantProgram (Kernel.act writeSlackPicked) :=
  .expand slackWrite_isolate (.thenDo (.thenDo (.infer _) retainedWrite) (.infer _))
noncomputable def loadWriteTree : InvariantProgram (Kernel.act writeLoadPicked) :=
  .expand loadWrite_isolate (.thenDo (.thenDo (.infer _) retainedWrite) (.infer _))

noncomputable def isolatedCoefBodyTree : InvariantProgram coefBody :=
  .branch _ (.expand flowAction_expand (.thenDo (.thenDo (.infer _)
      (.expand pickFields_expand (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)))) flowWriteTree))
    (.branch _ (.expand slackAction_expand (.thenDo (.infer _) slackWriteTree))
      (.expand loadAction_expand (.thenDo (.infer _) loadWriteTree)))

noncomputable def isolatedCoefPrepTree : InvariantProgram coefPrepare.kernel :=
  .expand coefPrep_expand
    (.thenDo (.thenDo (.infer _)
      (.thenDo (.infer _) (.thenDo (.loop _ coefBound isolatedCoefBodyTree) (.infer _)))) (.infer _))

end BlockFlow.Impl.BuildWords.BuilderFrame
