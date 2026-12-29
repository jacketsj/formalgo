import BlockFlow.Impl.BuildWords.BuilderCoefficientLive

/-! Factor each wide coefficient-row write into a small sequence of
scalar-only field picks. In particular, the flow row reads its edge
once before locating the two vertex prices and group price. Each
source action retains its exact update and incurs a fixed expansion
factor in the compiled machine theorem. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev FlowPicked := CoefCursor × Edge × Vertex × Vertex × Group

def pickFlowEdge (s : CoefCursor) : CoefCursor × Edge :=
  (s,edge s.1.1.1 s.2)
def pickFlowFields (z : CoefCursor × Edge) : FlowPicked :=
  (z.1,z.2,vertex z.1.1.1.1 (head z.2),vertex z.1.1.1.1 (tail z.2),
    group z.1.1.1.1 (groupOf z.2))
abbrev HeadPicked := CoefCursor × Edge × Vertex
abbrev TailPicked := CoefCursor × Edge × Vertex × Vertex

def pickHead (z : CoefCursor × Edge) : HeadPicked :=
  (z.1,z.2,vertex z.1.1.1.1 (head z.2))
def pickTail (z : HeadPicked) : TailPicked :=
  (z.1,z.2.1,z.2.2,vertex z.1.1.1.1 (tail z.2.1))
def pickGroup (z : TailPicked) : FlowPicked :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2,group z.1.1.1.1 (groupOf z.2.1))

theorem pickFields_expand : Kernel.Expansion (Kernel.act pickFlowFields)
    (((Kernel.act pickHead).thenDo (Kernel.act pickTail)).thenDo (Kernel.act pickGroup)) 3 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨3,⟨pickTail (pickHead x),2,1,
    ⟨pickHead x,1,1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩,by decide⟩

def writeFlowPicked (z : FlowPicked) : CoefCursor :=
  let e := z.2.1
  let r : CoefficientBatch.Row := (flow e,z.2.2.1.2,z.2.2.2.1.2,yCap e,coeff e,
    yLoad z.2.2.2.2,cFlow e,oneWord)
  ((z.1.1.1,z.1.1.2.set z.1.2 r),z.1.2+1)

def pickSlackEdge (s : CoefCursor) : CoefCursor × Edge :=
  (s,edge s.1.1.1 (s.2-m s.1.1.1))
def writeSlackPicked (z : CoefCursor × Edge) : CoefCursor :=
  let r : CoefficientBatch.Row := (slack z.2,yCap z.2,zero,zero,zero,zero,cSlack z.2,oneWord)
  ((z.1.1.1,z.1.1.2.set z.1.2 r),z.1.2+1)

def pickLoadGroup (s : CoefCursor) : CoefCursor × Group :=
  (s,group s.1.1.1 (s.2-m s.1.1.1-m s.1.1.1))
def writeLoadPicked (z : CoefCursor × Group) : CoefCursor :=
  let g := z.2
  let r : CoefficientBatch.Row := (load g,yLoad g,zero,zero,tau z.1.1.1.1,w g,cLoad g,natWord (groupSize g))
  ((z.1.1.1,z.1.1.2.set z.1.2 r),z.1.2+1)

theorem flowAction_expand : Kernel.Expansion (Kernel.act flowWrite)
    (((Kernel.act pickFlowEdge).thenDo (Kernel.act pickFlowFields)).thenDo (Kernel.act writeFlowPicked)) 3 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨3,⟨pickFlowFields (pickFlowEdge x),2,1,
    ⟨pickFlowEdge x,1,1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩,by decide⟩

theorem slackAction_expand : Kernel.Expansion (Kernel.act slackWrite)
    ((Kernel.act pickSlackEdge).thenDo (Kernel.act writeSlackPicked)) 2 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨2,⟨pickSlackEdge x,1,1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,by decide⟩

theorem loadAction_expand : Kernel.Expansion (Kernel.act loadWrite)
    ((Kernel.act pickLoadGroup).thenDo (Kernel.act writeLoadPicked)) 2 := by
  constructor
  intro x y k h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨2,⟨pickLoadGroup x,1,1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,by decide⟩

-- The original table and raw frame remain retained through each scalar pick.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def factoredCoefBodyTree : InvariantProgram coefBody :=
  .branch _ (.expand flowAction_expand (.thenDo (.thenDo (.infer _)
      (.expand pickFields_expand (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _)))) (.infer _)))
    (.branch _ (.expand slackAction_expand (.thenDo (.infer _) (.infer _)))
      (.expand loadAction_expand (.thenDo (.infer _) (.infer _))))

noncomputable def factoredCoefPrepTree : InvariantProgram coefPrepare.kernel :=
  .expand coefPrep_expand
    (.thenDo (.thenDo (.infer _)
      (.thenDo (.infer _) (.thenDo (.loop _ coefBound factoredCoefBodyTree) (.infer _)))) (.infer _))

end BlockFlow.Impl.BuildWords.BuilderFrame
