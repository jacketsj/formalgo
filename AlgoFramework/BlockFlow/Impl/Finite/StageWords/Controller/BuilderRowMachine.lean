import BlockFlow.Impl.Finite.StageWords.Controller.EdgeStore
import MachineKit.OwnedTabulateRegion
import MachineKit.SumGrowth
import MachineKit.WordDispatch
import MachineKit.VerifiedMoving

/-! Independently compiled owned row arrays. The original caller
and allocated row vector stay represented throughout the actual
indexed traversal. Each emitted row pays its real GCD fee. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
open Engine Engine.Library MachineKit.Control BlockFlow.Impl.BuildWords

abbrev X := Input

def vertexBounded := vertexKeep.bound vertexKeepFee vertexKeep_cost
def edgeBounded := edgeKeep.bound edgeKeepFee edgeKeep_cost
def groupBounded := groupKeep.bound groupKeepFee groupKeep_cost

def vertexOwned : Algorithm (fun x : Input => (x,vertices x)) := OwnedTabulate.plan vertex vertexBounded Boundary.n
def edgeOwned : Algorithm (fun x : Input => (x,edges x)) := OwnedTabulate.plan edge edgeBounded Boundary.m
def groupOwned : Algorithm (fun x : Input => (x,groups x)) := OwnedTabulate.plan group groupBounded Boundary.m

instance : Growth (Boundary.n) := by unfold Boundary.n; infer_instance
instance : Growth (Boundary.m) := by unfold Boundary.m; infer_instance
instance : Growth (fun z : X × ℕ => vertexBounded.cost z+4) := by change Growth (fun z=>vertexKeepFee z+4); infer_instance
instance : Growth (fun z : X × ℕ => edgeBounded.cost z+4) := by change Growth (fun z=>edgeKeepFee z+4); infer_instance
instance : Growth (fun z : X × ℕ => groupBounded.cost z+4) := by change Growth (fun z=>groupKeepFee z+4); infer_instance

instance : Growth vertexOwned.cost := by
  change Growth (fun x : Input => Boundary.n x+1+OwnedTabulate.traverseWork vertex vertexBounded Boundary.n x)
  unfold OwnedTabulate.traverseWork
  infer_instance
instance : Growth edgeOwned.cost := by
  change Growth (fun x : Input => Boundary.m x+1+OwnedTabulate.traverseWork edge edgeBounded Boundary.m x)
  unfold OwnedTabulate.traverseWork
  infer_instance
instance : Growth groupOwned.cost := by
  change Growth (fun x : Input => Boundary.m x+1+OwnedTabulate.traverseWork group groupBounded Boundary.m x)
  unfold OwnedTabulate.traverseWork
  infer_instance

noncomputable def vertexTree : InvariantProgram vertexOwned.kernel :=
  OwnedTabulate.tree vertex vertexBounded Boundary.n vertexCallCode vertexCallTree vertexCallBound
-- The wide edge row is written in an independent fixed-size
-- row region. This avoids quoting the whole caller's many arrays
-- and the output row in one elaborated mutation proof.
abbrev EdgeS := OwnedTabulate.State X BuilderFrame.Edge
abbrev EdgeW := List BuilderFrame.Edge × ℕ × BuilderFrame.Edge
abbrev EdgeRet := (X × ℕ) × BuilderFrame.Edge

def edgeBefore : Algorithm (fun z : EdgeS=>((z.1.1,z.2),z.1.2)) := Algorithm.act _
def edgeSeparate : Algorithm (fun z : EdgeRet × List BuilderFrame.Edge=>
    ((z.2,z.1.1.2,z.1.2),z.1.1)) := Algorithm.act _
def edgeWrite : Algorithm (fun z : EdgeW=>z.1.set z.2.1 z.2.2) := Algorithm.act _
def edgeAfter : Algorithm (fun z : List BuilderFrame.Edge × (X × ℕ)=>((z.2.1,z.1),z.2.2+1)) := Algorithm.act _
def edgeSplitBody : Algorithm (OwnedTabulate.next edge) :=
  (((edgeBefore.thenDo (edgeBounded.first (List BuilderFrame.Edge))).thenDo edgeSeparate).thenDo
    (edgeWrite.first (X × ℕ))).thenDo edgeAfter

noncomputable def edgeBeforeCode := compile_moving_region(edgeBefore.kernel)
noncomputable def edgeSeparateCode := compile_moving_region(edgeSeparate.kernel)
noncomputable def edgeWriteCode : Mobile edgeWrite.kernel EdgeStore.region.limit := EdgeStore.code
noncomputable def edgeAfterCode := compile_moving_region(edgeAfter.kernel)

noncomputable def edgeSplitTree : InvariantProgram edgeSplitBody.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.cached edgeBeforeCode (.infer _))
    (InvariantProgram.retain edgeCallCode edgeCallTree (List BuilderFrame.Edge)))
    (.cached edgeSeparateCode (.infer _)))
    (InvariantProgram.retain edgeWriteCode (.infer _) (X × ℕ)))
    (.cached edgeAfterCode (.infer _))

-- Sketch: The split mutation visits no additional index and
-- changes only the constant-size frame overhead. The original
-- metered call allows the new local expansion with factor two.
theorem edgeSplit_expand : Kernel.Expansion (OwnedTabulate.callBody edge edgeBounded) edgeSplitBody.kernel 2 where
  run := by
    intro x y j hj
    obtain ⟨rfl,rfl⟩ := hj
    obtain ⟨_,k,hk,rfl,hb⟩ := edgeSplitBody.correct x
    refine ⟨k,hk,?_⟩
    change k ≤ 2*(edgeBounded.cost (x.1.1,x.2)+2+1)
    change k ≤ 1+edgeBounded.cost (x.1.1,x.2)+1+1+1 at hb
    omega

set_option maxHeartbeats 20000000 in
noncomputable def edgeBodyCode := compile_invariant_region(edgeSplitTree)
noncomputable def edgeTree : InvariantProgram edgeOwned.kernel :=
  .thenDo (.infer _) (.thenDo (.infer _) (.thenDo
    (.loop _ (OwnedTabulate.loopBound edge edgeBounded edgeCallBound)
      (.expand edgeSplit_expand (.cached edgeBodyCode edgeSplitTree))) (.infer _)))
noncomputable def groupTree : InvariantProgram groupOwned.kernel :=
  OwnedTabulate.tree group groupBounded Boundary.m groupCallCode groupCallTree groupCallBound

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def vertexCode := compile_invariant_region(vertexTree)
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
noncomputable def edgeCode := compile_invariant_region(edgeTree)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
noncomputable def groupCode := compile_invariant_region(groupTree)

end BlockFlow.Impl.Finite.Outer.StageWords.BuilderRows
