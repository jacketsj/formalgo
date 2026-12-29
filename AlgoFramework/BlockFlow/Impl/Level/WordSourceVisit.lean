import BlockFlow.Impl.Level.WordTaskReplay
import BlockFlow.Impl.Level.ReplaySigns
import BlockFlow.Impl.Level.Driver
import BlockFlow.Impl.PackedGraph.ParentMaterializeWords
import BlockFlow.Impl.CMGGame.LocalFlagsExact

/-! Exact compact source visits. Shared scratch, stable local vertex
lists, sparse graph and restricted ordered cut rows agree with the
represented recursive driver's preparation. The callback determines
the indexed replay on each actual prepared parent. -/
namespace BlockFlow.Impl.Level.WordController
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame
open LocalFlagsWords
variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}

def MaskRep {k : Nat} (mask : WordVisit.Mask) (out : Option (BlockFlow.Impl.Repair.SplitData k)) : Prop :=
  match out with
  | none => mask.1≠1
  | some s => mask=(1,if s.recurRight then 1 else 0,boolWords (Method.readVector s.mask))

def dataWords (x : Level.Input ℚ G cuts L) (c : WordVisit.Control) (xs : List Nat) (i : Nat) (s : Scratch n) (labels : List Nat) : Data :=
  ((c,ParentWords.staticWords G x.top x.capacity x.members,xs,i),scratchWords s.marks s.ranks,labels)

/-- A physical local provider exactly replays the represented node on
actual parent preparations, including full sign tape reservation. -/
def NodeReplay (raw : WordVisit.NodeInput → WordVisit.NodeOutput) (node : NodeCall (Ret ℚ) ℚ n m)
    (x : Level.Input ℚ G cuts L) (c : WordVisit.Control) : Prop :=
  ∀ (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) (xs : List Nat) (i : Nat),
    let d := (x.prepare vs hv s).1.2
    let y := raw ((c,ParentWords.materializedWords d.geometry,Segments.encode (d.rows.toList.map (List.map Fin.val))),xs,i)
    ∃ (out : Option (BlockFlow.Impl.Repair.SplitData (packedSize vs))) (j : Nat),
      Replay.run xs (node d) i=(some out,j) ∧ y.2=(xs,j) ∧ MaskRep y.1 out

-- Sketch: The exact physical pack has the represented local geometry,
-- ordered cuts and cleared scratch. The actual callback replies match.
theorem source_visit {raw : WordVisit.NodeInput → WordVisit.NodeOutput} {node : NodeCall (Ret ℚ) ℚ n m}
    {x : Level.Input ℚ G cuts L} (hx : x.inc=Incidence.make G) {c : WordVisit.Control} (hn : NodeReplay raw node x c)
    (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) (xs : List Nat) (i : Nat) (a : List Nat) :
    let d := (x.prepare vs hv s).1.2
    let p := taskVisit raw (dataWords x c xs i s a) (vs.map Fin.val)
    ∃ (out : Option (BlockFlow.Impl.Repair.SplitData (packedSize vs))) (j : Nat),
      Replay.run xs (node d) i=(some out,j) ∧ taskData (dataWords x c xs i s a) p=dataWords x c xs j (x.prepare vs hv s).2 a ∧ MaskRep p.2 out := by
  intro d p
  obtain ⟨out,j,he,ht,hm⟩ := hn vs hv s xs i
  have hp := ParentWords.parent_output (G := G) s hv x.top x.capacity x.indexed x.overlap x.cover
  have p_eq : p=(((c,ParentWords.staticWords G x.top x.capacity x.members,xs,j),scratchWords (x.prepare vs hv s).2.marks (x.prepare vs hv s).2.ranks,vs.map Fin.val),
    (raw ((c,ParentWords.materializedWords d.geometry,Segments.encode (d.rows.toList.map (List.map Fin.val))),xs,i)).1) := by
    unfold p taskVisit WordVisit.output WordVisit.nodeStage WordVisit.packed
    change WordVisit.finish (raw (WordVisit.localPrepare (NaturalPackedParent.output (ParentWords.sourceWords G vs s x.top x.capacity x.members),c,xs,i)).1,
      (WordVisit.localPrepare (NaturalPackedParent.output (ParentWords.sourceWords G vs s x.top x.capacity x.members),c,xs,i)).2)=_
    rw [hp]
    have hprep : x.prepare vs hv s=PackedGraph.prepare (Incidence.make G) s vs hv x.top x.capacity x.members := by unfold Level.Input.prepare; rw [hx]
    rw [← hprep]
    unfold WordVisit.localPrepare WordVisit.finish
    dsimp only
    change (((c,ParentWords.staticWords G x.top x.capacity x.members,(raw _).2),_,_), (raw _).1)=_
    rw [ht]
    rfl
  refine ⟨out,j,he,?_,?_⟩
  · rw [p_eq]; rfl
  · rw [p_eq]; exact hm
end BlockFlow.Impl.Level.WordController
