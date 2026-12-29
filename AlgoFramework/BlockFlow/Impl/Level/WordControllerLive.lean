import BlockFlow.Impl.Level.WordController
import BlockFlow.Impl.Level.WordVisitLive
import BlockFlow.Impl.Level.WordArenaLive
import MachineKit.RowChanges

/-! Except for the external sign cursor, every persistent level field
fits the original bound. Each arena/stack operation is a bounded
replacement, and each compact visit restores the shared scratch.
Cursor growth adds at most graph vertices times public rounds per
visit to the machine envelope. -/
namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control
open BlockFlow.Impl.CMGGame
open WordArena

def erase (s : State) : State := (WordVisit.erase (input s),scratch s,s.2.2)
def cursor (s : State) := (input s).2.2.2

def Fields (M : Nat) (s : State) : Prop := SizeOK M (WordVisit.erase (input s)) ∧ SizeOK M (scratch s) ∧
  SizeOK M (arena s) ∧ SizeOK M (labels s) ∧ SizeOK M (stack s) ∧ sp s<M ∧ fuel s<M

theorem fields_iff (M : Nat) (s : State) : Fields M s ↔ SizeOK M (erase s) := by
  rcases s with ⟨x,t,⟨a,l,st,top⟩,f⟩
  unfold Fields erase input scratch arena labels stack sp fuel
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  try tauto

theorem frame_fits {M : Nat} (hm : 1<M) {s : State} (h : Fields M s) : SizeOK M (frame s) := by
  unfold frame Coordinates.read
  apply SizeOK.rowGet h.2.2.2.2.1
  change SizeOK M (0,0,0,0,0)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  try tauto
  omega

theorem graph_fits {M : Nat} {s : State} (h : Fields M s) : graphN (input s)<M := by
  have h' := SizeOK.pair_iff.mp h.1 |>.2
  exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h').1).1

theorem cap_fits {M : Nat} {s : State} (h : Fields M s) : cap (input s)<M := by
  have h' := SizeOK.pair_iff.mp h.1 |>.1
  exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h').2).2).2).2).1

theorem T_fits {M : Nat} {s : State} (h : Fields M s) : LocalSetupWords.T (input s).1<M :=
  SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h.1).1).2).1

-- Sketch: A leaf only changes its bounded label destinations and
-- lowers the stack/fuel cursor. The external tape is retained.
theorem leaf_live {M : Nat} (hm : 1<M) {s : State} (h : Fields M s) : Fields M (leaf s) := by
  have hf := frame_fits hm h
  have hl : label (frame s)<M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hf).2).2).2).1
  exact ⟨h.1,h.2.1,h.2.2.1,scatter_live (leafPrepare s).1 hl h.2.2.2.1,h.2.2.2.2.1,
    (Nat.sub_le _ _).trans_lt h.2.2.2.2.2.1,(Nat.sub_le _ _).trans_lt h.2.2.2.2.2.2⟩

-- Sketch: The compact visit only changes bounded scratch ranks and
-- the external tape cursor. The vertex arena is not modified.
theorem restore_live {M : Nat} (hm : 1<M) {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hnode : WordVisit.NodeLive node) (h : Fields M s) : Fields M (restore (visitStage node (readStage s))) := by
  let x := (visitPrepare (readStage s)).1
  have hf := frame_fits hm h
  have hn : x.2.2.length<M := by
    change (read (frame s,arena s)).length<M
    simp [WordArena.read]
    exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hf).2).1
  have hfields := WordVisit.output_fields hnode x
  have hs := WordVisit.scratch_live hm node x h.2.1 hn
  refine ⟨?_,hs,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  change SizeOK M (WordVisit.erase (WordVisit.output node x).1.1)
  rw [hfields.1]
  exact h.1

-- Sketch: Both child tasks keep bounded counts and label/place
-- fields. Clipping the range start and stack cursor is inactive on
-- valid DFS paths but preserves the live bound on all raw frames.
theorem child_fits {M : Nat} {s : State} (h : Fields M s) {f : Frame} (hf : SizeOK M f) {k : Nat} (hk : k≤len f) (cont : Nat) :
    SizeOK M (leftFrame (input s) f k) ∧ SizeOK M (rightFrame (input s) f k cont) := by
  rcases f with ⟨a,b,d,q,p⟩
  simp only [SizeOK.pair_iff,SizeOK.nat_iff] at hf
  have hc := cap_fits h
  have hn := graph_fits h
  change k≤b at hk
  constructor <;> simp only [leftFrame,rightFrame,start,len,depth,label,place,SizeOK.pair_iff,SizeOK.nat_iff]
  · exact ⟨hf.1,hk.trans_lt hf.2.1,(Nat.sub_le _ _).trans_lt hf.2.2.1,hf.2.2.2.1,(min_le_left ..).trans_lt hc⟩
  · refine ⟨(min_le_left ..).trans_lt hn,(Nat.sub_le _ _).trans_lt hf.2.1,?_,(min_le_left ..).trans_lt hc,(min_le_left ..).trans_lt hc⟩
    split <;> omega

-- Sketch: In place partitioning writes only bounded copies from the
-- old arena. Two stack replacements use the bounded child tasks.
theorem split_live {M : Nat} (hm : 1<M) {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hnode : WordVisit.NodeLive node) (h : Fields M s) : Fields M (splitStage (visitStage node (readStage s))) := by
  let z := visitStage node (readStage s)
  let r := restore z
  let a := (splitPrepare z).1
  have hr : Fields M r := restore_live hm hnode h
  have hv : ∀ v∈a.1.2.1,v<M := by
    have he : a.1.2.1=read (frame s,arena s) := (WordVisit.output_fields hnode (visitPrepare (readStage s)).1).2.1
    rw [he]
    exact read_values (by omega) _ h.2.2.1
  have ha := partition_live (by omega : 0<M) a hv hr.2.2.1
  have hf : SizeOK M a.1.1 := frame_fits hm h
  have hch := child_fits hr hf (count_le a.1) (splitPrepare z).2.2.2.2.2.2.2
  have hstk := SizeOK.rowSet (i := sp r) (SizeOK.rowSet (i := sp r-1) hr.2.2.2.2.1 hch.2) hch.1
  have htop : (stack r).length<M := (Layout.RowForm.size_iff.mp hr.2.2.2.2.1).1
  refine ⟨hr.1,hr.2.1,ha,hr.2.2.2.1,hstk,?_,(Nat.sub_le _ _).trans_lt hr.2.2.2.2.2.2⟩
  change min ((stack r).set (sp r-1) _).length (sp r+1)<M
  rw [List.length_set]
  exact (min_le_left ..).trans_lt htop

-- Sketch: The two controller branches both preserve the resident
-- fields and have the same bound on cursor advancement.
theorem step_live {M : Nat} (hm : 1<M) {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hnode : WordVisit.NodeLive node) (h : Fields M s) : Fields M (step node s) := by
  unfold step nonleaf afterVisit
  split
  · exact leaf_live hm h
  · split
    · exact leaf_live hm (restore_live hm hnode h)
    · exact split_live hm hnode h

theorem cursor_step {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hnode : WordVisit.NodeLive node) :
    cursor (step node s)≤cursor s+graphN (input s)*LocalSetupWords.T (input s).1 := by
  have hc := (WordVisit.output_fields hnode (visitPrepare (readStage s)).1).2.2
  change cursor (restore (visitStage node (readStage s)))≤_ at hc
  unfold step nonleaf afterVisit
  split
  · exact Nat.le_add_right ..
  · split <;> exact hc

end BlockFlow.Impl.Level.WordController
