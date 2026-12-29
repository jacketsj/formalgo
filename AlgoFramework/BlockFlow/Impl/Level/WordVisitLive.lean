import BlockFlow.Impl.Level.WordVisit
import Engine.NaturalParentRanksLive
import MachineKit.RowChanges

/-! A compact callback retains the external bit tape and advances
its index by at most the full local reservation. All other retained
state is the original graph and bounded reusable rank scratch. -/
namespace BlockFlow.Impl.Level.WordVisit
open Engine MachineKit.Control
open BlockFlow.Impl.CMGGame

def NodeLive (node : NodeInput → NodeOutput) : Prop := ∀ x,
  (node x).2.1=x.2.1 ∧ (node x).2.2≤x.2.2+x.1.2.1.1*LocalSetupWords.T x.1.1

def erase (x : Input) : Input := (x.1,x.2.1,x.2.2.1,0)

-- Sketch: Materialization retains the graph, active list and public
-- controls. Only the compact visit's permitted cursor may differ.
theorem output_fields {node : NodeInput → NodeOutput} (h : NodeLive node) (x : Work) :
    erase (output node x).1.1=erase x.1 ∧ (output node x).1.2.2=x.2.2 ∧
    (output node x).1.1.2.2.2≤x.1.2.2.2+x.1.2.1.1*LocalSetupWords.T x.1.1 := by
  have hc := h (localPrepare (packed x)).1
  have ht : (node (localPrepare (packed x)).1).2.1=x.1.2.2.1 := hc.1
  refine ⟨?_,rfl,?_⟩
  · change erase (x.1.1,x.1.2.1,(node (localPrepare (packed x)).1).2)=erase x.1
    simp [erase,ht]
  · have hn : (localPrepare (packed x)).1.1.2.1.1≤x.1.2.1.1 := min_le_left ..
    change (node (localPrepare (packed x)).1).2.2≤_
    exact hc.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)

-- Sketch: Rank scratch is the parent mark scan followed by the
-- matching clear scan; local list length bounds every written rank.
theorem scratch_live {M : Nat} (hm : 1<M) (node : NodeInput → NodeOutput) (x : Work)
    (hs : SizeOK M x.2.1) (hn : x.2.2.length<M) : SizeOK M (output node x).1.2.1 := by
  let a : NaturalParentRanks.Input := (x.2.2,x.2.1)
  change SizeOK M (NaturalParentRanks.clear (NaturalParentRanks.mark a)).2
  exact NaturalParentRanks.clear_live (by omega) _ (NaturalParentRanks.mark_live hm a hs hn)

end BlockFlow.Impl.Level.WordVisit
