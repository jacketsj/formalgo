import BlockFlow.Impl.Hierarchy.DriverLevel
import BlockFlow.Impl.Hierarchy.DriverAdvance
import BlockFlow.Impl.Level.WordRoundedReplay

/-! # Local replay suffices for the hierarchy

The root scatter lemma needs a label reserve of two to the
public depth. Only the compact provider on prepared parents
remains as a premise. Its quality constants are refreshed for
the prefix on which each invocation is actually made.
-/
namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.CMGGame

variable {N M : Nat} (G : Digraph N M) (a : Fin M → ℚ)
    (B r : Nat) (ctrl : Control)
    {raw : WordVisit.NodeInput → WordVisit.NodeOutput}

def NodeAgrees (raw : WordVisit.NodeInput → WordVisit.NodeOutput) (c : Nat) : Prop :=
  ∀ (s : PrefixData N), FrameWords.Bounded c s → s.length ≤ (hierarchyStepsPlan N M B).value →
    WordController.NodeReplay raw (WordController.roundedNode N M s.length B r floorRat)
      ((refinementDataPlan s).value.input (Incidence.make G) a) (refresh ctrl s.length)

theorem agrees_of_node {c : Nat} (hn : WordVisit.NodeLive raw)
    (hd : LocalSetupWords.depth ctrl = (levelCountsPlan N M B r).value.depth)
    (hp : 2^LocalSetupWords.depth ctrl ≤ LocalSetupWords.cap ctrl)
    (hc : LocalSetupWords.cap ctrl ≤ c)
    (ha : NodeAgrees G a B r ctrl raw c) :
    Agrees G a B r ctrl (WordController.output raw) c := by
  intro s hs hl xs i
  obtain ⟨Q,j,hr,ho,hQ⟩ := WordController.level_replay rfl (ha s hs hl) hn hp xs i
  refine ⟨Q,j,?_,?_,?_,fun v => (hQ v).trans hc⟩
  · rw [levelMethod,WordController.rounded_replay,← hd]
    exact hr
  · exact congrArg (fun z : LevelOutput => z.2.1) ho
  · exact congrArg (fun z : LevelOutput => z.1.2.2.2) ho

end BlockFlow.Impl.Hierarchy.DriverWords
