import BlockFlow.Impl.Level.WordLabelBounds

/-! A complete physical level preserves all caller-owned graph and
tape arrays. Its label vector is always original vertex length and
its cursor use is bounded by its public countdown, including early
completion and arbitrary compact node masks. -/
namespace BlockFlow.Impl.Level.WordController
open Engine BlockFlow.Impl.CMGGame WordArena

-- Sketch: Each scatter replaces at most one existing label cell.
-- Therefore all leaf visits preserve the original vector length.
theorem leaf_length (s : State) : (labels (leaf s)).length=(labels s).length := by
  change (scatter (leafPrepare s).1).length=(labels s).length
  have aux (is : List Nat) (a : List Nat) : (is.foldl (scatterStep (leafPrepare s).1.1) a).length=a.length := by
    induction is generalizing a with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons,ih,scatterStep,List.length_set]
  exact aux _ _

-- Sketch: Only leaf branches scatter; split branches preserve labels.
theorem labels_length_step (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : State) :
    (labels (step node s)).length=(labels s).length := by
  unfold step nonleaf afterVisit
  split
  · exact leaf_length s
  · split
    · exact leaf_length _
    · rfl

-- Sketch: Thread the fixed graph/tape projection and label length
-- through the countdown, adding its per-visit cursor allowance.
theorem run_shape {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (k : Nat) (s : State) :
    let z := Countdown.run flag (step node) k s
    WordVisit.erase (input z)=WordVisit.erase (input s) ∧ (labels z).length=(labels s).length ∧
      cursor z≤cursor s+k*(graphN (input s)*LocalSetupWords.T (input s).1) := by
  induction k generalizing s with
  | zero => simp [Countdown.run]
  | succ k ih =>
    have he := erase_step hn s
    have ht : graphN (input (step node s))*LocalSetupWords.T (input (step node s)).1=graphN (input s)*LocalSetupWords.T (input s).1 := by
      change graphN (WordVisit.erase (input (step node s)))*LocalSetupWords.T (WordVisit.erase (input (step node s))).1=graphN (WordVisit.erase (input s))*LocalSetupWords.T (WordVisit.erase (input s)).1
      rw [he]
    rw [Countdown.run]
    split
    · obtain ⟨ha,hb,hc⟩ := ih (step node s)
      have hd := cursor_step hn (s := s)
      rw [ht] at hc
      refine ⟨ha.trans he,hb.trans (labels_length_step node s),?_⟩
      rw [Nat.succ_mul]
      omega
    · simp

-- Sketch: The initial label vector has exactly the graph vertex
-- length. The countdown fuel is the public traversal budget.
theorem output_shape {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (x : Input) :
    WordVisit.erase (output node x).1=WordVisit.erase x ∧ (output node x).2.1.length=graphN x ∧
      (output node x).1.2.2.2≤x.2.2.2+budget x*(graphN x*LocalSetupWords.T x.1) := by
  have h := run_shape hn (fuel (init x)) (init x)
  exact ⟨h.1,h.2.1.trans (List.length_replicate ..),h.2.2⟩
end BlockFlow.Impl.Level.WordController
