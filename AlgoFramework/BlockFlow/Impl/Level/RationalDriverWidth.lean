import BlockFlow.Impl.Level.RationalNodeWidth
import BlockFlow.Impl.Level.RationalDriver
import BlockFlow.Impl.Level.NodeBudget

/-!
# Width through the compact level driver

The only numerical calls in a represented level are those of its
actual packed nodes. Preparing retained edge and vertex arrays,
child lists, and merging labels makes no scalar requests.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph BlockFlow.Impl.CMGGame

variable {n m L W D M : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

/-- A numerical trace bound need only hold on actual prepared
compact parents, rather than on unrelated representation arrays. -/
def PreparedTrace (x : Input ℚ G cuts L) (node : NodeCall (Ret ℚ) ℚ n m) (W : ℕ) : Prop :=
  ∀ vs (hn : vs.Nodup) scratch, WidthTrace W (node (x.prepare vs hn scratch).1.2)

-- Sketch: Recursion fuel is finite. In each branch invoke the
-- checked node trace, then apply induction to the emitted child
-- lists and scratch values. The merge is pure.
theorem runM_trace (x : Input ℚ G cuts L) (node : NodeCall (Ret ℚ) ℚ n m)
    (hnode : PreparedTrace x node W) (fuel : ℕ) (vs : List (Fin n))
    (hn : vs.Nodup) (scratch : Scratch n) : WidthTrace W (runM x node fuel vs hn scratch) := by
  induction fuel generalizing vs scratch with
  | zero => exact WidthTrace.pure _
  | succ fuel ih =>
    by_cases hv : vs.isEmpty
    · simp only [runM,hv,if_true]; exact WidthTrace.pure _
    · simp only [runM,hv,Bool.false_eq_true,if_false]
      let prep := x.prepare vs hn scratch
      refine (hnode vs hn scratch).next fun reply => ?_
      cases reply with
      | none => exact WidthTrace.pure _
      | some s =>
        let kids := Children.ofData prep.1.2 (packedSize_ge hn) s (x.children_nodup vs hn scratch s)
        change WidthTrace W (do
          let left ← runM x node fuel kids.left kids.left_nodup prep.2
          let right ← if s.recurRight then runM x node fuel kids.right kids.right_nodup left.2
            else pure (Labels.leaf kids.right,left.2)
          pure (Labels.merge left.1 right.1,right.2))
        refine (ih kids.left kids.left_nodup prep.2).next fun left => ?_
        by_cases hr : s.recurRight
        · simp only [hr,if_true]
          exact (ih kids.right kids.right_nodup left.2).next fun _ => WidthTrace.pure _
        · simp only [hr,if_false]
          exact WidthTrace.pure _

-- Sketch: The root scatter has no scalar requests.
theorem levelM_trace (x : Input ℚ G cuts L) (node : NodeCall (Ret ℚ) ℚ n m)
    (hnode : PreparedTrace x node W) (depth : ℕ) : WidthTrace W (levelM x node depth) := by
  unfold levelM
  exact (runM_trace x node hnode depth (List.finRange n) _ (Scratch.empty n)).next
    fun _ => WidthTrace.pure _

-- Sketch: The compact capacity array is exactly the restriction
-- by the retained original-edge map, so it inherits the original
-- common-grid magnitude bound.
theorem Input.prepare_grid (x : Input ℚ G cuts L)
    (hc : ∀ e, GridBound D M (x.capacity e))
    (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    ∀ e, GridBound D M ((x.prepare vs hn scratch).1.2.geometry.cap e) := by
  obtain ⟨p,hp⟩ := x.prepare_rep vs hn scratch
  rw [hp.cap]
  intro e
  exact hc (p.edge e)

end BlockFlow.Impl.Level
