import BlockFlow.Impl.CMGSelector.Correct
import BlockFlow.Impl.CMGSelector.Work
import BlockFlow.Impl.Projection.Correct
import BlockFlow.Impl.Projection.Work
import BlockFlow.Impl.Projection.History

/-!
# Opaque replay followed by the scalar cut player

Both procedures use the same opaque scalar interface. Only the resulting
scalar projection is passed to the selector. The caller supplies explicit
prior record lists and an active-vertex list, whose actual lengths enter
the scalar-price bound. The dense flow matrix appears in the postcondition.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Approx

variable {V : Type} {n : ℕ}

/-- Compute the projection of a new sign vector and select its two sets. -/
def replaySelect [Inhabited V] (d : Fin n → V)
    (history : List (List (Projection.Edge V n))) (σ : Fin n → Bool) (active : List (Fin n)) :
    Method (OpRet V) (CutLists n) := do
  let p ← Projection.replay d history σ
  select d p active

-- Sketch: Charge projection replay by its actual vertex and record scans.
-- The selector then costs a fixed number of operations per active occurrence.
theorem replaySelect_within [Inhabited V] (d : Fin n → V)
    (history : List (List (Projection.Edge V n))) (σ : Fin n → Bool) (active : List (Fin n))
    (hCost : ℕ) :
    (replaySelect d history σ active).Within (opFee hCost)
      (3 * n + (history.map fun es => es.length * 8).sum + (20 * active.length + 13)) :=
  (Projection.replay_within d history σ hCost).bind (fun p => select_within d p active hCost)

-- Sketch: The uniform record-length bound gives a common per-matching
-- replay allowance. The active-list charge still uses its actual length.
theorem replaySelect_bounded [Inhabited V] (d : Fin n → V)
    (history : List (List (Projection.Edge V n))) (σ : Fin n → Bool) (active : List (Fin n))
    (hCost M : ℕ) (hM : ∀ es ∈ history, es.length ≤ M) :
    (replaySelect d history σ active).Within (opFee hCost)
      (3 * n + history.length * (M * 8) + (20 * active.length + 13)) :=
  (Projection.replay_bounded d history σ hCost M hM).bind (fun p => select_within d p active hCost)

-- Sketch: Exact replay evaluates the reference matrix's scalar projection.
-- The exact linked selector evaluates the deterministic cut on that scalar
-- vector, under the active-list representation hypothesis.
theorem replaySelect_correct (d : Fin n → ℝ)
    (history : List (List (Projection.Edge ℝ n))) (σ : Fin n → Bool) (active : List (Fin n))
    (hn : active.Nodup) (hd : ∀ v ∈ active, 0 ≤ d v) :
    ((replaySelect d history σ active).link exact).Ensures (fun out =>
      out.toCut = rstScalarCut active.toFinset d
        (fmProj d (historyMatrix d (history.map (List.map Projection.Edge.arc))) σ)) := by
  rw [link_exact_iff]
  unfold replaySelect
  rw [evalExact_bind, select_eval d _ active hn hd]
  have h := (link_exact_iff _ _).mp (Projection.replay_correct d history σ)
  rw [h]

end BlockFlow.Impl.CMGSelector
