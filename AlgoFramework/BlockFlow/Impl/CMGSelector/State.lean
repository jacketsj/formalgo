import BlockFlow.Impl.CMGSelector.ReplayRound
import BlockFlow.Approx.CMGSparseWork

/-!
# Scalar round fee and its sparse-state interpretation

Interpret the prepared padded weight table, stored history, and an
enumeration of the active set as the generic D12 method's inputs.
The cut equals the sparse game's scalar choice, and its scalar
allowance is exactly replaySelectFee in the game's tape bound.
-/

namespace BlockFlow.Impl.CMGSelector

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

/-- Exact real interpretation of the generic method's inputs. -/
noncomputable def stateMethod (p : CMGPrepared C) (s : CMGSparseState C) (σ : Fin n → Bool) :
    Method (OpRet ℝ) (CutLists n) :=
  replaySelect p.padded (s.records.map (List.map Projection.ofArc)) σ (p.active s.removed).toList

-- Sketch: The enumeration contains each active member once. Encoding and
-- decoding records cancel, and replay matches the game's projection.
theorem stateMethod_correct (p : CMGPrepared C) (s : CMGSparseState C) (σ : Fin n → Bool) :
    ((stateMethod p s σ).link exact).Ensures (fun out =>
      out.toCut = p.cut s.removed (projectionReplay p.padded s.records σ)) := by
  have h : ∀ v ∈ (p.active s.removed).toList, 0 ≤ p.padded v := by
    intro v _
    exact zero_le_one.trans (le_max_left _ _)
  have hi : (Projection.Edge.arc ∘ Projection.ofArc : Arc (Fin n) → Arc (Fin n)) = id := rfl
  have he : (List.map Projection.Edge.arc ∘ List.map Projection.ofArc :
      List (Arc (Fin n)) → List (Arc (Fin n))) = id := by
    funext l
    simp [List.map_map, hi]
  have hc := replaySelect_correct p.padded (s.records.map (List.map Projection.ofArc)) σ
    (p.active s.removed).toList (nodup_toList _) h
  simpa only [stateMethod, CMGPrepared.cut, Finset.toList_toFinset, List.map_map, he, List.map_id,
    projectionReplay_correct] using hc

-- Sketch: Encoding preserves record lengths, and enumeration length is
-- cardinality. The method price therefore equals the per-prefix fee.
theorem stateMethod_within (p : CMGPrepared C) (s : CMGSparseState C) (σ : Fin n → Bool)
    (hCost : ℕ) : (stateMethod p s σ).Within (opFee hCost) (s.replaySelectFee p) := by
  unfold stateMethod
  have h := replaySelect_within p.padded (s.records.map (List.map Projection.ofArc)) σ
    (p.active s.removed).toList hCost
  simpa [CMGSparseState.replaySelectFee, CMGSparseState.historySum, CMGSparseState.records,
    List.map_map, Function.comp_def, Nat.mul_comm 8] using h

end BlockFlow.Impl.CMGSelector
