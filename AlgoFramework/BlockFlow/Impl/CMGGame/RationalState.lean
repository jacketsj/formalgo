import BlockFlow.Impl.CMGGame.RationalFairData
import BlockFlow.Impl.CMGGame.RationalWeights
import BlockFlow.Impl.Shortcut.RationalDecompose
import BlockFlow.Impl.Projection.RationalReplay

/-!
# Rational sparse game state representation

The removal mask is identical. An ordered matching history has
corresponding represented scalar amounts and unchanged counters.
Appending a bounded matching and projecting its replay history
preserve this relation.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Impl.Shortcut

variable {n m : ℕ}

structure State.RatRep (a : State ℚ n m) (b : State ℝ n m) : Prop where
  removed : a.removed = b.removed
  history : a.history.map DecompositionReply.toReal = b.history

-- Sketch: Both initialized masks and histories agree.
theorem State.initial_rat : State.RatRep (State.initial ℚ n m) (State.initial ℝ n m) := ⟨rfl,rfl⟩

-- Sketch: Reading either related mask returns the same bit.
theorem State.RatRep.bits {a : State ℚ n m} {b : State ℝ n m} (h : State.RatRep a b) :
    a.removedBit = b.removedBit := by simp [State.removedBit, h.removed]

-- Sketch: Map preserves the number of stored rounds.
theorem State.RatRep.count {a : State ℚ n m} {b : State ℝ n m} (h : State.RatRep a b) :
    a.count = b.count := by rw [State.count, State.count, ← h.history, List.length_map]

-- Sketch: The history map changes no endpoints. At each record
-- position the new amount is precisely the rational cast.
theorem State.RatRep.replay {a : State ℚ n m} {b : State ℝ n m} (h : State.RatRep a b) :
    List.Forall₂ (List.Forall₂ Projection.Edge.RatRep) a.replayHistory b.replayHistory := by
  unfold State.replayHistory
  rw [← h.history]
  induction a.history with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.map_cons]
    apply List.Forall₂.cons _ ih
    unfold DecompositionReply.toReal
    simp only [List.map_map, Function.comp_def]
    induction r.records with
    | nil => exact .nil
    | cons a as ih => exact .cons ⟨rfl,rfl,rfl⟩ ih

-- Sketch: Capping both ordered record lists retains corresponding
-- prefixes, and all merged removal bits read the same flags.
theorem State.RatRep.advance {a : State ℚ n m} {b : State ℝ n m} (h : State.RatRep a b)
    (blocked : Fin n → Bool) (r : DecompositionReply ℚ n) :
    State.RatRep (a.advance blocked r) (b.advance blocked r.toReal) := by
  constructor
  · simp only [State.advance, h.bits]
  · simp only [State.advance, List.map_append, List.map_cons, List.map_nil, h.history]
    congr 2
    unfold capRecords DecompositionReply.toReal
    rw [List.map_take]

end BlockFlow.Impl.CMGGame
