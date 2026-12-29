import BlockFlow.Impl.CMGPrep.Matching
import BlockFlow.Impl.CMGSelector.ReplayRound
import BlockFlow.Approx.CMGSparseState
import Engine.Library.RowMarks

/-!
# Opaque sparse game state and fair-service boundary

The mutable state is only a packed removal bit array and the ordered
matching records. The decomposition counters are retained for the
mathematical observation. A fair reply consists of indexed cut and
flow arrays. No matrix or original-size parent mask is stored.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen.Shortcut Finset
open BlockFlow.Impl.Shortcut

variable {V : Type} {n m : ℕ}

/-- A materialized fair-pair reply on the local auxiliary graph. -/
structure FairData (V : Type) (n m : ℕ) where
  cut : Vector Bool (n + 3)
  flow : Vector V (m + (n + (n + n)))

/-- A partially implemented fair solver may report failure. Its
capacity input already includes all original and terminal blocks.
The fixed family, endpoints, quality and iteration budget can be
closed over by the supplied method. -/
abbrev FairCall (V : Type) (n m : ℕ) :=
  (Fin (m + (n + (n + n))) → V) → Method (OpRet V) (Option (FairData V n m))

namespace FairData

variable (d : FairData V n m)

/-- Indexed flow reads for the matching decomposition. -/
def f : Fin (m + (n + (n + n))) → V := Method.readVector d.flow

/-- Clip the cut to the actual parent. -/
def blocked (parent : Fin n → Bool) (v : Fin n) : Bool :=
  parent v && d.cut[(Fin.castAdd 3 v).val]

/-- Interpret an exact reference reply by materializing its arrays. -/
noncomputable def ofReply {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}
    {R Ar : Finset (Fin n)} (q : CMGFairReply C R Ar) : FairData ℝ n m :=
  ⟨Vector.ofFn (fun v => decide (v ∈ q.S)), Vector.ofFn q.f⟩

-- Sketch: Indexed reads return the same edge values that were gathered.
theorem ofReply_f {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}
    {R Ar : Finset (Fin n)} (q : CMGFairReply C R Ar) : (ofReply q).f = q.f := by
  funext i
  simp [ofReply, f, Method.readVector]

-- Sketch: The clipped auxiliary cut membership is exactly trimB.
theorem ofReply_blocked {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}
    {R Ar : Finset (Fin n)} (q : CMGFairReply C R Ar)
    (parent : Fin n → Bool) (hp : ∀ v, parent v = decide (v ∈ C.A)) :
    ∀ v, (ofReply q).blocked parent v = decide (v ∈ trimB C.A q.S) := by
  intro v
  simp [ofReply, blocked, hp, trimB]
  rfl

end FairData

/-- Materialize a list-membership vector by marking exactly its entries. -/
def listBits (xs : List (Fin n)) : Fin n → Bool :=
  Method.readVector (RowMarks.paint true xs (Vector.replicate n false))

-- Sketch: Reading a marked slot tests the original list membership.
theorem listBits_eq (xs : List (Fin n)) (v : Fin n) :
    listBits xs v = decide (v ∈ xs.toFinset) := by
  simp [listBits, Method.readVector, RowMarks.get_paint]

/-- A round stores only a bounded sparse record list, even when an
upstream opaque reply is inconsistent. Exact replies already meet
this limit, so the truncation is an identity in their analysis. -/
def capRecords (m : ℕ) (r : DecompositionReply V n) : DecompositionReply V n :=
  {r with records := r.records.take (m + 2 * n)}

/-- The actual sparse game state. -/
structure State (V : Type) (n m : ℕ) where
  removed : Vector Bool n
  history : List (DecompositionReply V n)
  bounded : ∀ r ∈ history, r.records.length ≤ m + 2 * n

namespace State

/-- Initially neither vertices nor matching rounds have been removed. -/
def initial (V : Type) (n m : ℕ) : State V n m :=
  ⟨Vector.replicate n false, [], by simp⟩

variable (s : State V n m)

/-- Expose the indexed removal flags. -/
def removedBit : Fin n → Bool := Method.readVector s.removed

/-- Number of executed rounds. -/
def count : ℕ := s.history.length

/-- Structural observation replaying the endpoint records in order. -/
def replayHistory : List (List (Projection.Edge V n)) :=
  s.history.map (fun out => out.records.map (fun a => ⟨a.tail, a.head, a.amount⟩))

-- Sketch: Record conversion preserves length, as does the outer map.
theorem replayHistory_length : s.replayHistory.length = s.count := by
  simp [replayHistory, count]

-- Sketch: Every replayed record list has the bound carried by the state.
theorem replayHistory_bounded (es : List (Projection.Edge V n)) (he : es ∈ s.replayHistory) :
    es.length ≤ m + 2 * n := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  simpa using s.bounded r hr

/-- Commit a fair cut and append its bounded matching. The new bit
array is materialized, avoiding a chain of nested membership closures. -/
def advance (blocked : Fin n → Bool) (r : DecompositionReply V n) : State V n m :=
  ⟨Vector.ofFn (fun v => s.removedBit v || blocked v),
    s.history ++ [capRecords m r], by
      intro o ho
      rcases List.mem_append.mp ho with hh | he
      · exact s.bounded o hh
      · obtain rfl := List.mem_singleton.mp he
        simp [capRecords]⟩

-- Sketch: Appending one matching advances the count by one.
theorem advance_count (blocked : Fin n → Bool) (r : DecompositionReply V n) :
    (s.advance blocked r).count = s.count + 1 := by
  simp [advance, count]

end State

variable {G : Digraph n m} {c : Fin m → ℝ} {C : CMGContext G c}

/-- The exact state represents the sparse mathematical state. -/
structure State.Rep (s : State ℝ n m) (t : CMGSparseState C) : Prop where
  removed : ∀ v, s.removedBit v = decide (v ∈ t.removed)
  history : s.history.map CMGPrep.matchingInterpret = t.history

-- Sketch: Initially both histories and removal sets are empty.
theorem State.initial_rep (C : CMGContext G c) :
    (State.initial ℝ n m).Rep (CMGSparseState.initial C) := by
  refine ⟨fun v => by simp [State.initial, State.removedBit, Method.readVector, CMGSparseState.initial], rfl⟩

variable {s : State ℝ n m} {t : CMGSparseState C}

-- Sketch: The history observation preserves list length, which equals
-- the count carried by the reference state.
theorem State.Rep.count (h : s.Rep t) : s.count = t.count := by
  rw [t.count_eq, ← h.history, List.length_map]
  rfl

-- Sketch: Endpoint record conversion changes only the record type;
-- decoding the replay history yields precisely the reference records.
theorem State.Rep.records (h : s.Rep t) :
    s.replayHistory.map (List.map Projection.Edge.arc) = t.records := by
  unfold CMGSparseState.records
  rw [← h.history]
  simp [State.replayHistory, List.map_map, Function.comp_def,
    Projection.Edge.arc, CMGPrep.matchingInterpret, Record.arc]

-- Sketch: Exact matching data fit the bound, so capRecords changes
-- nothing. The new removed array is the old set union the clipped cut.
theorem State.Rep.advance (h : s.Rep t) {cut : RSTCut (Fin n)}
    (reply : CMGScalarReply C t.removed cut)
    (blocked : Fin n → Bool) (r : DecompositionReply ℝ n)
    (hb : ∀ v, blocked v = decide (v ∈ trimB C.A reply.fair.S))
    (hr : CMGPrep.matchingInterpret r = reply.data) :
    (s.advance blocked r).Rep (t.advance reply) := by
  have hlen := reply.valid.bound.size
  rw [← hr] at hlen
  have hs : r.records.length ≤ m + 2 * n := by simpa [CMGPrep.matchingInterpret] using hlen
  have hcap : capRecords m r = r := by simp [capRecords, List.take_of_length_le hs]
  refine ⟨?_, ?_⟩
  · intro v
    simp [State.advance, State.removedBit, Method.readVector, CMGSparseState.advance, hb]
    change (s.removedBit v || _) = _
    rw [h.removed]
  · simp [State.advance, CMGSparseState.advance, h.history, hcap, hr]

end BlockFlow.Impl.CMGGame
