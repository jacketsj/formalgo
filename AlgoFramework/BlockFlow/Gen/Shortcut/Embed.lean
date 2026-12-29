import BlockFlow.Gen.Shortcut.Eliminate
import BlockFlow.Gen.Shortcut.Filter

/-!
# Embed a signed routing into a balanced-interior network

Add a distinct source and sink copy of each original vertex. A signed
original edge becomes one nonnegative oriented arc, and each terminal
copy uses a zero-distance arc to its original vertex. Remove zero
weights and loops. The resulting list has at most m+2n records and
preserves the original conservation equations and routing loads.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

/-- Original elimination vertices and separate source/sink copies. -/
inductive TerminalVertex (n : ℕ) where
  | inner (v : Fin n)
  | source (v : Fin n)
  | sink (v : Fin n)
  deriving DecidableEq

namespace TerminalVertex

variable {n : ℕ}

/-- All three copies stand at the same original graph vertex. -/
def position : TerminalVertex n → Fin n
  | .inner v | .source v | .sink v => v

/-- The vertex set to be eliminated. -/
def originals (n : ℕ) : Finset (TerminalVertex n) :=
  (univ : Finset (Fin n)).map ⟨.inner, fun _ _ h => TerminalVertex.inner.inj h⟩

-- Sketch: The inner-copy embedding is injective and has image exactly n vertices.
theorem originals_card : (originals n).card = n := by simp [originals]

-- Sketch: Every designated inner vertex belongs to the embedded full set.
theorem mem_originals (v : Fin n) : TerminalVertex.inner v ∈ originals n := by simp [originals]

/-- Only inner and source copies can start an arc. -/
def tailAllowed : TerminalVertex n → Prop
  | .sink _ => False
  | _ => True

/-- Only inner and sink copies can end an arc. -/
def headAllowed : TerminalVertex n → Prop
  | .source _ => False
  | _ => True

end TerminalVertex

variable {n m : ℕ} (G : Digraph n m)

/-- The unsigned oriented arc representing one signed original edge. -/
noncomputable def edgeArc (f : Fin m → ℝ) (e : Fin m) : Arc (TerminalVertex n) :=
  if 0 ≤ f e then ⟨.inner (G.tail e), .inner (G.head e), f e⟩
  else ⟨.inner (G.head e), .inner (G.tail e), -f e⟩

/-- Supply arc from the source-copy of v to v itself. -/
def sourceArc (s : Fin n → ℝ) (v : Fin n) : Arc (TerminalVertex n) := ⟨.source v, .inner v, s v⟩

/-- Absorption arc from v to its sink-copy. -/
def sinkArc (t : Fin n → ℝ) (v : Fin n) : Arc (TerminalVertex n) := ⟨.inner v, .sink v, t v⟩

/-- The full list before discarding zero amounts and loops. -/
noncomputable def rawArcs (f : Fin m → ℝ) (s t : Fin n → ℝ) : List (Arc (TerminalVertex n)) :=
  (List.finRange m).map (edgeArc G f) ++ (List.finRange n).map (sourceArc s) ++
    (List.finRange n).map (sinkArc t)

/-- Initial positive nonloop list for the elimination. -/
noncomputable def initialArcs (f : Fin m → ℝ) (s t : Fin n → ℝ) : List (Arc (TerminalVertex n)) :=
  clean (rawArcs G f s t)

-- Sketch: Reversing a negative signed flow makes the amount nonnegative.
theorem edgeArc_nonneg (f : Fin m → ℝ) (e : Fin m) : 0 ≤ (edgeArc G f e).amount := by
  unfold edgeArc
  split_ifs with h
  · exact h
  · exact neg_nonneg.mpr (le_of_not_ge h)

-- Sketch: Original sign orientation and the two nonnegative terminal weights
-- supply all raw amounts.
theorem rawArcs_nonneg (f : Fin m → ℝ) {s t : Fin n → ℝ}
    (hs : ∀ v, 0 ≤ s v) (ht : ∀ v, 0 ≤ t v) : ∀ a ∈ rawArcs G f s t, 0 ≤ a.amount := by
  intro a ha
  simp only [rawArcs, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨e, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
  · exact edgeArc_nonneg G f e
  · exact hs v
  · exact ht v

-- Sketch: There is one raw record per original edge and two per vertex;
-- the initial filter can only shorten the list.
theorem initialArcs_length_le (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    (initialArcs G f s t).length ≤ m + 2 * n := by
  have h := clean_length_le (rawArcs G f s t)
  simp [initialArcs, rawArcs] at h ⊢
  omega

-- Sketch: The initial filter retains exactly positive nonloop occurrences.
theorem initialArcs_valid (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    ∀ a ∈ initialArcs G f s t, a.Valid := fun _ ha => (clean_mem _ _).mp ha |>.2

-- Sketch: Original arcs stay between inner copies; the two kinds of terminal
-- arcs have the designated source→inner and inner→sink orientations.
theorem initialArcs_endpoints (f : Fin m → ℝ) (s t : Fin n → ℝ) :
    ∀ a ∈ initialArcs G f s t, TerminalVertex.tailAllowed a.tail ∧ TerminalVertex.headAllowed a.head := by
  intro a ha
  have hraw := (clean_mem _ _).mp ha |>.1
  simp only [rawArcs, List.mem_append, List.mem_map] at hraw
  rcases hraw with (⟨e, _, rfl⟩ | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
  · unfold edgeArc
    split_ifs <;> exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

-- Sketch: The signed contribution is unchanged by reversing a negative arc.
-- Original edges do not touch source or sink copies.
theorem edgeArc_contribution (f : Fin m → ℝ) (e : Fin m) (w : TerminalVertex n) :
    (edgeArc G f e).contribution w = match w with
      | .inner v => (if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)
      | _ => 0 := by
  by_cases h : 0 ≤ f e
  · rw [edgeArc, if_pos h]
    cases w <;> simp [Arc.contribution]
  · rw [edgeArc, if_neg h]
    cases w <;> simp [Arc.contribution]
    split_ifs <;> ring

-- Sketch: Fin-range has no duplicates and enumerates the whole finite type.
theorem finRange_map_sum {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin k → M) :
    ((List.finRange k).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange k), List.toFinset_finRange]

-- Sketch: Reindex a list sum over finite records as the corresponding finite sum.
theorem balance_finRange_map {k : ℕ} (f : Fin k → Arc (TerminalVertex n)) (w : TerminalVertex n) :
    balance ((List.finRange k).map f) w = ∑ i, (f i).contribution w := by
  unfold balance
  rw [List.map_map, finRange_map_sum]
  rfl

-- Sketch: Sum the original signed contributions plus the incoming supply arc
-- and outgoing absorption arc at the designated vertex. Source and sink
-- copies have exclusively the corresponding terminal contributions.
theorem rawArcs_balance (f : Fin m → ℝ) (s t : Fin n → ℝ) (w : TerminalVertex n) :
    balance (rawArcs G f s t) w = match w with
      | .inner v => G.inflow f v + s v - t v
      | .source v => -s v
      | .sink v => t v := by
  unfold rawArcs
  rw [balance_append, balance_append, balance_finRange_map, balance_finRange_map, balance_finRange_map]
  simp_rw [edgeArc_contribution]
  cases w with
  | inner v =>
    simp [sourceArc, sinkArc, Arc.contribution, Digraph.inflow, sum_neg_distrib]
    ring
  | source v =>
    simp [sourceArc, sinkArc, Arc.contribution]
  | sink v => simp [sourceArc, sinkArc, Arc.contribution]

-- Sketch: Cleaning the nonnegative amount list preserves every balance.
theorem initialArcs_balance (f : Fin m → ℝ) {s t : Fin n → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, 0 ≤ t v) (w : TerminalVertex n) :
    balance (initialArcs G f s t) w = match w with
      | .inner v => G.inflow f v + s v - t v
      | .source v => -s v
      | .sink v => t v :=
  (clean_balance _ (rawArcs_nonneg G f hs ht) _).trans (rawArcs_balance G f s t w)

end BlockFlow.Gen.Shortcut
