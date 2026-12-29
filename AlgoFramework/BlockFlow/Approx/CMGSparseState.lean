import BlockFlow.Approx.CMGSparseRound
import BlockFlow.Approx.CMGSparseProjectionReplay
import BlockFlow.Approx.CMGProcess

/-!
# Sparse game state and its matrix observation

The actual game retains the removed set and ordered sparse matching
history. Every stored record list has a certified size and every round
retains its counted shortcut work. The reference matrix is defined from
the history as a mathematical observation. Appending the new matching
therefore refines one dense matching update exactly.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Input-size-dependent bounds of one actual sparse round. -/
structure CMGIndexedBound (m : ℕ) (out : CMGIndexedResult n) : Prop where
  size : out.records.length ≤ m + 2 * n
  pairs : out.pairs ≤ 2 * (m + 2 * n) * (Nat.clog 2 n + 1)
  handles : out.handles ≤ m + 2 * n + 2 * out.pairs
  skipped : out.skipped ≤ 2 * (m + 2 * n) + 4 * out.pairs
  pushes : out.pushes ≤ n + 2 * out.pairs
  pops : out.pops ≤ out.pushes
  comparisons : out.comparisons ≤ (1 + 3 * (out.pushes + 1).log2) * out.pushes

-- Sketch: The matching certificate bounds the record list and surgery count.
-- The remaining bounds are the executed indexed procedure's work accounting.
theorem CMGIndexedSpec.bound {C : CMGContext G c} {R Ar B : Finset (Fin n)}
    {out : CMGIndexedResult n} (h : CMGIndexedSpec C R Ar B out) : CMGIndexedBound m out := by
  obtain ⟨cert, hdata, hwork⟩ := h.matching
  exact ⟨hdata ▸ cert.size, hwork ▸ cert.surgery_bound, h.handles, h.skipped,
    h.pushes, h.pops, h.comparisons⟩

/-- Sparse state stores no dense analysis matrix. The count cell and history
length agree. Proof fields record mathematical bounds only. -/
structure CMGSparseState (C : CMGContext G c) where
  count : ℕ
  removed : Finset (Fin n)
  history : List (CMGIndexedResult n)
  removed_sub : removed ⊆ C.A
  count_eq : count = history.length
  bounded : ∀ r ∈ history, CMGIndexedBound m r

namespace CMGSparseState

variable {C : CMGContext G c}

/-- Initial removed set and history are empty. -/
def initial (C : CMGContext G c) : CMGSparseState C :=
  ⟨0, ∅, [], empty_subset _, rfl, by simp⟩

/-- The scalar replay uses only the stored matching-record sequences. -/
def records (s : CMGSparseState C) : List (List (Arc (Fin n))) :=
  s.history.map CMGIndexedResult.records

-- Sketch: The number of history lists equals the maintained round count.
theorem records_length (s : CMGSparseState C) : s.records.length = s.count := by
  simp [records, s.count_eq]

-- Sketch: Each stored sparse matching has at most m+2n records.
theorem records_bounded (s : CMGSparseState C) (es : List (Arc (Fin n))) (he : es ∈ s.records) :
    es.length ≤ m + 2 * n := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact (s.bounded r hr).size

/-- The mathematical matrix observation of a sparse state. -/
noncomputable def logical (s : CMGSparseState C) : CMGState C :=
  ⟨s.count, s.removed, historyMatrix C.padded s.records, s.removed_sub⟩

-- Sketch: Empty history represents the diagonal initial matrix.
theorem initial_logical (C : CMGContext G c) : (initial C).logical = CMGState.initial C := rfl

/-- Commit the fair cut and append the actual sparse matching result. -/
def advance (s : CMGSparseState C) {cut : RSTCut (Fin n)}
    (reply : CMGScalarReply C s.removed cut) : CMGSparseState C :=
  ⟨s.count + 1, s.removed ∪ trimB C.A reply.fair.S, s.history ++ [reply.data],
    union_subset s.removed_sub (filter_subset _ _), by simp [s.count_eq], by
      intro r hr
      rcases List.mem_append.mp hr with hp | hn
      · exact s.bounded r hp
      · have he := List.mem_singleton.mp hn
        subst r
        exact reply.valid.bound⟩

-- Sketch: The analysis history is a left fold of matrix updates. Appending
-- one record list applies exactly its symmetric matching.
theorem historyMatrix_append_one (d : Fin n → ℝ) (hs : List (List (Arc (Fin n))))
    (es : List (Arc (Fin n))) :
    historyMatrix d (hs ++ [es]) = fmUpdate d (historyMatrix d hs) (symMass es) := by
  simp [historyMatrix, List.foldl_append]

-- Sketch: The count and removed set updates agree with their dense
-- counterparts. The record-list append represents the exact matching update
-- by the matrix observation and the scalar-reply matching certificate.
theorem advance_logical (s : CMGSparseState C) {cut : RSTCut (Fin n)}
    (r : CMGScalarReply C s.removed cut) (σ : Fin n → Bool) (z : Fin n → ℝ)
    (hbal : ¬ C.balanced s.removed) (hz : z = fmProj C.padded s.logical.F σ)
    (hcut : cut = rstScalarCut (C.active s.removed) C.padded z) :
    (s.advance r).logical =
      s.logical.advance (r.toRound s.logical.F σ z s.removed_sub hbal hz hcut) := by
  have hR := r.toRound_removed s.logical.F σ z s.removed_sub hbal hz hcut
  have hM := r.toRound_matrix s.logical.F σ z s.removed_sub hbal hz hcut
  unfold logical CMGState.advance
  simp only [advance, records, List.map_append, List.map_cons, List.map_nil,
    historyMatrix_append_one, CMGState.mk.injEq]
  exact ⟨trivial, congrArg (s.removed ∪ ·) hR.symm,
    congrArg (fmUpdate C.padded s.logical.F) hM.symm⟩

end CMGSparseState

end BlockFlow.Approx
