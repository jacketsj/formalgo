import BlockFlow.Approx.CMGSparseMatching
import BlockFlow.Approx.CMGSparseWeights
import BlockFlow.Gen.Shortcut.Store.Decompose
import BlockFlow.Approx.CMGRoundModel

/-!
# Indexed matching data provider for a cut-matching round

Compute the restricted signed flow and its net-inflow table with one
edge scan. The explicit indexed shortcut algorithm decomposes those
imbalances. A record scan retains the required source fractions using
the prepared degree and supply tables. The output is sparse data and
the structural operation counters, with the dense matching used only
as a mathematical witness.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} (G : Digraph n m)

/-- The realized round matching and counted shortcut work. -/
structure CMGIndexedResult (n : ℕ) where
  records : List (Arc (Fin n))
  pairs : ℕ
  handles : ℕ
  skipped : ℕ
  pushes : ℕ
  pops : ℕ
  comparisons : ℕ

/-- Produce matching data using the prepared active and degree tables.
The net-inflow table is computed once by the incidence scan; each endpoint
record accesses only its own source fraction. -/
noncomputable def cmgIndexedRecords (A Ap Ar : Finset (Fin n)) (φ : ℝ)
    (S : Finset (Fin (n + 3))) (f : Fin (m + (n + (n + n))) → ℝ) (d : Fin n → ℝ) :
    Option (CMGIndexedResult n) := do
  let raw := roundRawFlow G A φ S f
  let imb := inflowScan G raw
  let supply := fun v => max (-imb v) 0
  let sink := fun v => max (imb v) 0
  let B := trimB A S
  let left := (Ap \ Ar) \ B
  let wanted := fun v => if v ∈ left then d v / 24 else 0
  let out ← decomposeIndexed G raw supply sink
  pure ⟨pruneRecords wanted supply out.records, out.pairs, out.handles,
    out.skipped, out.pushes, out.pops, out.comparisons⟩

variable {G} {c : Fin m → ℝ}

/-- A realized provider reply corresponds to a valid mathematical matching
and has a bounded number of abstract indexed operations and comparisons. -/
structure CMGIndexedSpec (C : CMGContext G c) (R Ar B : Finset (Fin n))
    (out : CMGIndexedResult n) : Prop where
  matching : ∃ cert : CMGSparseMatching C R Ar B, cert.records = out.records ∧ cert.work = out.pairs
  handles : out.handles ≤ m + 2 * n + 2 * out.pairs
  skipped : out.skipped ≤ 2 * (m + 2 * n) + 4 * out.pairs
  pushes : out.pushes ≤ n + 2 * out.pairs
  pops : out.pops ≤ out.pushes
  comparisons : out.comparisons ≤ (1 + 3 * (out.pushes + 1).log2) * out.pushes

-- Sketch: The incidence accumulator equals the net-inflow function.
-- Its positive and negative parts give the source and sink masses of
-- the actual indexed decomposition. Source pruning with the prepared
-- degree table is exactly the construction in the sparse matching theorem.
theorem cmgIndexedRecords_correct (C : CMGContext G c) (R Ar : Finset (Fin n))
    (d : Fin n → ℝ) (hd : d = C.weight) (fair : CMGFairReply C R Ar) :
    ∃ out, cmgIndexedRecords G C.A (C.active R) Ar C.φ fair.S fair.f d = some out ∧
      CMGIndexedSpec C R Ar (trimB C.A fair.S) out := by
  let raw := roundRawFlow G C.A C.φ fair.S fair.f
  let wanted := roundWanted G c C.Ptop C.A (C.active R) Ar (trimB C.A fair.S)
  obtain ⟨dec, hdec, hspec⟩ := decomposeIndexed_correct G raw
    (s := roundRawSource G raw) (t := roundRawSink G raw) (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) (roundRaw_balance G raw)
  let cert := cmg_sparseMatching_of_decomp C R Ar fair.setting dec.records dec.pairs
    hspec.decomposition
  let out : CMGIndexedResult n := ⟨pruneRecords wanted (roundRawSource G raw) dec.records,
    dec.pairs, dec.handles, dec.skipped, dec.pushes, dec.pops, dec.comparisons⟩
  have hcert : cert.records = out.records ∧ cert.work = out.pairs := by
    simp only [cert, cmg_sparseMatching_of_decomp, out]
    generalize_proofs hp
    rename_i hprune
    rcases hprune with ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨rfl, rfl⟩
  refine ⟨out, ?_, ⟨⟨cert, hcert.1, hcert.2⟩, hspec.handles, hspec.skipped, hspec.pushes,
    hspec.pops, hspec.comparisons⟩⟩
  have hsrc : (fun v => max (-inflowScan G raw v) 0) = roundRawSource G raw := by
    rw [inflowScan_eq]
    rfl
  have hsink : (fun v => max (inflowScan G raw v) 0) = roundRawSink G raw := by
    rw [inflowScan_eq]
    rfl
  have hwanted : (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then d v / 24 else 0) =
      wanted := by rw [hd]; rfl
  unfold cmgIndexedRecords
  change (decomposeIndexed G raw (fun v => max (-inflowScan G raw v) 0)
    (fun v => max (inflowScan G raw v) 0)).bind
      (fun dec => some ⟨pruneRecords (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then
        d v / 24 else 0) (fun v => max (-inflowScan G raw v) 0) dec.records,
        dec.pairs, dec.handles, dec.skipped, dec.pushes, dec.pops, dec.comparisons⟩) = some out
  rw [hsrc, hsink, hdec, hwanted]
  rfl

end BlockFlow.Approx
