import BlockFlow.Approx.CMGGreedyMatching
import BlockFlow.Approx.CMGRoundedStep

/-!
# Indexed greedy scalar provider

Use the same indexed decomposition as the sparse provider. Greedy
record pruning gives the same certificate and work-counter envelope
with arithmetic on a shared denominator.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen BlockFlow.Gen.Shortcut Finset

variable {n m : ℕ} (G : Digraph n m)

/-- Produce matching data using the prepared active and degree tables.
The net-inflow table is computed once by the incidence scan; each endpoint
record accesses only its own remaining source target. -/
noncomputable def cmgGreedyIndexedRecords (A Ap Ar : Finset (Fin n)) (φ : ℝ)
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
  pure ⟨greedyPrune wanted out.records, out.pairs, out.handles,
    out.skipped, out.pushes, out.pops, out.comparisons⟩

variable {G} {c : Fin m → ℝ}

-- Sketch: The incidence accumulator equals the net-inflow function.
-- Its positive and negative parts give the source and sink masses of
-- the actual indexed decomposition. Source pruning with the prepared
-- degree table is exactly the construction in the sparse matching theorem.
theorem cmgGreedyIndexedRecords_correct (C : CMGContext G c) (R Ar : Finset (Fin n))
    (d : Fin n → ℝ) (hd : d = C.weight) (fair : CMGFairReply C R Ar) :
    ∃ out, cmgGreedyIndexedRecords G C.A (C.active R) Ar C.φ fair.S fair.f d = some out ∧
      CMGIndexedSpec C R Ar (trimB C.A fair.S) out := by
  let raw := roundRawFlow G C.A C.φ fair.S fair.f
  let wanted := roundWanted G c C.Ptop C.A (C.active R) Ar (trimB C.A fair.S)
  obtain ⟨dec, hdec, hspec⟩ := decomposeIndexed_correct G raw
    (s := roundRawSource G raw) (t := roundRawSink G raw) (fun _ => le_max_right _ _)
    (fun _ => le_max_right _ _) (roundRaw_balance G raw)
  let cert := cmg_greedyMatching_of_decomp C R Ar fair.setting dec.records dec.pairs
    hspec.decomposition
  let out : CMGIndexedResult n := ⟨greedyPrune wanted dec.records,
    dec.pairs, dec.handles, dec.skipped, dec.pushes, dec.pops, dec.comparisons⟩
  have hcert : cert.records = out.records ∧ cert.work = out.pairs := by
    simp only [cert, cmg_greedyMatching_of_decomp, out]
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
  unfold cmgGreedyIndexedRecords
  change (decomposeIndexed G raw (fun v => max (-inflowScan G raw v) 0)
    (fun v => max (inflowScan G raw v) 0)).bind
      (fun dec => some ⟨greedyPrune (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then
        d v / 24 else 0) dec.records,
        dec.pairs, dec.handles, dec.skipped, dec.pushes, dec.pops, dec.comparisons⟩) = some out
  rw [hsrc, hsink, hdec, hwanted]
  rfl


/-- An executed scalar round. The indexed matching computation succeeds by
its correctness theorem, allowing extraction of its actual optional result. -/
noncomputable def cmgGreedyScalarReply (C : CMGContext G c) (p : CMGPrepared C)
    (oracle : CMGFairOracle C) (R : Finset (Fin n)) (z : Fin n → ℝ)
    (hRA : R ⊆ C.A) (hbal : ¬ C.balanced R) : CMGScalarReply C R (p.cut R z) :=
  let fair := oracle R (p.cut R z).right (p.cut_right_sub R z hRA hbal)
  let action := cmgGreedyIndexedRecords G C.A (p.active R) (p.cut R z).right
    C.φ fair.S fair.f p.weight
  let hs : ∃ out, action = some out ∧
      CMGIndexedSpec C R (p.cut R z).right (trimB C.A fair.S) out := by
    simpa only [action, p.active_eq] using
      cmgGreedyIndexedRecords_correct C R (p.cut R z).right p.weight p.weight_eq fair
  let success : action.isSome = true := by obtain ⟨out, he, _⟩ := hs; simp [he]
  let out := action.get success
  ⟨fair, out, by
    obtain ⟨res, he, hspec⟩ := hs
    rw [show out = res from Option.get_of_eq_some success he]
    exact hspec⟩


end BlockFlow.Approx
