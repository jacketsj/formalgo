import BlockFlow.Impl.CMGPrep.Raw
import BlockFlow.Impl.CMGPrep.Prune
import BlockFlow.Approx.CMGSparseProvider

/-!
# D12 scalar implementation of sparse round matching

Compute raw flow and terminal weights from a fair answer and indexed
masks, execute the opaque indexed decomposition, then prune the
endpoint records. The prune traversal uses the proved live-record
envelope. Exact linked replies already satisfy it, preserving all
matching records and measured operation counters.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen BlockFlow.Gen.Shortcut
open BlockFlow.Impl.Shortcut Finset

variable {A : Type} [Inhabited A] {n m : ℕ} (G : Digraph n m)

/-- One sparse matching from the fair-flow data and indexed masks. -/
def roundMatchingM (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked left : Fin n → Bool)
    (d : Fin n → A) : Method (OpRet A) (Option (DecompositionReply A n)) := do
  let raw ← rawM G φ f blocked
  let dec ← BlockFlow.Impl.Shortcut.decompose G raw.flow raw.source raw.sink
  match dec with
  | none => pure none
  | some out =>
    let records ← pruneM d raw.source left (out.records.take (m + 2 * n))
    pure (some {out with records := records})

/-- Scalar fee of a matching, excluding the separately provided fair answer. -/
def matchingFee (n m : ℕ) : ℕ :=
  (3 * m + 2 * n + 7) + (decomposeFee n m + (2 + (m + 2 * n) * 4))

-- Sketch: Count raw-flow preparation, harmonic-budgeted decomposition, and
-- the bounded prune visit. Optional failure requires no further questions.
theorem roundMatchingM_within (φ : A) (f : Fin (m + (n + (n + n))) → A)
    (blocked left : Fin n → Bool) (d : Fin n → A) (hCost : ℕ) :
    (roundMatchingM G φ f blocked left d).Within (opFee hCost) (matchingFee n m) := by
  unfold roundMatchingM matchingFee
  refine (rawM_within G φ f blocked hCost).bind ?_
  intro raw
  refine (decompose_within G raw.flow raw.source raw.sink hCost).bind ?_
  intro dec
  cases dec with
  | none => exact Method.within_pure _ _
  | some out =>
    have h := pruneM_within d raw.source left (out.records.take (m + 2 * n)) hCost
    have hl : (out.records.take (m + 2 * n)).length ≤ m + 2 * n := by simp
    exact ((h.mono (Nat.add_le_add_left (Nat.mul_le_mul_right 4 hl) 2)).bind (m := 0)
      (fun _ => Method.within_pure _ _))

/-- Interpret the returned matching data and counters. -/
def matchingInterpret (r : DecompositionReply ℝ n) : CMGIndexedResult n :=
  ⟨r.records.map Record.arc, r.pairs, r.handles, r.skipped, r.pushes, r.pops, r.comparisons⟩

variable {G} {c : Fin m → ℝ}

-- Sketch: Exact raw preparation evaluates the restricted signed flow and
-- terminal parts. Exact decomposition realizes the same indexed result,
-- whose certified live record count fits within the prune bound. The prune
-- mask identifies the desired source weighting, giving cmgIndexedRecords.
theorem roundMatchingM_eval (C : CMGContext G c) (R Ar : Finset (Fin n))
    (fair : CMGFairReply C R Ar) (d : Fin n → ℝ)
    (blocked left : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB C.A fair.S))
    (hl : ∀ v, left v = decide (v ∈ (C.active R \ Ar) \ trimB C.A fair.S)) :
    (evalExact (roundMatchingM G C.φ fair.f blocked left d)).map matchingInterpret =
      cmgIndexedRecords G C.A (C.active R) Ar C.φ fair.S fair.f d := by
  let raw := roundRawFlow G C.A C.φ fair.S fair.f
  let supply := roundRawSource G raw
  let sink := roundRawSink G raw
  have hs : ∀ v, 0 ≤ supply v := fun _ => le_max_right _ _
  have ht : ∀ v, 0 ≤ sink v := fun _ => le_max_right _ _
  have hdiv : ∀ v, G.inflow raw v = sink v - supply v := roundRaw_balance G raw
  obtain ⟨dec, he, hspec⟩ := evalExact_of_link (decompose_correct G raw hs ht hdiv)
  have hdec := decompose_eval G raw hs ht hdiv
  rw [he] at hdec
  change some dec.interpret = decomposeIndexed G raw supply sink at hdec
  have hsize := hspec.decomposition.size
  change (dec.records.map Record.arc).length ≤ m + 2 * n at hsize
  rw [List.length_map] at hsize
  have htake : dec.records.take (m + 2 * n) = dec.records := List.take_of_length_le hsize
  have hp := pruneM_eval d supply left hs dec.records
  have hwanted : (fun v => if left v then d v / 24 else 0) =
      (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then d v / 24 else 0) := by
    funext v
    rw [hl]
    simp
  rw [hwanted] at hp
  have hr := rawM_eval G C.A C.φ fair.S fair.f blocked hb
  change evalExact (rawM G C.φ fair.f blocked) = RawReply.mk raw supply sink at hr
  unfold roundMatchingM
  simp only [evalExact_bind, hr, he, htake, evalExact_pure, Option.map_some]
  simp only [cmgIndexedRecords, inflowScan_eq]
  change some (matchingInterpret { dec with records := evalExact (pruneM d supply left dec.records) }) =
    (decomposeIndexed G raw supply sink).bind (fun out =>
      some ⟨pruneRecords (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then d v / 24 else 0)
        supply out.records, out.pairs, out.handles, out.skipped, out.pushes, out.pops, out.comparisons⟩)
  rw [← hdec]
  change some (CMGIndexedResult.mk ((evalExact (pruneM d supply left dec.records)).map Record.arc)
      dec.pairs dec.handles dec.skipped dec.pushes dec.pops dec.comparisons) =
    some (CMGIndexedResult.mk (pruneRecords _ _ (dec.records.map Record.arc)) dec.pairs
      dec.handles dec.skipped dec.pushes dec.pops dec.comparisons)
  rw [hp]

-- Sketch: The linked result equals the mathematical sparse provider,
-- whose successful evaluation gives the matching certificate and all bounds.
theorem roundMatchingM_correct (C : CMGContext G c) (R Ar : Finset (Fin n))
    (fair : CMGFairReply C R Ar) (d : Fin n → ℝ) (hd : d = C.weight)
    (blocked left : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB C.A fair.S))
    (hl : ∀ v, left v = decide (v ∈ (C.active R \ Ar) \ trimB C.A fair.S)) :
    ((roundMatchingM G C.φ fair.f blocked left d).link exact).Ensures (fun out =>
      ∃ r, out = some r ∧ CMGIndexedSpec C R Ar (trimB C.A fair.S) (matchingInterpret r)) := by
  rw [link_exact_iff]
  obtain ⟨out, he, hs⟩ := cmgIndexedRecords_correct C R Ar d hd fair
  have h := roundMatchingM_eval C R Ar fair d blocked left hb hl
  rw [he] at h
  cases hr : evalExact (roundMatchingM G C.φ fair.f blocked left d) with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨r, rfl, h.symm ▸ hs⟩

end BlockFlow.Impl.CMGPrep
