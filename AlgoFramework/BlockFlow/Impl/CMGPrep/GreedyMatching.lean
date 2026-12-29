import BlockFlow.Impl.CMGPrep.Greedy

/-!
# Opaque greedy matching provider

The exact raw-flow restriction and indexed shortcut decomposition
are unchanged. Replace proportional pruning by a represented greedy
scan. The existing scalar reply contract is realized by this new
list of matching records.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen BlockFlow.Gen.Shortcut
open BlockFlow.Impl.Shortcut Finset

variable {A : Type} [Inhabited A] {n m : ℕ} (G : Digraph n m)

/-- One sparse matching from the fair-flow data and indexed masks. -/
def greedyMatchingM (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked left : Fin n → Bool)
    (d : Fin n → A) : Method (OpRet A) (Option (DecompositionReply A n)) := do
  let raw ← rawM G φ f blocked
  let dec ← BlockFlow.Impl.Shortcut.decompose G raw.flow raw.source raw.sink
  match dec with
  | none => pure none
  | some out =>
    let records ← greedyPruneM d left (out.records.take (m + 2 * n))
    pure (some {out with records := records})

/-- Scalar fee of a matching, excluding the separately provided fair answer. -/
def greedyMatchingFee (n m : ℕ) : ℕ :=
  (3 * m + 2 * n + 7) + (decomposeFee n m + (2 + n + (m + 2 * n) * 2))

-- Sketch: Count raw-flow preparation, harmonic-budgeted decomposition, and
-- the bounded prune visit. Optional failure requires no further questions.
theorem greedyMatchingM_within (φ : A) (f : Fin (m + (n + (n + n))) → A)
    (blocked left : Fin n → Bool) (d : Fin n → A) (hCost : ℕ) :
    (greedyMatchingM G φ f blocked left d).Within (opFee hCost) (greedyMatchingFee n m) := by
  unfold greedyMatchingM greedyMatchingFee
  refine (rawM_within G φ f blocked hCost).bind ?_
  intro raw
  refine (decompose_within G raw.flow raw.source raw.sink hCost).bind ?_
  intro dec
  cases dec with
  | none => exact Method.within_pure _ _
  | some out =>
    have h := greedyPruneM_within d left (out.records.take (m + 2 * n)) hCost
    have hl : (out.records.take (m + 2 * n)).length ≤ m + 2 * n := by simp
    exact ((h.mono (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hl) (2 + n))).bind (m := 0)
      (fun _ => Method.within_pure _ _))

variable {G} {c : Fin m → ℝ}

-- Sketch: Exact raw preparation evaluates the restricted signed flow and
-- terminal parts. Exact decomposition realizes the same indexed result,
-- whose certified live record count fits within the prune bound. The prune
-- mask identifies the desired source weighting, giving cmgGreedyIndexedRecords.
theorem greedyMatchingM_eval (C : CMGContext G c) (R Ar : Finset (Fin n))
    (fair : CMGFairReply C R Ar) (d : Fin n → ℝ)
    (blocked left : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB C.A fair.S))
    (hl : ∀ v, left v = decide (v ∈ (C.active R \ Ar) \ trimB C.A fair.S)) :
    (evalExact (greedyMatchingM G C.φ fair.f blocked left d)).map matchingInterpret =
      cmgGreedyIndexedRecords G C.A (C.active R) Ar C.φ fair.S fair.f d := by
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
  have hp := greedyPruneM_eval d left dec.records
  have hwanted : (fun v => if left v then d v / 24 else 0) =
      (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then d v / 24 else 0) := by
    funext v
    rw [hl]
    simp
  rw [hwanted] at hp
  have hr := rawM_eval G C.A C.φ fair.S fair.f blocked hb
  change evalExact (rawM G C.φ fair.f blocked) = RawReply.mk raw supply sink at hr
  unfold greedyMatchingM
  simp only [evalExact_bind, hr, he, htake, evalExact_pure, Option.map_some]
  simp only [cmgGreedyIndexedRecords, inflowScan_eq]
  change some (matchingInterpret { dec with records := evalExact (greedyPruneM d left dec.records) }) =
    (decomposeIndexed G raw supply sink).bind (fun out =>
      some ⟨greedyPrune (fun v => if v ∈ (C.active R \ Ar) \ trimB C.A fair.S then d v / 24 else 0)
        out.records, out.pairs, out.handles, out.skipped, out.pushes, out.pops, out.comparisons⟩)
  rw [← hdec]
  change some (CMGIndexedResult.mk ((evalExact (greedyPruneM d left dec.records)).map Record.arc)
      dec.pairs dec.handles dec.skipped dec.pushes dec.pops dec.comparisons) =
    some (CMGIndexedResult.mk (greedyPrune _ (dec.records.map Record.arc)) dec.pairs
      dec.handles dec.skipped dec.pushes dec.pops dec.comparisons)
  rw [hp]

-- Sketch: The linked result equals the mathematical sparse provider,
-- whose successful evaluation gives the matching certificate and all bounds.
theorem greedyMatchingM_correct (C : CMGContext G c) (R Ar : Finset (Fin n))
    (fair : CMGFairReply C R Ar) (d : Fin n → ℝ) (hd : d = C.weight)
    (blocked left : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB C.A fair.S))
    (hl : ∀ v, left v = decide (v ∈ (C.active R \ Ar) \ trimB C.A fair.S)) :
    ((greedyMatchingM G C.φ fair.f blocked left d).link exact).Ensures (fun out =>
      ∃ r, out = some r ∧ CMGIndexedSpec C R Ar (trimB C.A fair.S) (matchingInterpret r)) := by
  rw [link_exact_iff]
  obtain ⟨out, he, hs⟩ := cmgGreedyIndexedRecords_correct C R Ar d hd fair
  have h := greedyMatchingM_eval C R Ar fair d blocked left hb hl
  rw [he] at h
  cases hr : evalExact (greedyMatchingM G C.φ fair.f blocked left d) with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨r, rfl, h.symm ▸ hs⟩


end BlockFlow.Impl.CMGPrep
