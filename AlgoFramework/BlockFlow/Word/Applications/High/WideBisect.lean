import BlockFlow.Word.Applications.High.EvalTotal
import BlockFlow.Word.Program.Core

/-!
# Inner wide-VM Stage 1 (adaptive bisection) and Stage 2 (unconditional verifier) for `THigh`

Both regions run inside `MachineKit.Wide.machine` (`VM.region VM.binaryArithmetic`):
1. `highStage1Region`: runs `toSubCoreRegion` once, then executes `steps + 2` bisection
   iterations (`iter = 0` tests `lo / (2 * U)`, `iter = 1` tests `4 * hi / U`,
   `iter = 2 .. steps + 1` tests midpoint `(a + b) / 2`), calling `stage1_region`,
   `stage2_region`, and `evalTotalRegion` on disjoint tape slices.
2. `highStage2Region`: validates the bracket `2 * p * (b - a) ≤ a`, runs `stage2_region`
   on `(a, flow_a, price_a)` and `(b, flow_b, price_b)`, and (only if both accept) runs
   `evalTotalRegion` on both to verify `acc_a = 0 ∧ acc_b = 1` before emitting `y_tilde_b`.

Proves:
- Unconditional soundness (`highStage2_sound`): `(highStage2Fn ...).1 = 1 → HighInput.accepts x ...`.
- Unconditional Stage 2 cost bound (`highStage2_region`) on EVERY candidate `(flow_a, ..., price_b)`.
- Completeness & tight cost of Stage 1 on any good adaptive tape (`highStage1_good_run`).
- Combinatorial adaptive union bound (`adaptive_union_bound`) over `steps + 2` disjoint slices.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Scaling BlockFlow.Applications.Scaling.SmoothClip
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Linear-time list/record copy, slice, and empty-allocator helpers -/

private theorem sizeOK_default_parts' {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : FixedGrid.Parts) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hM, SizeOK.nat_iff.mpr hM⟩

private theorem sizeOK_default_edge' {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : ParsedEdge) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨⟨hM, hM⟩, ⟨⟨hM, hM⟩, ⟨hM, hM⟩, ⟨hM, hM⟩⟩, ⟨hM, hM⟩⟩

/-- Copy `List FixedGrid.Parts` in `O(xs.length + 1)`. -/
private abbrev CopyPartsState := Physical.Scan.State (List FixedGrid.Parts) (List FixedGrid.Parts)

private def copyPartsTick : CopyPartsState → CopyPartsState :=
  Physical.Scan.forwardTick (fun xs => xs.length)
    (fun xs acc i => acc.set i (xs.getD i default))

private noncomputable def copyPartsTickRegion : VerifiedRegion copyPartsTick :=
  ((verified_action(fun s : CopyPartsState =>
      (s.1.getD (s.1.length - s.2.2) default, s))).thenDo
    (verified_action(fun z : FixedGrid.Parts × CopyPartsState =>
      (z.2.1, z.2.2.1.set (z.2.1.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def copyPartsAllocWork (xs : List FixedGrid.Parts) : ℕ := xs.length + 2
private instance : Growth copyPartsAllocWork := by unfold copyPartsAllocWork; infer_instance

private theorem copyPartsAlloc_cost (xs : List FixedGrid.Parts) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : List FixedGrid.Parts => q.length)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl)).cost xs ≤ copyPartsAllocWork xs := by
  change xs.length + 1 + 1 ≤ xs.length + 2; omega

private noncomputable def copyPartsAlloc :
    VerifiedRegion (fun xs : List FixedGrid.Parts =>
      (xs, List.replicate xs.length (default : FixedGrid.Parts), xs.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : List FixedGrid.Parts => q.length)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl),
    copyPartsAllocWork, copyPartsAlloc_cost)

private noncomputable def copyPartsLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag copyPartsTick) :=
  squareScanRegion copyPartsTick copyPartsTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := List FixedGrid.Parts)
      (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := by
        have h := SizeOK.nat_iff.mp hRem
        by_contra h0; push Not at h0; have hM0 : M = 0 := Nat.le_zero.mp h0; subst hM0; simp at h
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hOut
        (SizeOK.widen (SizeOK.rowGet hP (sizeOK_default_parts' hMpos)) hsq),
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩)

noncomputable def copyPartsRegion : VerifiedRegion (fun xs : List FixedGrid.Parts => (xs, xs)) :=
  ((copyPartsAlloc.thenDo copyPartsLoop).thenDo
    (verified_action(fun s : CopyPartsState => (s.1, s.2.1)))).congr (fun xs => by
      dsimp only [Countdown.output, Physical.Scan.remaining, copyPartsTick]
      have h1 := Physical.Scan.forward_run (fun q : List FixedGrid.Parts => q.length)
        (fun q acc i => acc.set i (q.getD i default)) xs (List.replicate xs.length default) xs.length le_rfl
      rw [h1]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq]
      refine Prod.ext rfl ?_
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [List.getElem?_eq_getElem (by simpa using h2)])

theorem copyPartsRegion_cost_le (xs : List FixedGrid.Parts) :
    copyPartsRegion.plan.cost xs ≤ 5 * xs.length + 10 := by
  simp only [copyPartsRegion, copyPartsAlloc, copyPartsLoop, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, copyPartsAllocWork]
  change (xs.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag copyPartsTick
        copyPartsTickRegion.plan.cost (xs, List.replicate xs.length default, xs.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have ht : ∀ s : CopyPartsState, copyPartsTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [copyPartsTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc := scan_charge_le (f := copyPartsTick) (p := copyPartsTickRegion.plan.cost) (B := 2)
    xs.length (xs, List.replicate xs.length default, xs.length) (fun _ _ => ht _)
  omega

/-- Copy `List ℕ` in `O(xs.length + 1)`. -/
private abbrev CopyNatState := Physical.Scan.State (List ℕ) (List ℕ)

private def copyNatTick : CopyNatState → CopyNatState :=
  Physical.Scan.forwardTick (fun xs => xs.length) (fun xs acc i => acc.set i (xs.getD i 0))

private noncomputable def copyNatTickRegion : VerifiedRegion copyNatTick :=
  ((verified_action(fun s : CopyNatState => (s.1.getD (s.1.length - s.2.2) 0, s))).thenDo
    (verified_action(fun z : ℕ × CopyNatState =>
      (z.2.1, z.2.2.1.set (z.2.1.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def copyNatAllocWork (xs : List ℕ) : ℕ := xs.length + 2
private instance : Growth copyNatAllocWork := by unfold copyNatAllocWork; infer_instance

private theorem copyNatAlloc_cost (xs : List ℕ) :
    (((Algorithm.appendRowsNat (fun q : List ℕ => q.length) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl)).cost xs ≤ copyNatAllocWork xs := by
  change xs.length + 1 + 1 ≤ xs.length + 2; omega

private noncomputable def copyNatAlloc :
    VerifiedRegion (fun xs : List ℕ => (xs, List.replicate xs.length 0, xs.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsNat (fun q : List ℕ => q.length) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl),
    copyNatAllocWork, copyNatAlloc_cost)

private noncomputable def copyNatLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag copyNatTick) :=
  squareScanRegion copyNatTick copyNatTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := List ℕ)
      (A := List ℕ)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hlen, hmem⟩ := SizeOK.list_iff.mp hP
      obtain ⟨hol, hom⟩ := SizeOK.list_iff.mp hOut
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlen
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨by simpa using hol, fun v hv => ?_⟩,
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_set]
      split_ifs
      · set pos := s.1.length - s.2.2
        by_cases hlt : pos < s.1.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact lt_of_lt_of_le (hmem _ (List.getElem_mem hlt)) hsq
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact lt_of_lt_of_le hMpos hsq
      · exact hom _ (List.getElem_mem (by simpa using hidx)))

noncomputable def copyNatRegion : VerifiedRegion (fun xs : List ℕ => (xs, xs)) :=
  ((copyNatAlloc.thenDo copyNatLoop).thenDo
    (verified_action(fun s : CopyNatState => (s.1, s.2.1)))).congr (fun xs => by
      dsimp only [Countdown.output, Physical.Scan.remaining, copyNatTick]
      have h1 := Physical.Scan.forward_run (fun q : List ℕ => q.length)
        (fun q acc i => acc.set i (q.getD i 0)) xs (List.replicate xs.length 0) xs.length le_rfl
      rw [h1]
      simp only [Nat.sub_self, ← List.range_eq_range']
      change (xs, List.foldl (fun acc i => acc.set i (xs.getD i default))
        (List.replicate xs.length (default : ℕ)) (List.range xs.length)) = (xs, xs)
      rw [foldl_range_set_eq]
      refine Prod.ext rfl ?_
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [List.getElem?_eq_getElem (by simpa using h2)])

theorem copyNatRegion_cost_le (xs : List ℕ) :
    copyNatRegion.plan.cost xs ≤ 5 * xs.length + 10 := by
  simp only [copyNatRegion, copyNatAlloc, copyNatLoop, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, copyNatAllocWork]
  change (xs.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag copyNatTick
        copyNatTickRegion.plan.cost (xs, List.replicate xs.length 0, xs.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have ht : ∀ s : CopyNatState, copyNatTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [copyNatTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc := scan_charge_le (f := copyNatTick) (p := copyNatTickRegion.plan.cost) (B := 2)
    xs.length (xs, List.replicate xs.length 0, xs.length) (fun _ _ => ht _)
  omega

/-- Copy `List ParsedEdge` in `O(xs.length + 1)`. -/
private abbrev CopyEdgeState := Physical.Scan.State (List ParsedEdge) (List ParsedEdge)

private def copyEdgeTick : CopyEdgeState → CopyEdgeState :=
  Physical.Scan.forwardTick (fun xs => xs.length) (fun xs acc i => acc.set i (xs.getD i default))

set_option maxHeartbeats 600000 in
private noncomputable def copyEdgeTickRegion : VerifiedRegion copyEdgeTick :=
  ((verified_action(fun s : CopyEdgeState => (s.1.getD (s.1.length - s.2.2) default, s))).thenDo
    (verified_action(fun z : ParsedEdge × CopyEdgeState =>
      (z.2.1, z.2.2.1.set (z.2.1.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def copyEdgeAllocWork (xs : List ParsedEdge) : ℕ := xs.length + 2
private instance : Growth copyEdgeAllocWork := by unfold copyEdgeAllocWork; infer_instance

private theorem copyEdgeAlloc_cost (xs : List ParsedEdge) :
    (((Algorithm.appendRowsDefault ParsedEdge (fun q : List ParsedEdge => q.length)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl)).cost xs ≤ copyEdgeAllocWork xs := by
  change xs.length + 1 + 1 ≤ xs.length + 2; omega

private noncomputable def copyEdgeAlloc :
    VerifiedRegion (fun xs : List ParsedEdge =>
      (xs, List.replicate xs.length (default : ParsedEdge), xs.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault ParsedEdge (fun q : List ParsedEdge => q.length)).map
      (fun z => (z.1, z.2, z.1.length))).congr (fun _ => rfl),
    copyEdgeAllocWork, copyEdgeAlloc_cost)

private noncomputable def copyEdgeLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag copyEdgeTick) :=
  squareScanRegion copyEdgeTick copyEdgeTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := List ParsedEdge)
      (A := List ParsedEdge)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := by
        have h := SizeOK.nat_iff.mp hRem
        by_contra h0; push Not at h0; have hM0 : M = 0 := Nat.le_zero.mp h0; subst hM0; simp at h
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hOut
        (SizeOK.widen (SizeOK.rowGet hP (sizeOK_default_edge' hMpos)) hsq),
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩)

noncomputable def copyEdgeRegion : VerifiedRegion (fun xs : List ParsedEdge => (xs, xs)) :=
  ((copyEdgeAlloc.thenDo copyEdgeLoop).thenDo
    (verified_action(fun s : CopyEdgeState => (s.1, s.2.1)))).congr (fun xs => by
      dsimp only [Countdown.output, Physical.Scan.remaining, copyEdgeTick]
      have h1 := Physical.Scan.forward_run (fun q : List ParsedEdge => q.length)
        (fun q acc i => acc.set i (q.getD i default)) xs (List.replicate xs.length default) xs.length le_rfl
      rw [h1]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq]
      refine Prod.ext rfl ?_
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [List.getElem?_eq_getElem (by simpa using h2)])

theorem copyEdgeRegion_cost_le (xs : List ParsedEdge) :
    copyEdgeRegion.plan.cost xs ≤ 5 * xs.length + 10 := by
  simp only [copyEdgeRegion, copyEdgeAlloc, copyEdgeLoop, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, copyEdgeAllocWork]
  change (xs.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag copyEdgeTick
        copyEdgeTickRegion.plan.cost (xs, List.replicate xs.length default, xs.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have ht : ∀ s : CopyEdgeState, copyEdgeTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [copyEdgeTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc := scan_charge_le (f := copyEdgeTick) (p := copyEdgeTickRegion.plan.cost) (B := 2)
    xs.length (xs, List.replicate xs.length default, xs.length) (fun _ _ => ht _)
  omega

/-- Copy `ParsedCore` in `O(edges.length + demands.length + blocks.length + 1)`. -/
private abbrev CoreHead := ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ × ℕ)

noncomputable def copyParsedCoreRegion : VerifiedRegion (fun c : ParsedCore => (c, c)) :=
  ((((((verified_action(fun c : ParsedCore =>
      (c.2.2.2.1, ((c.1, c.2.1, c.2.2.1), c.2.2.2.2.1, c.2.2.2.2.2)))).thenDo
    (copyEdgeRegion.first (CoreHead × List FixedGrid.Parts × List ℕ))).thenDo
    (verified_action(fun z : (List ParsedEdge × List ParsedEdge) × (CoreHead × List FixedGrid.Parts × List ℕ) =>
      (z.2.2.1, (z.2.1, z.1, z.2.2.2))))).thenDo
    (copyPartsRegion.first (CoreHead × (List ParsedEdge × List ParsedEdge) × List ℕ))).thenDo
    (verified_action(fun z : (List FixedGrid.Parts × List FixedGrid.Parts) × (CoreHead × (List ParsedEdge × List ParsedEdge) × List ℕ) =>
      (z.2.2.2, (z.2.1, z.2.2.1, z.1))))).thenDo
    (copyNatRegion.first (CoreHead × (List ParsedEdge × List ParsedEdge) × (List FixedGrid.Parts × List FixedGrid.Parts)))).thenDo
    (verified_action(fun z : (List ℕ × List ℕ) × (CoreHead × (List ParsedEdge × List ParsedEdge) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      ((z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1.1, z.2.2.2.1, z.1.1),
       (z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1.2, z.2.2.2.2, z.1.2)))) |>.congr (fun _ => rfl)

theorem copyParsedCoreRegion_cost_le (c : ParsedCore) :
    copyParsedCoreRegion.plan.cost c ≤
      5 * (c.edges.length + c.demands.length + c.blocks.length) + 40 := by
  simp only [copyParsedCoreRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 := copyEdgeRegion_cost_le c.2.2.2.1
  have h2 := copyPartsRegion_cost_le c.2.2.2.2.1
  have h3 := copyNatRegion_cost_le c.2.2.2.2.2
  change 1 + copyEdgeRegion.plan.cost c.2.2.2.1 + 1 + copyPartsRegion.plan.cost c.2.2.2.2.1 +
    1 + copyNatRegion.plan.cost c.2.2.2.2.2 + 1 ≤ _
  dsimp only [ParsedCore.edges, ParsedCore.demands, ParsedCore.blocks]
  omega

/-- Copy `ParsedHigh` in `O(edges.length + demands.length + blocks.length + 1)`. -/
private abbrev HighHead := ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

noncomputable def copyParsedHighRegion : VerifiedRegion (fun h : ParsedHigh => (h, h)) :=
  ((((((verified_action(fun h : ParsedHigh =>
      (h.2.2.2.1, ((h.1, h.2.1, h.2.2.1), h.2.2.2.2.1, h.2.2.2.2.2)))).thenDo
    (copyEdgeRegion.first (HighHead × List FixedGrid.Parts × List ℕ))).thenDo
    (verified_action(fun z : (List ParsedEdge × List ParsedEdge) × (HighHead × List FixedGrid.Parts × List ℕ) =>
      (z.2.2.1, (z.2.1, z.1, z.2.2.2))))).thenDo
    (copyPartsRegion.first (HighHead × (List ParsedEdge × List ParsedEdge) × List ℕ))).thenDo
    (verified_action(fun z : (List FixedGrid.Parts × List FixedGrid.Parts) × (HighHead × (List ParsedEdge × List ParsedEdge) × List ℕ) =>
      (z.2.2.2, (z.2.1, z.2.2.1, z.1))))).thenDo
    (copyNatRegion.first (HighHead × (List ParsedEdge × List ParsedEdge) × (List FixedGrid.Parts × List FixedGrid.Parts)))).thenDo
    (verified_action(fun z : (List ℕ × List ℕ) × (HighHead × (List ParsedEdge × List ParsedEdge) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      ((z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1.1, z.2.2.2.1, z.1.1),
       (z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.2.2.1.2, z.2.2.2.2, z.1.2)))) |>.congr (fun _ => rfl)

theorem copyParsedHighRegion_cost_le (h : ParsedHigh) :
    copyParsedHighRegion.plan.cost h ≤
      5 * (h.edges.length + h.demands.length + h.blocks.length) + 40 := by
  simp only [copyParsedHighRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 := copyEdgeRegion_cost_le h.2.2.2.1
  have h2 := copyPartsRegion_cost_le h.2.2.2.2.1
  have h3 := copyNatRegion_cost_le h.2.2.2.2.2
  change 1 + copyEdgeRegion.plan.cost h.2.2.2.1 + 1 + copyPartsRegion.plan.cost h.2.2.2.2.1 +
    1 + copyNatRegion.plan.cost h.2.2.2.2.2 + 1 ≤ _
  dsimp only [ParsedHigh.edges, ParsedHigh.demands, ParsedHigh.blocks]
  omega

/-- Slice `xs[off .. off + len - 1]` linearly without copying `xs`, in `O(len + 1)`. -/
private abbrev SliceFrame := (ℕ × ℕ) × List ℕ
private abbrev SliceState := Physical.Scan.State SliceFrame (List ℕ)

private def sliceTick : SliceState → SliceState :=
  Physical.Scan.forwardTick (fun p => p.1.2)
    (fun p acc i => acc.set i (p.2.getD (p.1.1 + i) 0))

private noncomputable def sliceTickRegion : VerifiedRegion sliceTick :=
  ((verified_action(fun s : SliceState =>
      (s.1.2.getD (s.1.1.1 + (s.1.1.2 - s.2.2)) 0, s))).thenDo
    (verified_action(fun z : ℕ × SliceState =>
      (z.2.1, z.2.2.1.set (z.2.1.1.2 - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def sliceAllocWork (p : SliceFrame) : ℕ := p.1.2 + 2
private instance : Growth sliceAllocWork := by unfold sliceAllocWork; infer_instance

private theorem sliceAlloc_cost (p : SliceFrame) :
    (((Algorithm.appendRowsNat (fun q : SliceFrame => q.1.2) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.1.2))).congr (fun _ => rfl)).cost p ≤ sliceAllocWork p := by
  change p.1.2 + 1 + 1 ≤ p.1.2 + 2; omega

private noncomputable def sliceAllocRegion :
    VerifiedRegion (fun p : SliceFrame => (p, List.replicate p.1.2 0, p.1.2)) :=
  verified_bounded(
    ((Algorithm.appendRowsNat (fun q : SliceFrame => q.1.2) (fun _ => 0)).map
      (fun z => (z.1, z.2, z.1.1.2))).congr (fun _ => rfl),
    sliceAllocWork, sliceAlloc_cost)

private noncomputable def sliceLoopRegion :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag sliceTick) :=
  squareScanRegion sliceTick sliceTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := SliceFrame)
      (A := List ℕ)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨_, hXs⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hOut, hRem⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hlen, hmem⟩ := SizeOK.list_iff.mp hXs
      obtain ⟨hol, hom⟩ := SizeOK.list_iff.mp hOut
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hlen
      have hsq : M ≤ M * M + M := Envelope.square.covers M 0
      refine SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨by simpa using hol, fun v hv => ?_⟩,
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hRem))⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_set]
      split_ifs
      · set pos := s.1.1.1 + (s.1.1.2 - s.2.2)
        by_cases hlt : pos < s.1.2.length
        · rw [List.getD_eq_getElem _ _ hlt]; exact lt_of_lt_of_le (hmem _ (List.getElem_mem hlt)) hsq
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact lt_of_lt_of_le hMpos hsq
      · exact hom _ (List.getElem_mem (by simpa using hidx)))

def sliceTape (p : SliceFrame) : List ℕ × List ℕ :=
  (p.2, (List.range p.1.2).map (fun i => p.2.getD (p.1.1 + i) 0))

noncomputable def sliceTapeRegion : VerifiedRegion sliceTape :=
  ((sliceAllocRegion.thenDo sliceLoopRegion).thenDo
    (verified_action(fun s : SliceState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [sliceTape, Countdown.output, Physical.Scan.remaining, sliceTick]
      have h1 := Physical.Scan.forward_run (fun q : SliceFrame => q.1.2)
        (fun q acc i => acc.set i (q.2.getD (q.1.1 + i) 0)) p (List.replicate p.1.2 0) p.1.2 le_rfl
      rw [h1]
      simp only [Nat.sub_self, ← List.range_eq_range']
      change (p.2, List.foldl (fun acc i => acc.set i (p.2.getD (p.1.1 + i) default))
        (List.replicate p.1.2 (default : ℕ)) (List.range p.1.2)) = _
      rw [foldl_range_set_eq]
      rfl)

theorem sliceTapeRegion_cost_le (p : SliceFrame) :
    sliceTapeRegion.plan.cost p ≤ 5 * p.1.2 + 10 := by
  simp only [sliceTapeRegion, sliceAllocRegion, sliceLoopRegion, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, sliceAllocWork]
  change (p.1.2 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag sliceTick
        sliceTickRegion.plan.cost (p, List.replicate p.1.2 0, p.1.2) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have ht : ∀ s : SliceState, sliceTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [sliceTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]; omega
  have hc := scan_charge_le (f := sliceTick) (p := sliceTickRegion.plan.cost) (B := 2)
    p.1.2 (p, List.replicate p.1.2 0, p.1.2) (fun _ _ => ht _)
  omega

/-- Allocate `(0, 1, [], [])` in constant time `≤ 3`. -/
private def emptyOutAllocWork (_ : ℕ) : ℕ := 1
private instance : Growth emptyOutAllocWork := by unfold emptyOutAllocWork; infer_instance
private theorem emptyOutAlloc_cost (x : ℕ) :
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ => 0)).cost x ≤ emptyOutAllocWork x :=
  le_rfl

private noncomputable def emptyOutAlloc1 :
    VerifiedRegion (fun x : ℕ => (x, ([] : List FixedGrid.Parts))) :=
  verified_bounded(
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ => 0)).congr (fun _ => rfl),
    emptyOutAllocWork, emptyOutAlloc_cost)

private def emptyOutAlloc2Work (_ : ℕ × List FixedGrid.Parts) : ℕ := 1
private instance : Growth emptyOutAlloc2Work := by unfold emptyOutAlloc2Work; infer_instance
private theorem emptyOutAlloc2_cost (x : ℕ × List FixedGrid.Parts) :
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ × List FixedGrid.Parts => 0)).cost x ≤
      emptyOutAlloc2Work x := le_rfl

private noncomputable def emptyOutAlloc2 :
    VerifiedRegion (fun x : ℕ × List FixedGrid.Parts => (x, ([] : List FixedGrid.Parts))) :=
  verified_bounded(
    (Algorithm.appendRowsDefault FixedGrid.Parts (fun _ : ℕ × List FixedGrid.Parts => 0)).congr (fun _ => rfl),
    emptyOutAlloc2Work, emptyOutAlloc2_cost)

noncomputable def emptyOutputRegion {α : Type} [Layout α] [Code α ℕ] [Loader α]
    (dropToNat : VerifiedRegion (fun _ : α => (0 : ℕ))) :
    VerifiedRegion (fun _ : α => ((0, 1, [], []) : Word.Output)) :=
  (((dropToNat.thenDo emptyOutAlloc1).thenDo emptyOutAlloc2).thenDo
    (verified_action(fun z : (ℕ × List FixedGrid.Parts) × List FixedGrid.Parts =>
      ((0, 1, z.1.2, z.2) : Word.Output)))).congr (fun _ => rfl)

theorem emptyOutputRegion_cost {α : Type} [Layout α] [Code α ℕ] [Loader α]
    (dropToNat : VerifiedRegion (fun _ : α => (0 : ℕ))) (x : α) :
    (emptyOutputRegion dropToNat).plan.cost x = dropToNat.plan.cost x + 3 := by
  simp only [emptyOutputRegion, emptyOutAlloc1, emptyOutAlloc2,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, emptyOutAllocWork, emptyOutAlloc2Work]

/-- Compute `(h, h.toSubCore)` in `O(m + n + J + log p + 1)` without consuming `h`. -/
noncomputable def toSubCoreKeepRegion : VerifiedRegion (fun h : ParsedHigh => (h, h.toSubCore)) :=
  ((copyParsedHighRegion.thenDo (toSubCoreRegion.first ParsedHigh)).thenDo
    (verified_action(fun z : ParsedCore × ParsedHigh => (z.2, z.1)))).congr (fun _ => rfl)

theorem toSubCoreKeepRegion_cost_le (h : ParsedHigh) :
    toSubCoreKeepRegion.plan.cost h ≤
      12 * h.edges.length + 12 * h.demands.length + 12 * h.blocks.length +
        2 * (h.p + 1).log2 + 80 := by
  simp only [toSubCoreKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 := copyParsedHighRegion_cost_le h
  have h2 := toSubCoreRegion_cost_le h
  omega

/-! ## 2. Wide Stage 2: Unconditional bracket + dual + `EvalTotal` verifier -/

/-- Input to Stage 2 wide VM:
`(h, baseStore, (w, evalParams, twoPowSteps), (a_num, b_num), (flow_a, price_a), (flow_b, price_b))`. -/
abbrev HighStage2In :=
  ParsedHigh × CircuitStore × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) ×
    (ℕ × ℕ) × (List FixedGrid.Parts × List FixedGrid.Parts) ×
    (List FixedGrid.Parts × List FixedGrid.Parts)

def bracketValid (h : ParsedHigh) (twoPowSteps a_num b_num : ℕ) : Prop :=
  0 < twoPowSteps ∧ 0 < h.U ∧ 0 < a_num ∧ a_num ≤ b_num ∧
    2 * h.p * (b_num - a_num) ≤ a_num ∧
    h.lo * twoPowSteps ≤ a_num ∧ b_num ≤ 8 * h.hi * twoPowSteps

instance (h : ParsedHigh) (t a b : ℕ) : Decidable (bracketValid h t a b) := by
  unfold bracketValid; infer_instance

noncomputable def highStage2Fn (E : Evaluator ClipStore) (inp : HighStage2In) : Word.Output :=
  let h := inp.1
  let baseStore := inp.2.1
  let w := inp.2.2.1.1
  let evalParams := inp.2.2.1.2.1
  let twoPowSteps := inp.2.2.1.2.2
  let a_num := inp.2.2.2.1.1
  let b_num := inp.2.2.2.1.2
  let candA := inp.2.2.2.2.1
  let candB := inp.2.2.2.2.2
  if bracketValid h twoPowSteps a_num b_num then
    let r_den := 2 * h.U * twoPowSteps
    let subCore := h.toSubCore
    let y_a := stage2Fn E (subCore, w, (baseStore, (h.p, a_num, r_den)), candA.1, candA.2)
    let y_b := stage2Fn E (subCore, w, (baseStore, (h.p, b_num, r_den)), candB.1, candB.2)
    if y_a.1 = 1 ∧ y_b.1 = 1 then
      let ea := evalTotalFn E (h, (baseStore, (h.p, a_num, r_den)), evalParams, y_a)
      let eb := evalTotalFn E (ea.1, (ea.2.1.1, (h.p, b_num, r_den)), evalParams, y_b)
      if ea.2.2.1 = 0 ∧ eb.2.2.1 = 1 then eb.2.2.2.2 else (0, 1, [], [])
    else (0, 1, [], [])
  else (0, 1, [], [])

private abbrev S2EvalIn :=
  ParsedHigh × CircuitStore × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Word.Output × Word.Output

private noncomputable def highStage2EvalBranch (E : Evaluator ClipStore) :
    VerifiedRegion (fun z : S2EvalIn =>
      let h := z.1
      let bs := z.2.1
      let ep := z.2.2.1
      let abr := z.2.2.2.1
      let y_a := z.2.2.2.2.1
      let y_b := z.2.2.2.2.2
      let ea := evalTotalFn E (h, (bs, (h.p, abr.1, abr.2.2)), ep, y_a)
      let eb := evalTotalFn E (ea.1, (ea.2.1.1, (h.p, abr.2.1, abr.2.2)), ep, y_b)
      if ea.2.2.1 = 0 ∧ eb.2.2.1 = 1 then eb.2.2.2.2 else (0, 1, [], [])) :=
  let stepA : VerifiedRegion (fun z : S2EvalIn =>
      let ea := evalTotalFn E (z.1, (z.2.1, (z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2)), z.2.2.1, z.2.2.2.2.1)
      ((ea.1, (ea.2.1.1, (z.1.p, z.2.2.2.1.2.1, z.2.2.2.1.2.2)), z.2.2.1, z.2.2.2.2.2), ea.2.2.1)) :=
    (((verified_action(fun z : S2EvalIn =>
        ((z.1, (z.2.1, (z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2)), z.2.2.1, z.2.2.2.2.1),
         (z.1.p, z.2.2.2.1.2.1, z.2.2.2.1.2.2, z.2.2.1, z.2.2.2.2.2)))).thenDo
      ((evalTotalRegion E).first (ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ) × Word.Output))).thenDo
      (verified_action(fun w : EvalTotalOut × (ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ) × Word.Output) =>
        ((w.1.1, (w.1.2.1.1, (w.2.1, w.2.2.1, w.2.2.2.1)), w.2.2.2.2.1, w.2.2.2.2.2),
         w.1.2.2.1)))).congr (fun _ => rfl)
  let stepB : VerifiedRegion (fun z : S2EvalIn =>
      let ea := evalTotalFn E (z.1, (z.2.1, (z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2)), z.2.2.1, z.2.2.2.2.1)
      let eb := evalTotalFn E (ea.1, (ea.2.1.1, (z.1.p, z.2.2.2.1.2.1, z.2.2.2.1.2.2)), z.2.2.1, z.2.2.2.2.2)
      ((if ea.2.2.1 = 0 ∧ eb.2.2.1 = 1 then 1 else 0), eb.2.2.2.2)) :=
    ((stepA.thenDo ((evalTotalRegion E).first ℕ)).thenDo
      (verified_action(fun w : EvalTotalOut × ℕ =>
        (if w.2 = 0 ∧ w.1.2.2.1 = 1 then 1 else 0, w.1.2.2.2.2)))).congr (fun _ => rfl)
  (stepB.thenDo
    (VerifiedRegion.branch (fun w : ℕ × Word.Output => w.1 = 1)
      (compile_checked_probe(fun w : ℕ × Word.Output => w.1 = 1))
      (verified_action(fun w : ℕ × Word.Output => w.2))
      (emptyOutputRegion (verified_moving_action(fun _ : ℕ × Word.Output => (0 : ℕ)))))).congr (fun z => by
        dsimp only
        by_cases hcond : (evalTotalFn E (z.1, (z.2.1, z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2), z.2.2.1, z.2.2.2.2.1)).2.2.1 = 0 ∧
            (evalTotalFn E ((evalTotalFn E (z.1, (z.2.1, z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2), z.2.2.1, z.2.2.2.2.1)).1,
              ((evalTotalFn E (z.1, (z.2.1, z.1.p, z.2.2.2.1.1, z.2.2.2.1.2.2), z.2.2.1, z.2.2.2.2.1)).2.1.1,
                z.1.p, z.2.2.2.1.2.1, z.2.2.2.1.2.2), z.2.2.1, z.2.2.2.2.2)).2.2.1 = 1
        · simp [hcond]
        · simp [hcond])

set_option maxHeartbeats 2000000 in
private noncomputable def highStage2ValidBranch (E : Evaluator ClipStore)
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    VerifiedRegion (fun inp : HighStage2In =>
      let h := inp.1
      let bs := inp.2.1
      let w := inp.2.2.1.1
      let ep := inp.2.2.1.2.1
      let tps := inp.2.2.1.2.2
      let a_num := inp.2.2.2.1.1
      let b_num := inp.2.2.2.1.2
      let r_den := 2 * h.U * tps
      let subCore := h.toSubCore
      let y_a := stage2Fn E (subCore, w, (bs, (h.p, a_num, r_den)), inp.2.2.2.2.1.1, inp.2.2.2.2.1.2)
      let y_b := stage2Fn E (subCore, w, (bs, (h.p, b_num, r_den)), inp.2.2.2.2.2.1, inp.2.2.2.2.2.2)
      if y_a.1 = 1 ∧ y_b.1 = 1 then
        let ea := evalTotalFn E (h, (bs, (h.p, a_num, r_den)), ep, y_a)
        let eb := evalTotalFn E (ea.1, (ea.2.1.1, (h.p, b_num, r_den)), ep, y_b)
        if ea.2.2.1 = 0 ∧ eb.2.2.1 = 1 then eb.2.2.2.2 else (0, 1, [], [])
      else (0, 1, [], [])) :=
  let prepSub := toSubCoreKeepRegion.first
    (CircuitStore × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
      (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts))
  let dupSub :=
    ((verified_action(fun z : (ParsedHigh × ParsedCore) ×
        (CircuitStore × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
          (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      (z.1.2, (z.1.1, z.2)))).thenDo
    (copyParsedCoreRegion.first
      (ParsedHigh × CircuitStore × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
        (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts))))
  let dupCS1 :=
    ((verified_action(fun z : (ParsedCore × ParsedCore) ×
        (ParsedHigh × CircuitStore × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
          (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      (z.2.2.1, (z.1, z.2.1, z.2.2.2)))).thenDo
    (copyCS.first
      ((ParsedCore × ParsedCore) × ParsedHigh × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
        (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts))))
  let dupCS2 :=
    ((verified_action(fun z : (CircuitStore × CircuitStore) ×
        ((ParsedCore × ParsedCore) × ParsedHigh × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) ×
          (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      (z.1.2, (z.1.1, z.2)))).thenDo
    (copyCS.first
      (CircuitStore × (ParsedCore × ParsedCore) × ParsedHigh × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) ×
        (ℕ × ℕ) × (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts))))
  let runA :=
    ((verified_action(fun z : (CircuitStore × CircuitStore) ×
        (CircuitStore × (ParsedCore × ParsedCore) × ParsedHigh × (Program.WideSeeds × (ℕ × ℕ × ℕ) × ℕ) ×
          (ℕ × ℕ) × (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts)) =>
      let h := z.2.2.2.1
      let w := z.2.2.2.2.1.1
      let ep := z.2.2.2.2.1.2.1
      let tps := z.2.2.2.2.1.2.2
      let a_num := z.2.2.2.2.2.1.1
      let b_num := z.2.2.2.2.2.1.2
      let r_den := 2 * h.U * tps
      let candA := z.2.2.2.2.2.2.1
      let candB := z.2.2.2.2.2.2.2
      ((z.2.2.1.1, w, (z.2.1, (h.p, a_num, r_den)), candA.1, candA.2),
       (z.2.2.1.2, w, (z.1.1, (h.p, b_num, r_den)), candB.1, candB.2),
       (h, z.1.2, ep, (a_num, b_num, r_den))))).thenDo
    (R2.first (Stage2Input ClipStore × (ParsedHigh × CircuitStore × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))))
  let runB :=
    ((verified_action(fun z : Word.Output × (Stage2Input ClipStore ×
        (ParsedHigh × CircuitStore × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) =>
      (z.2.1, (z.2.2, z.1)))).thenDo
    (R2.first ((ParsedHigh × CircuitStore × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × Word.Output)))
  let checkBoth :=
    ((verified_action(fun z : Word.Output × ((ParsedHigh × CircuitStore × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × Word.Output) =>
      ((if z.2.2.1 = 1 ∧ z.1.1 = 1 then 1 else 0),
       (z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2, z.2.2, z.1)))).thenDo
    (VerifiedRegion.branch (fun w : ℕ × S2EvalIn => w.1 = 1)
      (compile_checked_probe(fun w : ℕ × S2EvalIn => w.1 = 1))
      ((verified_action(fun w : ℕ × S2EvalIn => w.2)).thenDo (highStage2EvalBranch E))
      (emptyOutputRegion (verified_moving_action(fun _ : ℕ × S2EvalIn => (0 : ℕ))))))
  ((((((prepSub.thenDo dupSub).thenDo dupCS1).thenDo dupCS2).thenDo runA).thenDo runB).thenDo checkBoth).congr
    (fun inp => by
      dsimp only
      split_ifs <;> simp_all)

/-- Compiled Stage 2 wide verifier region with UNCONDITIONAL cost bound. -/
noncomputable def highStage2Region (E : Evaluator ClipStore)
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    VerifiedRegion (highStage2Fn E) :=
  ((verified_action(fun inp : HighStage2In =>
      (if bracketValid inp.1 inp.2.2.1.2.2 inp.2.2.2.1.1 inp.2.2.2.1.2 then 1 else 0, inp))).thenDo
    (VerifiedRegion.branch (fun z : ℕ × HighStage2In => z.1 = 1)
      (compile_checked_probe(fun z : ℕ × HighStage2In => z.1 = 1))
      ((verified_action(fun z : ℕ × HighStage2In => z.2)).thenDo (highStage2ValidBranch E R2 copyCS))
      (emptyOutputRegion (verified_moving_action(fun _ : ℕ × HighStage2In => (0 : ℕ)))))).congr (fun inp => by
        unfold highStage2Fn
        by_cases hb : bracketValid inp.1 inp.2.2.1.2.2 inp.2.2.2.1.1 inp.2.2.2.1.2 <;> simp [hb])

private theorem stage2Fn_denom {Store : Type}
    [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (ci : CoreInstance Store) (hm : 1 ≤ ci.net.m)
    (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
    (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
    (hRcurv : ci.L ≤ Rpub)
    (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
    (a_hier A_setup C_w : ℕ) (w : WideSeeds)
    (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
    (flowOut priceW : List Parts)
    (h1 : (stage2Fn E (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).1 = 1) :
    (stage2Fn E (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2.1 =
      exitGrid (ci.toParsed Rpub) w := by
  obtain ⟨_, _, num, _, hnum, _⟩ := collapse_spec ci.net.graph hm
  have hready := wideCheckPrep_ready E ci hm Rpub hR2 hRdims hRcurv hE a_hier A_setup C_w w hw
    flowOut priceW num hnum
  unfold stage2Fn replyToOutput at h1 ⊢
  split_ifs at h1 ⊢ with hf
  · change (Exit.exitRun E (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW))).2.2.2.2 = _
    dsimp only [Exit.exitRun]
    change Exit.μ (wideCheckPrep (ci.toParsed Rpub, w, ci.store, flowOut, priceW)).2 = _
    unfold Exit.μ
    rw [hready.2.1]
    rfl

/-- Unconditional soundness and output magnitude bound of `highStage2Fn`. -/
theorem highStage2_sound (E : Evaluator ClipStore) (x : HighInput) (hm : 1 ≤ x.1.m)
    (a_hier A_setup C_w W_ext A_clip : ℕ) (w : WideSeeds) (b_eval W_eval twoPowSteps : ℕ)
    (a_num b_num : ℕ) (candA candB : List FixedGrid.Parts × List FixedGrid.Parts)
    (hWext_p : x.1.p ≤ 2 ^ W_ext)
    (hWext_r : max (8 * x.1.hi) (2 * x.1.U) * twoPowSteps ≤ 2 ^ W_ext)
    (hE : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
      Implements E
        (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
        (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den))
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
        (clipWork A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
        (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p))
    (hw : SeedsValid a_hier A_setup C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w)
    (hb1 : 1 ≤ b_eval)
    (hW0 : max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ Precision.scale b_eval) :
    let inp : HighStage2In :=
      (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData,
       (w, (b_eval, Precision.scale b_eval, W_eval), twoPowSteps), (a_num, b_num), candA, candB)
    let out := highStage2Fn E inp
    (out.1 = 1 → HighInput.accepts x out) ∧
    (out.1 = 1 →
      out.2.1 = interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ∧
      out.2.2.1.length = x.1.m ∧
      out.2.2.2 = [] ∧
      ∀ q ∈ out.2.2.1, q.1 ≤ x.1.U * out.2.1 ∧ q.2 ≤ x.1.U * out.2.1) := by
  intro inp out
  set h := ParsedHigh.ofHighData x.1
  set bs := highCircuitStore x.1.toCircData
  set r_den := 2 * h.U * twoPowSteps
  have hsub_eq : h.toSubCore = (ParsedHigh.ofHighData x.1).toSubCore := rfl
  by_cases hbr : bracketValid h twoPowSteps a_num b_num
  · obtain ⟨htps, hUpos, ha_pos, hab, hratio, hlo_a, hb_hi⟩ := hbr
    have hrden_pos : 0 < r_den := by dsimp only [r_den]; positivity
    have hUeq : h.U = x.1.U := rfl
    have hpeq : h.p = x.1.p := rfl
    have hloeq : h.lo = x.1.lo := rfl
    have hhieq : h.hi = x.1.hi := rfl
    have hra_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (a_num : ℝ) / r_den := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hrden_pos)]
      have h1 : (x.1.lo * twoPowSteps : ℕ) ≤ a_num := hlo_a
      have h2 : (x.1.lo : ℝ) * twoPowSteps ≤ a_num := by exact_mod_cast h1
      have h3 : (r_den : ℝ) = 2 * (x.1.U : ℝ) * twoPowSteps := by
        dsimp only [r_den]; rw [hUeq]; push_cast; rfl
      rw [h3]
      nlinarith only [h2, (show (0 : ℝ) < x.1.U from x.2.shape.net.U_pos)]
    have hrb_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (b_num : ℝ) / r_den :=
      hra_lo.trans (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))
    have ha_le : a_num ≤ 2 ^ W_ext := by
      have h1 : a_num ≤ 8 * x.1.hi * twoPowSteps := hab.trans hb_hi
      have h2 : 8 * x.1.hi * twoPowSteps ≤ max (8 * x.1.hi) (2 * x.1.U) * twoPowSteps :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      exact h1.trans (h2.trans hWext_r)
    have hb_le : b_num ≤ 2 ^ W_ext := by
      have h2 : 8 * x.1.hi * twoPowSteps ≤ max (8 * x.1.hi) (2 * x.1.U) * twoPowSteps :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      exact hb_hi.trans (h2.trans hWext_r)
    have hrd_le : r_den ≤ 2 ^ W_ext := by
      have h2 : 2 * x.1.U * twoPowSteps ≤ max (8 * x.1.hi) (2 * x.1.U) * twoPowSteps :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      exact h2.trans hWext_r
    have hb_pos : 0 < b_num := lt_of_lt_of_le ha_pos hab
    set ciA := highSubCore x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    set ciB := highSubCore x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hparseA : ciA.toParsed h.subR = h.toSubCore :=
      highSubCore_toParsed x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    have hparseB : ciB.toParsed h.subR = h.toSubCore :=
      highSubCore_toParsed x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hdimsA := highSubCore_dims x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    have hdimsB := highSubCore_dims x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hEA : Implements E ciA.family ciA.store ciA.κ ciA.W₀ ciA.queryWork ciA.queryExp :=
      hE a_num r_den ha_pos hrden_pos ha_le hrd_le
    have hEB : Implements E ciB.family ciB.store ciB.κ ciB.W₀ ciB.queryWork ciB.queryExp :=
      hE b_num r_den hb_pos hrden_pos hb_le hrd_le
    set y_a := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, a_num, r_den)), candA.1, candA.2)
    set y_b := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b_num, r_den)), candB.1, candB.2)
    by_cases hyab : y_a.1 = 1 ∧ y_b.1 = 1
    · have hya_eq : y_a = stage2Fn E (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2) := by
        rw [hparseA]; rfl
      have hyb_eq : y_b = stage2Fn E (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2) := by
        rw [hparseB]; rfl
      have hflagA : Exit.flag (Exit.exitRun E
          (wideCheckPrep (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2))).2 = 1 := by
        have h1 := hyab.1; rw [hya_eq] at h1
        unfold stage2Fn replyToOutput at h1
        by_cases hf : (Exit.exitRun E (wideCheckPrep (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2))).2.1 = 1
        · exact hf
        · simp [hf] at h1
      have hflagB : Exit.flag (Exit.exitRun E
          (wideCheckPrep (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2))).2 = 1 := by
        have h1 := hyab.2; rw [hyb_eq] at h1
        unfold stage2Fn replyToOutput at h1
        by_cases hf : (Exit.exitRun E (wideCheckPrep (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2))).2.1 = 1
        · exact hf
        · simp [hf] at h1
      have hdualA : AcceptsDual ciA.inst ciA.net.ε ciA.net.δ y_a := by
        rw [hya_eq]
        exact stage2_sound E ciA hm h.subR hdimsA.1 hdimsA.2.1 hdimsA.2.2 hEA
          a_hier A_setup C_w w hw candA.1 candA.2 hflagA
      have hdualB : AcceptsDual ciB.inst ciB.net.ε ciB.net.δ y_b := by
        rw [hyb_eq]
        exact stage2_sound E ciB hm h.subR hdimsB.1 hdimsB.2.1 hdimsB.2.2 hEB
          a_hier A_setup C_w w hw candB.1 candB.2 hflagB
      have hdenA : y_a.2.1 = highSubU x.1 * w.B ^ 120 := by
        rw [hya_eq]
        have hd := stage2Fn_denom E ciA hm h.subR hdimsA.1 hdimsA.2.1 hdimsA.2.2 hEA
          a_hier A_setup C_w w hw candA.1 candA.2 (hya_eq ▸ hyab.1)
        exact hd
      have hdenB : y_b.2.1 = highSubU x.1 * w.B ^ 120 := by
        rw [hyb_eq]
        have hd := stage2Fn_denom E ciB hm h.subR hdimsB.1 hdimsB.2.1 hdimsB.2.2 hEB
          a_hier A_setup C_w w hw candB.1 candB.2 (hyb_eq ▸ hyab.2)
        exact hd
      have hfeasA : x.1.toNetData.Feasible y_a.flow :=
        (highSubNet_feasible_iff x.1 (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le) _).mp
          hdualA.2.2.2.1
      have hfeasB : x.1.toNetData.Feasible y_b.flow :=
        (highSubNet_feasible_iff x.1 (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le) _).mp
          hdualB.2.2.2.1
      have hgoodA := highSubCore_acceptsDual_to_approxGood x a_num r_den ha_pos hrden_pos hra_lo
        W_ext A_clip y_a hdualA
      have hgoodB := highSubCore_acceptsDual_to_approxGood x b_num r_den hb_pos hrden_pos hrb_lo
        W_ext A_clip y_b hdualB
      have hevalA := evalTotal_spec E x a_num r_den _ _ _ _ b_eval W_eval y_a
        ha_pos hrden_pos hra_lo hEA hdualA.1 hfeasA hb1 hW0 (hdenA ▸ hW_load) hb_κ hb_K
      have hevalB := evalTotal_spec E x b_num r_den _ _ _ _ b_eval W_eval y_b
        hb_pos hrden_pos hrb_lo hEB hdualB.1 hfeasB hb1 hW0 (hdenB ▸ hW_load) hb_κ hb_K
      set ea := evalTotalFn E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)
      have hea_pres := evalTotal_preserves E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)
      set eb := evalTotalFn E (h, (bs, (x.1.p, b_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_b)
      have hout_eq : out = if ea.2.2.1 = 0 ∧ eb.2.2.1 = 1 then eb.2.2.2.2 else (0, 1, [], []) := by
        dsimp only [out, highStage2Fn, inp]
        rw [if_pos ⟨htps, hUpos, ha_pos, hab, hratio, hlo_a, hb_hi⟩]
        change (if y_a.1 = 1 ∧ y_b.1 = 1 then _ else (0, 1, [], [])) = _
        rw [if_pos hyab]
        have h1 : ea.1 = h := hea_pres.1
        have h2 : ea.2.1.1 = bs := congrArg Prod.fst hea_pres.2
        change (if ea.2.2.1 = 0 ∧ (evalTotalFn E (ea.1, (ea.2.1.1, (x.1.p, b_num, r_den)),
            (b_eval, Precision.scale b_eval, W_eval), y_b)).2.2.1 = 1 then
          (evalTotalFn E (ea.1, (ea.2.1.1, (x.1.p, b_num, r_den)),
            (b_eval, Precision.scale b_eval, W_eval), y_b)).2.2.2.2 else (0, 1, [], [])) = _
        rw [h1, h2]
      by_cases hab_acc : ea.2.2.1 = 0 ∧ eb.2.2.1 = 1
      · rw [if_pos hab_acc] at hout_eq
        have hflB := evalTotal_flow E x (bs, (x.1.p, b_num, r_den)) (b_eval, Precision.scale b_eval, W_eval) y_b hdualB.1
        have hva_gt : 1 / 2 < real b_eval ea.2.2.2.1 := by
          by_contra! hle
          have h1 : ea.2.2.1 = 1 := hevalA.2.2.1.mpr hle
          exact absurd (hab_acc.1.symm.trans h1) (by decide)
        have hvb_le : real b_eval eb.2.2.2.1 ≤ 1 / 2 := hevalB.2.2.1.mp hab_acc.2
        have hra_pos : (0 : ℝ) < (a_num : ℝ) / r_den := div_pos (by exact_mod_cast ha_pos) (by exact_mod_cast hrden_pos)
        have hrb_pos : (0 : ℝ) < (b_num : ℝ) / r_den := div_pos (by exact_mod_cast hb_pos) (by exact_mod_cast hrden_pos)
        have hrb_le_ratio : ((b_num : ℝ) / r_den) / ((a_num : ℝ) / r_den) ≤ 1 + 1 / (2 * (x.1.p : ℝ)) := by
          rw [div_le_iff₀ hra_pos]
          have hp_pos : (0 : ℝ) < x.1.p := by exact_mod_cast (show 0 < x.1.p by have := x.2.exponent; omega)
          have h1 : 2 * x.1.p * (b_num - a_num) ≤ a_num := hratio
          have h2 : 2 * (x.1.p : ℝ) * ((b_num : ℝ) - a_num) ≤ a_num := by
            have hsub : ((b_num - a_num : ℕ) : ℝ) = (b_num : ℝ) - a_num := Nat.cast_sub hab
            rw [← hsub]; exact_mod_cast h1
          have hrdR : (0 : ℝ) < r_den := by exact_mod_cast hrden_pos
          rw [div_le_iff₀ hrdR]
          have h3 : (b_num : ℝ) ≤ (1 + 1 / (2 * (x.1.p : ℝ))) * a_num := by
            have h4 : (b_num : ℝ) - a_num ≤ (a_num : ℝ) / (2 * (x.1.p : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have : (1 + 1 / (2 * (x.1.p : ℝ))) * a_num = a_num + a_num / (2 * (x.1.p : ℝ)) := by ring
            linarith
          calc (b_num : ℝ) ≤ (1 + 1 / (2 * (x.1.p : ℝ))) * a_num := h3
            _ = (1 + 1 / (2 * (x.1.p : ℝ))) * ((a_num : ℝ) / r_den) * r_den := by field_simp [hrdR.ne']
        have hsound := approx_bisect_sound x hra_pos hrb_pos hrb_le_ratio hgoodA hgoodB hevalA.2.1 hevalB.2.1 hva_gt hvb_le
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · rw [hout_eq]
          refine ⟨hflB.2.2.1, hflB.2.2.2.1, ?_, fun g hg => ?_⟩
          · rw [hflB.2.2.2.2]; exact hgoodB.1
          · rw [hflB.2.2.2.2, add_zero]; exact hsound g hg
        · rw [hout_eq]
          refine ⟨by rw [hflB.2.1, hdenB], hflB.2.2.2.1, rfl, fun q hq => ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
          have hi_m : i < x.1.m := by rw [← hflB.2.2.2.1]; exact hi
          set e : Fin x.1.m := ⟨i, hi_m⟩
          have hq_norm : eb.2.2.2.2.2.2.1[i] = FixedGrid.normalize (eb.2.2.2.2.2.2.1[i]) := by
            have hmem_norm : ∀ p ∈ eb.2.2.2.2.2.2.1, p = FixedGrid.normalize p := by
              intro p hp
              dsimp only [eb, evalTotalFn, interiorizeFlows, accumLoads] at hp
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
              unfold intFlowEntry FixedGrid.normalize
              ext <;> dsimp only <;> omega
            exact hmem_norm _ (List.getElem_mem hi)
          have hraw_q : FixedGrid.raw (eb.2.2.2.2.2.2.1[i]) =
              (eb.2.2.2.2.2.1 : ℝ) * interiorFlow x.1 y_b.flow e := by
            have heq := congrFun hflB.2.2.2.2 e
            unfold Output.flow readNumber at heq
            rw [List.getD_eq_getElem _ _ hi] at heq
            have hDpos : (eb.2.2.2.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast hflB.2.2.1.ne'
            change (eb.2.2.2.2.2.2.1[i].1 : ℝ) - eb.2.2.2.2.2.2.1[i].2 = _
            have hmul := (div_eq_iff hDpos).mp heq
            change (eb.2.2.2.2.2.2.1[i].1 : ℝ) - eb.2.2.2.2.2.2.1[i].2 =
              interiorFlow x.1 y_b.flow e * (eb.2.2.2.2.2.1 : ℝ) at hmul
            rw [hmul, mul_comm]
          have hmag : (FixedGrid.magnitude (eb.2.2.2.2.2.2.1[i]) : ℝ) =
              |(eb.2.2.2.2.2.1 : ℝ) * interiorFlow x.1 y_b.flow e| := by
            rw [← hraw_q]
            set q := eb.2.2.2.2.2.2.1[i]
            have hqn : q = FixedGrid.normalize q := hq_norm
            have hzero : q.1 = 0 ∨ q.2 = 0 := by
              have h1 := congrArg Prod.fst hqn
              have h2 := congrArg Prod.snd hqn
              dsimp only [FixedGrid.normalize] at h1 h2
              omega
            rcases hzero with hq1 | hq2
            · unfold FixedGrid.magnitude FixedGrid.raw
              rw [hq1]; simp [abs_neg]
            · unfold FixedGrid.magnitude FixedGrid.raw
              rw [hq2]; simp
          have hfl_abs : |interiorFlow x.1 y_b.flow e| ≤ x.1.U := by
            rw [abs_le]
            have hlo_e : -(x.1.U : ℝ) ≤ x.1.val (x.1.lower e) := by
              unfold NetData.val; rw [le_div_iff₀ x.2.shape.net.U_pos]
              have hsm := x.2.shape.net.lower_small e
              have h1 : (-(x.1.U ^ 2 : ℕ) : ℤ) ≤ x.1.lower e := by unfold NetData.Small at hsm; omega
              have h2 : -((x.1.U : ℝ) ^ 2) ≤ (x.1.lower e : ℝ) := by exact_mod_cast h1
              nlinarith only [h2]
            have hhi_e : x.1.val (x.1.upper e) ≤ x.1.U := by
              unfold NetData.val; rw [div_le_iff₀ x.2.shape.net.U_pos]
              have hsm := x.2.shape.net.upper_small e
              have h1 : x.1.upper e ≤ (x.1.U ^ 2 : ℕ) := by unfold NetData.Small at hsm; omega
              have h2 : (x.1.upper e : ℝ) ≤ (x.1.U : ℝ) ^ 2 := by exact_mod_cast h1
              nlinarith only [h2]
            exact ⟨by linarith [(hgoodB.1.1 e).1], by linarith [(hgoodB.1.1 e).2]⟩
          have hmag_le : FixedGrid.magnitude (eb.2.2.2.2.2.2.1[i]) ≤ x.1.U * eb.2.2.2.2.2.1 := by
            have h1 : (FixedGrid.magnitude (eb.2.2.2.2.2.2.1[i]) : ℝ) ≤ (x.1.U * eb.2.2.2.2.2.1 : ℕ) := by
              rw [hmag, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              push_cast
              have := mul_le_mul_of_nonneg_left hfl_abs (Nat.cast_nonneg eb.2.2.2.2.2.1)
              linarith
            exact_mod_cast h1
          unfold FixedGrid.magnitude at hmag_le
          omega
      · rw [if_neg hab_acc] at hout_eq
        refine ⟨fun h1 => by rw [hout_eq] at h1; simp at h1,
                fun h1 => by rw [hout_eq] at h1; simp at h1⟩
    · have hout0 : out = (0, 1, [], []) := by
        dsimp only [out, highStage2Fn, inp]
        rw [if_pos ⟨htps, hUpos, ha_pos, hab, hratio, hlo_a, hb_hi⟩]
        change (if y_a.1 = 1 ∧ y_b.1 = 1 then _ else (0, 1, [], [])) = _
        rw [if_neg hyab]
      refine ⟨fun h1 => by rw [hout0] at h1; simp at h1,
              fun h1 => by rw [hout0] at h1; simp at h1⟩
  · have hout0 : out = (0, 1, [], []) := by
      dsimp only [out, highStage2Fn, inp]; rw [if_neg hbr]
    refine ⟨fun h1 => by rw [hout0] at h1; simp at h1,
            fun h1 => by rw [hout0] at h1; simp at h1⟩

set_option maxHeartbeats 1200000 in
/-- Unconditional cost bound of `highStage2Region` on ANY candidate `(a_num, b_num, candA, candB)`
(using `stage2_region`'s unconditional cost bound and `evalTotal_spec` when both Stage 2 checks
accept). -/
theorem highStage2_cost_le (E : Evaluator ClipStore)
    (R2 : VerifiedRegion (stage2Fn E)) (C2 e2 : ℕ)
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s)))
    (hR2 : ∀ (ci : CoreInstance ClipStore) (hm : 1 ≤ ci.net.m)
      (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
      (hRdims : ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rpub)
      (hRcurv : ci.L ≤ Rpub)
      (hE : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp)
      (a_hier A_setup C_w : ℕ) (w : WideSeeds)
      (hw : SeedsValid a_hier A_setup C_w Rpub ci.κ ci.W₀ w)
      (flowOut priceW : List Parts) (T_q : ℕ),
      (∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum → ci.queryWork W b ≤ T_q) →
      R2.plan.cost (ci.toParsed Rpub, w, ci.store, flowOut, priceW) ≤
        C2 * (ci.net.n + ci.net.m + ci.J + ci.K * (1 + T_q) +
          flowOut.length + priceW.length + 1) * w.smallSum ^ e2)
    (x : HighInput) (hm : 1 ≤ x.1.m)
    (a_hier A_setup C_w W_ext A_clip : ℕ) (w : WideSeeds) (b_eval W_eval twoPowSteps : ℕ)
    (a_num b_num : ℕ) (candA candB : List FixedGrid.Parts × List FixedGrid.Parts)
    (hWext_r : max (8 * x.1.hi) (2 * x.1.U) * twoPowSteps ≤ 2 ^ W_ext)
    (hE : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
      Implements E
        (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
        (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den))
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
        (clipWork A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
        (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p))
    (hw : SeedsValid a_hier A_setup C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w)
    (hb1 : 1 ≤ b_eval)
    (hW0 : max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ Precision.scale b_eval)
    (T_q : ℕ)
    (hTq : ∀ W b, W ≤ C2 * w.smallSum → b ≤ C2 * w.smallSum →
      clipWork A_clip x.1.size (blockArity x.1.block)
        (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W b ≤ T_q)
    (T_eval : ℕ)
    (hTeval : clipWork A_clip x.1.size (blockArity x.1.block)
      (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval ≤ T_eval) :
    let inp : HighStage2In :=
      (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData,
       (w, (b_eval, Precision.scale b_eval, W_eval), twoPowSteps), (a_num, b_num), candA, candB)
    (highStage2Region E R2 copyCS).plan.cost inp ≤
      2 * C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) +
        candA.1.length + candA.2.length + candB.1.length + candB.2.length + 1) * w.smallSum ^ e2 +
      2 * copyCS.plan.cost (highCircuitStore x.1.toCircData) +
      40 * x.1.m + 20 * x.1.n + 70 * x.1.J +
      2 * x.1.K * (T_eval + 10 * b_eval + 70) + 2 * (x.1.p + 1).log2 + 500 := by
  intro inp
  set h := ParsedHigh.ofHighData x.1
  set bs := highCircuitStore x.1.toCircData
  have hlen_e : h.edges.length = x.1.m := by simp [h, ParsedHigh.ofHighData, ParsedHigh.edges]
  have hlen_d : h.demands.length = x.1.n := by simp [h, ParsedHigh.ofHighData, ParsedHigh.demands]
  have hlen_b : h.blocks.length = x.1.J := by simp [h, ParsedHigh.ofHighData, ParsedHigh.blocks]
  have hsub_e : h.toSubCore.edges.length = x.1.m := by
    simp [ParsedHigh.toSubCore, ParsedCore.edges, hlen_e]
  have hsub_d : h.toSubCore.demands.length = x.1.n := by
    simp [ParsedHigh.toSubCore, ParsedCore.demands, hlen_d]
  have hsub_b : h.toSubCore.blocks.length = x.1.J := by
    simp [ParsedHigh.toSubCore, ParsedCore.blocks, hlen_b]
  simp only [highStage2Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost, emptyOutputRegion_cost]
  dsimp only [inp]
  by_cases hbr : bracketValid (ParsedHigh.ofHighData x.1) twoPowSteps a_num b_num
  · rw [if_pos hbr]
    simp only [ite_true]
    obtain ⟨htps, hUpos, ha_pos, hab, _, hlo_a, hb_hi⟩ := hbr
    set r_den := 2 * h.U * twoPowSteps
    have hrden_pos : 0 < r_den := by dsimp only [r_den]; positivity
    have hb_pos : 0 < b_num := lt_of_lt_of_le ha_pos hab
    have hra_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (a_num : ℝ) / r_den := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hrden_pos)]
      have h2 : (x.1.lo : ℝ) * twoPowSteps ≤ a_num := by exact_mod_cast hlo_a
      have h3 : (r_den : ℝ) = 2 * (x.1.U : ℝ) * twoPowSteps := by
        dsimp only [r_den]; change ((2 * x.1.U * twoPowSteps : ℕ) : ℝ) = _; push_cast; rfl
      rw [h3]; nlinarith only [h2, (show (0 : ℝ) < x.1.U from x.2.shape.net.U_pos)]
    have hrb_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (b_num : ℝ) / r_den :=
      hra_lo.trans (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))
    have ha_le : a_num ≤ 2 ^ W_ext :=
      (hab.trans hb_hi).trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hWext_r)
    have hb_le : b_num ≤ 2 ^ W_ext :=
      hb_hi.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hWext_r)
    have hrd_le : r_den ≤ 2 ^ W_ext :=
      (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hWext_r
    set ciA := highSubCore x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    set ciB := highSubCore x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hparseA : ciA.toParsed h.subR = h.toSubCore :=
      highSubCore_toParsed x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    have hparseB : ciB.toParsed h.subR = h.toSubCore :=
      highSubCore_toParsed x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hdimsA := highSubCore_dims x a_num r_den ha_pos hrden_pos hra_lo W_ext A_clip
    have hdimsB := highSubCore_dims x b_num r_den hb_pos hrden_pos hrb_lo W_ext A_clip
    have hEA : Implements E ciA.family ciA.store ciA.κ ciA.W₀ ciA.queryWork ciA.queryExp :=
      hE a_num r_den ha_pos hrden_pos ha_le hrd_le
    have hEB : Implements E ciB.family ciB.store ciB.κ ciB.W₀ ciB.queryWork ciB.queryExp :=
      hE b_num r_den hb_pos hrden_pos hb_le hrd_le
    have hcost_R2A : R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, a_num, r_den)), candA.1, candA.2) ≤
        C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) + candA.1.length + candA.2.length + 1) *
          w.smallSum ^ e2 := by
      have h1 := hR2 ciA hm h.subR hdimsA.1 hdimsA.2.1 hdimsA.2.2 hEA a_hier A_setup C_w w hw
        candA.1 candA.2 T_q hTq
      rw [hparseA] at h1
      exact h1
    have hcost_R2B : R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, b_num, r_den)), candB.1, candB.2) ≤
        C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) + candB.1.length + candB.2.length + 1) *
          w.smallSum ^ e2 := by
      have h1 := hR2 ciB hm h.subR hdimsB.1 hdimsB.2.1 hdimsB.2.2 hEB a_hier A_setup C_w w hw
        candB.1 candB.2 T_q hTq
      rw [hparseB] at h1
      exact h1
    have hcost_R2_sum :
        R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, a_num, r_den)), candA.1, candA.2) +
        R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, b_num, r_den)), candB.1, candB.2) ≤
        2 * C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) +
          candA.1.length + candA.2.length + candB.1.length + candB.2.length + 1) * w.smallSum ^ e2 := by
      set B_base := x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) + 1
      have hA2 : C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) + candA.1.length + candA.2.length + 1) *
          w.smallSum ^ e2 ≤
          C2 * (B_base + candA.1.length + candA.2.length + candB.1.length + candB.2.length) *
            w.smallSum ^ e2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [B_base]; omega))
      have hB2 : C2 * (x.1.n + x.1.m + x.1.J + x.1.K * (1 + T_q) + candB.1.length + candB.2.length + 1) *
          w.smallSum ^ e2 ≤
          C2 * (B_base + candA.1.length + candA.2.length + candB.1.length + candB.2.length) *
            w.smallSum ^ e2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp only [B_base]; omega))
      have hsum := Nat.add_le_add (hcost_R2A.trans hA2) (hcost_R2B.trans hB2)
      refine hsum.trans (le_of_eq ?_)
      dsimp only [B_base]; ring
    have hcost_prep := toSubCoreKeepRegion_cost_le h
    rw [hlen_e, hlen_d, hlen_b] at hcost_prep
    have hcost_dup := copyParsedCoreRegion_cost_le h.toSubCore
    rw [hsub_e, hsub_d, hsub_b] at hcost_dup
    simp only [highStage2ValidBranch, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
      emptyOutputRegion_cost]
    set y_a := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, a_num, r_den)), candA.1, candA.2)
    set y_b := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b_num, r_den)), candB.1, candB.2)
    have hpeq : h.p = x.1.p := rfl
    have hUeq : h.U = x.1.U := rfl
    have hrdeq : r_den = 2 * x.1.U * twoPowSteps := rfl
    rw [hpeq, hUeq]
    by_cases hyab : y_a.1 = 1 ∧ y_b.1 = 1
    · have hyab1 : (if y_a.1 = 1 ∧ y_b.1 = 1 then 1 else 0) = 1 := if_pos hyab
      rw [show (if (stage2Fn E ((ParsedHigh.ofHighData x.1).toSubCore, w,
            (highCircuitStore x.1.toCircData, x.1.p, a_num, 2 * x.1.U * twoPowSteps), candA.1, candA.2)).1 = 1 ∧
          (stage2Fn E ((ParsedHigh.ofHighData x.1).toSubCore, w,
            (highCircuitStore x.1.toCircData, x.1.p, b_num, 2 * x.1.U * twoPowSteps), candB.1, candB.2)).1 = 1
          then 1 else 0) = 1 from hyab1]
      simp only [ite_true]
      have hya_eq : y_a = stage2Fn E (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2) := by
        rw [hparseA]; rfl
      have hyb_eq : y_b = stage2Fn E (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2) := by
        rw [hparseB]; rfl
      have hflagA : Exit.flag (Exit.exitRun E
          (wideCheckPrep (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2))).2 = 1 := by
        have h1 := hyab.1; rw [hya_eq] at h1
        unfold stage2Fn replyToOutput at h1
        by_cases hf : (Exit.exitRun E (wideCheckPrep (ciA.toParsed h.subR, w, ciA.store, candA.1, candA.2))).2.1 = 1
        · exact hf
        · simp [hf] at h1
      have hflagB : Exit.flag (Exit.exitRun E
          (wideCheckPrep (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2))).2 = 1 := by
        have h1 := hyab.2; rw [hyb_eq] at h1
        unfold stage2Fn replyToOutput at h1
        by_cases hf : (Exit.exitRun E (wideCheckPrep (ciB.toParsed h.subR, w, ciB.store, candB.1, candB.2))).2.1 = 1
        · exact hf
        · simp [hf] at h1
      have hdualA : AcceptsDual ciA.inst ciA.net.ε ciA.net.δ y_a := by
        rw [hya_eq]
        exact stage2_sound E ciA hm h.subR hdimsA.1 hdimsA.2.1 hdimsA.2.2 hEA
          a_hier A_setup C_w w hw candA.1 candA.2 hflagA
      have hdualB : AcceptsDual ciB.inst ciB.net.ε ciB.net.δ y_b := by
        rw [hyb_eq]
        exact stage2_sound E ciB hm h.subR hdimsB.1 hdimsB.2.1 hdimsB.2.2 hEB
          a_hier A_setup C_w w hw candB.1 candB.2 hflagB
      have hdenA : y_a.2.1 = highSubU x.1 * w.B ^ 120 := by
        rw [hya_eq]
        exact stage2Fn_denom E ciA hm h.subR hdimsA.1 hdimsA.2.1 hdimsA.2.2 hEA
          a_hier A_setup C_w w hw candA.1 candA.2 (hya_eq ▸ hyab.1)
      have hdenB : y_b.2.1 = highSubU x.1 * w.B ^ 120 := by
        rw [hyb_eq]
        exact stage2Fn_denom E ciB hm h.subR hdimsB.1 hdimsB.2.1 hdimsB.2.2 hEB
          a_hier A_setup C_w w hw candB.1 candB.2 (hyb_eq ▸ hyab.2)
      have hfeasA : x.1.toNetData.Feasible y_a.flow :=
        (highSubNet_feasible_iff x.1 (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le) _).mp
          hdualA.2.2.2.1
      have hfeasB : x.1.toNetData.Feasible y_b.flow :=
        (highSubNet_feasible_iff x.1 (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le) _).mp
          hdualB.2.2.2.1
      have hevalA := (evalTotal_spec E x a_num r_den _ _ _ _ b_eval W_eval y_a
        ha_pos hrden_pos hra_lo hEA hdualA.1 hfeasA hb1 hW0 (hdenA ▸ hW_load) hb_κ hb_K).2.2.2
      have hevalB := (evalTotal_spec E x b_num r_den _ _ _ _ b_eval W_eval y_b
        hb_pos hrden_pos hrb_lo hEB hdualB.1 hfeasB hb1 hW0 (hdenB ▸ hW_load) hb_κ hb_K).2.2.2
      have hea_pres := evalTotal_preserves E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)
      have hK_le : x.1.K * (clipWork A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval + 10 * b_eval + 70) ≤
          x.1.K * (T_eval + 10 * b_eval + 70) :=
        Nat.mul_le_mul_left x.1.K (by omega)
      have heA_le : (evalTotalRegion E).plan.cost
          (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a) ≤
          10 * x.1.m + 22 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 120 := by
        have h1 : (evalTotalRegion E).plan.cost
            (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a) ≤
            10 * x.1.m + 22 * x.1.J + x.1.K * (clipWork A_clip x.1.size (blockArity x.1.block)
              (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval + 10 * b_eval + 70) + 120 :=
          hevalA
        omega
      have heB_le : (evalTotalRegion E).plan.cost
          ((evalTotalFn E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)).1,
           ((evalTotalFn E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)).2.1.1,
            (x.1.p, b_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_b) ≤
          10 * x.1.m + 22 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 120 := by
        have h1p : (evalTotalFn E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)).1 = h :=
          hea_pres.1
        have h2p : (evalTotalFn E (h, (bs, (x.1.p, a_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_a)).2.1.1 = bs :=
          congrArg Prod.fst hea_pres.2
        rw [h1p, h2p]
        have h1 : (evalTotalRegion E).plan.cost
            (h, (bs, (x.1.p, b_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y_b) ≤
            10 * x.1.m + 22 * x.1.J + x.1.K * (clipWork A_clip x.1.size (blockArity x.1.block)
              (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval + 10 * b_eval + 70) + 120 :=
          hevalB
        omega
      simp only [highStage2EvalBranch, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
        emptyOutputRegion_cost]
      rw [hpeq] at hcost_prep
      rw [hrdeq] at hcost_R2_sum heA_le heB_le
      dsimp only [h, bs, y_a, y_b] at hcost_prep hcost_dup hcost_R2_sum heA_le heB_le ⊢
      rw [hrdeq] at heA_le heB_le
      have hpeq2 : (ParsedHigh.ofHighData x.1).p = x.1.p := rfl
      rw [hpeq2]
      have h2K : 2 * x.1.K * (T_eval + 10 * b_eval + 70) = 2 * (x.1.K * (T_eval + 10 * b_eval + 70)) := by ring
      rw [h2K]
      split_ifs <;> omega
    · have hyab0 : (if y_a.1 = 1 ∧ y_b.1 = 1 then 1 else 0) = 0 := if_neg hyab
      rw [show (if (stage2Fn E ((ParsedHigh.ofHighData x.1).toSubCore, w,
            (highCircuitStore x.1.toCircData, x.1.p, a_num, 2 * x.1.U * twoPowSteps), candA.1, candA.2)).1 = 1 ∧
          (stage2Fn E ((ParsedHigh.ofHighData x.1).toSubCore, w,
            (highCircuitStore x.1.toCircData, x.1.p, b_num, 2 * x.1.U * twoPowSteps), candB.1, candB.2)).1 = 1
          then 1 else 0) = 0 from hyab0]
      rw [if_neg (by decide : (0 : ℕ) ≠ 1)]
      rw [hpeq] at hcost_prep
      rw [hrdeq] at hcost_R2_sum
      dsimp only [h, bs] at hcost_prep hcost_dup hcost_R2_sum ⊢
      omega
  · rw [if_neg hbr]
    rw [if_neg (by decide : (0 : ℕ) ≠ 1)]
    omega

/-! ## 3. Wide Stage 1: Adaptive bisection producer -/

/-- Stage 1 wide seeds: `(w, (b_eval, S_eval, W_eval), (steps, twoPowSteps, tapeSlice))`. -/
abbrev HighStage1Seeds :=
  Program.WideSeeds × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Input to Stage 1 wide VM. -/
abbrev HighStage1In :=
  ParsedHigh × CircuitStore × HighStage1Seeds × List ℕ

/-- Output of Stage 1 wide VM:
`(okFlag, (a_num, b_num), (flow_a, price_a), (flow_b, price_b))`. -/
abbrev HighStage1Out :=
  ℕ × (ℕ × ℕ) × (List FixedGrid.Parts × List FixedGrid.Parts) ×
    (List FixedGrid.Parts × List FixedGrid.Parts)

/-- Fixed read-only state carried through every probe in Stage 1. -/
abbrev ProbeFixed :=
  ParsedHigh × ParsedCore × CircuitStore × HighStage1Seeds × List ℕ

/-- Input to a single adaptive probe: `(fixedState, (r_num, probeIndex))`. -/
abbrev ProbeIn := ProbeFixed × (ℕ × ℕ)

/-- Output of a single adaptive probe: `(fixedState, (probeOk, accFlag, (flowCand, priceCand)))`. -/
abbrev ProbeOut :=
  ProbeFixed × (ℕ × ℕ × (List FixedGrid.Parts × List FixedGrid.Parts))

/-- Single probe function at `(r_num, idx)`: runs `stage1Fn`, `stage2Fn`, and `evalTotalFn`,
preserving the fixed state `(h, subCore, bs, seeds, xs)`. -/
noncomputable def highProbeFn (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (inp : ProbeIn) : ProbeOut :=
  let h := inp.1.1
  let subCore := inp.1.2.1
  let bs := inp.1.2.2.1
  let seeds := inp.1.2.2.2.1
  let xs := inp.1.2.2.2.2
  let w := seeds.1
  let ep := seeds.2.1
  let tps := seeds.2.2.2.1
  let tslice := seeds.2.2.2.2
  let r_num := inp.2.1
  let idx := inp.2.2
  let r_den := 2 * h.U * tps
  let slice := (sliceTape ((idx * tslice, tslice), xs)).2
  let out1 := stage1Fn E setupBuild (subCore, w, (bs, (h.p, r_num, r_den)), slice)
  let cand : List FixedGrid.Parts × List FixedGrid.Parts := (out1.2.2.1, out1.2.2.2.1)
  let y2 := stage2Fn E (subCore, w, (bs, (h.p, r_num, r_den)), cand.1, cand.2)
  let ev := evalTotalFn E (h, (bs, (h.p, r_num, r_den)), ep, y2)
  ((ev.1, subCore, ev.2.1.1, seeds, xs),
   (if out1.1 = 1 ∧ y2.1 = 1 then 1 else 0, ev.2.2.1, cand))

theorem highProbe_preserves (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (inp : ProbeIn) :
    (highProbeFn E setupBuild inp).1 = inp.1 := by
  dsimp only [highProbeFn]
  have hp := evalTotal_preserves E
    (inp.1.1, (inp.1.2.2.1, (inp.1.1.p, inp.2.1, 2 * inp.1.1.U * inp.1.2.2.2.1.2.2.2.1)),
     inp.1.2.2.2.1.2.1,
     stage2Fn E (inp.1.2.1, inp.1.2.2.2.1.1,
       (inp.1.2.2.1, (inp.1.1.p, inp.2.1, 2 * inp.1.1.U * inp.1.2.2.2.1.2.2.2.1)),
       (stage1Fn E setupBuild (inp.1.2.1, inp.1.2.2.2.1.1,
         (inp.1.2.2.1, (inp.1.1.p, inp.2.1, 2 * inp.1.1.U * inp.1.2.2.2.1.2.2.2.1)),
         (sliceTape ((inp.2.2 * inp.1.2.2.2.1.2.2.2.2, inp.1.2.2.2.1.2.2.2.2), inp.1.2.2.2.2)).2)).2.2.1,
       (stage1Fn E setupBuild (inp.1.2.1, inp.1.2.2.2.1.1,
         (inp.1.2.2.1, (inp.1.1.p, inp.2.1, 2 * inp.1.1.U * inp.1.2.2.2.1.2.2.2.1)),
         (sliceTape ((inp.2.2 * inp.1.2.2.2.1.2.2.2.2, inp.1.2.2.2.1.2.2.2.2), inp.1.2.2.2.2)).2)).2.2.2.1))
  rw [hp.1, congrArg Prod.fst hp.2]

private abbrev CandPair := List FixedGrid.Parts × List FixedGrid.Parts

private noncomputable def copyCandPairRegion : VerifiedRegion (fun c : CandPair => (c, c)) :=
  (((copyPartsRegion.first (List FixedGrid.Parts)).thenDo
    (verified_action(fun z : (List FixedGrid.Parts × List FixedGrid.Parts) × List FixedGrid.Parts =>
      (z.2, z.1)))).thenDo
    ((copyPartsRegion.first (List FixedGrid.Parts × List FixedGrid.Parts)).thenDo
      (verified_action(fun z : (List FixedGrid.Parts × List FixedGrid.Parts) × (List FixedGrid.Parts × List FixedGrid.Parts) =>
        ((z.2.1, z.1.1), (z.2.2, z.1.2)))))).congr (fun _ => rfl)

private theorem copyCandPairRegion_cost_le (c : CandPair) :
    copyCandPairRegion.plan.cost c ≤ 5 * c.1.length + 5 * c.2.length + 24 := by
  simp only [copyCandPairRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have h1 := copyPartsRegion_cost_le c.1
  have h2 := copyPartsRegion_cost_le c.2
  omega

set_option maxHeartbeats 4000000 in
/-- Compiled single-probe `VerifiedRegion`. -/
noncomputable def highProbeRegion (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    VerifiedRegion (highProbeFn E setupBuild) :=
  -- Step 1: copy `subCore` twice
  let s1 :=
    ((verified_action(fun z : ProbeIn =>
      (z.1.2.1, (z.1.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2, z.2)))).thenDo
    (copyParsedCoreRegion.first
      (ParsedHigh × CircuitStore × HighStage1Seeds × List ℕ × (ℕ × ℕ)))).thenDo
    ((verified_action(fun z : (ParsedCore × ParsedCore) ×
        (ParsedHigh × CircuitStore × HighStage1Seeds × List ℕ × (ℕ × ℕ)) =>
      (z.1.2, (z.1.1, z.2)))).thenDo
    (copyParsedCoreRegion.first
      (ParsedCore × ParsedHigh × CircuitStore × HighStage1Seeds × List ℕ × (ℕ × ℕ))))
  -- Step 2: copy `bs` twice
  let s2 :=
    (s1.thenDo (verified_action(fun z : (ParsedCore × ParsedCore) ×
        (ParsedCore × ParsedHigh × CircuitStore × HighStage1Seeds × List ℕ × (ℕ × ℕ)) =>
      (z.2.2.2.1, (z.1, z.2.1, z.2.2.1, z.2.2.2.2))))).thenDo
    ((copyCS.first
      ((ParsedCore × ParsedCore) × ParsedCore × ParsedHigh × HighStage1Seeds × List ℕ × (ℕ × ℕ))).thenDo
    ((verified_action(fun z : (CircuitStore × CircuitStore) ×
        ((ParsedCore × ParsedCore) × ParsedCore × ParsedHigh × HighStage1Seeds × List ℕ × (ℕ × ℕ)) =>
      (z.1.2, (z.1.1, z.2)))).thenDo
    (copyCS.first
      (CircuitStore × (ParsedCore × ParsedCore) × ParsedCore × ParsedHigh × HighStage1Seeds × List ℕ × (ℕ × ℕ)))))
  -- Step 3: slice `xs`
  let s3 :=
    (s2.thenDo (verified_action(fun z : (CircuitStore × CircuitStore) ×
        (CircuitStore × (ParsedCore × ParsedCore) × ParsedCore × ParsedHigh × HighStage1Seeds × List ℕ × (ℕ × ℕ)) =>
      let seeds := z.2.2.2.2.2.1
      let xs := z.2.2.2.2.2.2.1
      let idx := z.2.2.2.2.2.2.2.2
      let tslice := seeds.2.2.2.2
      (((idx * tslice, tslice), xs),
       (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, seeds, z.2.2.2.2.2.2.2.1))))).thenDo
    (sliceTapeRegion.first
      ((CircuitStore × CircuitStore) × CircuitStore × (ParsedCore × ParsedCore) ×
        ParsedCore × ParsedHigh × HighStage1Seeds × ℕ))
  -- Step 4: call `R1`
  let s4 :=
    (s3.thenDo (verified_action(fun z : (List ℕ × List ℕ) ×
        ((CircuitStore × CircuitStore) × CircuitStore × (ParsedCore × ParsedCore) ×
          ParsedCore × ParsedHigh × HighStage1Seeds × ℕ) =>
      let xs := z.1.1
      let slice := z.1.2
      let bs1 := z.2.1.1
      let bs2 := z.2.1.2
      let bs0 := z.2.2.1
      let sub1 := z.2.2.2.1.1
      let sub2 := z.2.2.2.1.2
      let sub0 := z.2.2.2.2.1
      let h := z.2.2.2.2.2.1
      let seeds := z.2.2.2.2.2.2.1
      let r_num := z.2.2.2.2.2.2.2
      let r_den := 2 * h.U * seeds.2.2.2.1
      ((sub1, seeds.1, (bs1, (h.p, r_num, r_den)), slice),
       ((sub2, seeds.1, (bs2, (h.p, r_num, r_den))),
        (h, sub0, bs0, seeds, xs), (h.p, r_num, r_den)))))).thenDo
    (R1.first
      ((ParsedCore × Program.WideSeeds × ClipStore) × ProbeFixed × (ℕ × ℕ × ℕ)))
  -- Step 5: extract `cand = (out1.2.2.1, out1.2.2.2.1)` and duplicate it
  let s5 :=
    (s4.thenDo (verified_moving_action(fun z : Stage1Output ×
        ((ParsedCore × Program.WideSeeds × ClipStore) × ProbeFixed × (ℕ × ℕ × ℕ)) =>
      ((z.1.2.2.1, z.1.2.2.2.1), (z.1.1, z.2))))).thenDo
    (copyCandPairRegion.first
      (ℕ × (ParsedCore × Program.WideSeeds × ClipStore) × ProbeFixed × (ℕ × ℕ × ℕ)))
  -- Step 6: call `R2`
  let s6 :=
    (s5.thenDo (verified_action(fun z : (CandPair × CandPair) ×
        (ℕ × (ParsedCore × Program.WideSeeds × ClipStore) × ProbeFixed × (ℕ × ℕ × ℕ)) =>
      ((z.2.2.1.1, z.2.2.1.2.1, z.2.2.1.2.2, z.1.1.1, z.1.1.2),
       (z.2.1, z.1.2, z.2.2.2.1, z.2.2.2.2))))).thenDo
    (R2.first (ℕ × CandPair × ProbeFixed × (ℕ × ℕ × ℕ)))
  -- Step 7: call `evalTotalRegion E`
  let s7 :=
    (s6.thenDo (verified_action(fun z : Word.Output × (ℕ × CandPair × ProbeFixed × (ℕ × ℕ × ℕ)) =>
      let y2 := z.1
      let f1 := z.2.1
      let cand := z.2.2.1
      let fixed := z.2.2.2.1
      let prd := z.2.2.2.2
      ((fixed.1, (fixed.2.2.1, prd), fixed.2.2.2.1.2.1, y2),
       (if f1 = 1 ∧ y2.1 = 1 then 1 else 0, cand, fixed.2.1, fixed.2.2.2.1, fixed.2.2.2.2))))).thenDo
    ((evalTotalRegion E).first
      (ℕ × CandPair × ParsedCore × HighStage1Seeds × List ℕ))
  (s7.thenDo (verified_moving_action(fun z : EvalTotalOut ×
      (ℕ × CandPair × ParsedCore × HighStage1Seeds × List ℕ) =>
    ((z.1.1, z.2.2.2.1, z.1.2.1.1, z.2.2.2.2.1, z.2.2.2.2.2),
     (z.2.1, z.1.2.2.1, z.2.2.1))))).congr (fun _ => rfl)

/-- Bisection loop state: `(fixed, (rem, ok, a_num, b_num), candA, candB)`. -/
abbrev BisectState :=
  ProbeFixed × (ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair

def bisectRem (s : BisectState) : ℕ := s.2.1.1
def bisectFlag (_ : BisectState) : ℕ := 0

instance : Growth bisectRem := by unfold bisectRem; infer_instance

/-- One bisection step. -/
noncomputable def highBisectTick (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (s : BisectState) : BisectState :=
  let rem := s.2.1.1
  let ok := s.2.1.2.1
  let a_num := s.2.1.2.2.1
  let b_num := s.2.1.2.2.2
  let steps := s.1.2.2.2.1.2.2.1
  let idx := 2 + (steps - rem)
  let mid := (a_num + b_num) / 2
  let pr := highProbeFn E setupBuild (s.1, (mid, idx))
  let ok' := if ok = 1 ∧ pr.2.1 = 1 then 1 else 0
  if pr.2.2.1 = 1 then
    (pr.1, (rem - 1, ok', a_num, mid), s.2.2.1, pr.2.2.2)
  else
    (pr.1, (rem - 1, ok', mid, b_num), pr.2.2.2, s.2.2.2)

set_option maxHeartbeats 2000000 in
private noncomputable def highBisectTickRegion (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    VerifiedRegion (highBisectTick E setupBuild) :=
  let P := highProbeRegion E setupBuild R1 R2 copyCS
  let callProbe :=
    ((verified_action(fun s : BisectState =>
      let rem := s.2.1.1
      let ok := s.2.1.2.1
      let a_num := s.2.1.2.2.1
      let b_num := s.2.1.2.2.2
      let steps := s.1.2.2.2.1.2.2.1
      let idx := 2 + (steps - rem)
      let mid := (a_num + b_num) / 2
      ((s.1, (mid, idx)), ((rem, ok, a_num, b_num, mid), s.2.2.1, s.2.2.2)))).thenDo
    (P.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair)))
  let update :=
    VerifiedRegion.branch
      (fun z : ProbeOut × ((ℕ × ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair) => z.1.2.2.1 = 1)
      (compile_checked_probe(fun z : ProbeOut × ((ℕ × ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair) =>
        z.1.2.2.1 = 1))
      (verified_moving_action(fun z : ProbeOut × ((ℕ × ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair) =>
        let rem := z.2.1.1
        let ok := z.2.1.2.1
        let a_num := z.2.1.2.2.1
        let mid := z.2.1.2.2.2.2
        let ok' := if ok = 1 ∧ z.1.2.1 = 1 then 1 else 0
        ((z.1.1, (rem - 1, ok', a_num, mid), z.2.2.1, z.1.2.2.2) : BisectState)))
      (verified_moving_action(fun z : ProbeOut × ((ℕ × ℕ × ℕ × ℕ × ℕ) × CandPair × CandPair) =>
        let rem := z.2.1.1
        let ok := z.2.1.2.1
        let b_num := z.2.1.2.2.2.1
        let mid := z.2.1.2.2.2.2
        let ok' := if ok = 1 ∧ z.1.2.1 = 1 then 1 else 0
        ((z.1.1, (rem - 1, ok', mid, b_num), z.1.2.2.2, z.2.2.2) : BisectState)))
  (callProbe.thenDo update).congr (fun s => by
    unfold highBisectTick
    by_cases h : (highProbeFn E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
      2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))).2.2.1 = 1 <;> simp [h])

/-- Static `IterationBound` for the bisection loop: every iteration calls `highProbeRegion`
on the UNCHANGED fixed state and bounded scalars `(mid, idx)`, so output sizes never grow
with the iteration count `j`! -/
private def bisectEnvelope (cap : Envelope) : Envelope where
  eval m _ := cap.eval (m + 3) 0 + m + 3
  mono := fun hm _ =>
    Nat.add_le_add_right (Nat.add_le_add (cap.mono (Nat.add_le_add_right hm 3) le_rfl) hm) 3
  covers m _ := by omega
  small := fun {X} _ f g hf _ => by
    letI := hf
    have h1 : Growth (fun x => cap.eval (f x + 3) 0) :=
      cap.small (f := fun x => f x + 3) (g := fun _ => 0) inferInstance inferInstance
    exact inferInstance

private noncomputable def bisectIterationBound (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    IterationBound (Kernel.call (highBisectTick E setupBuild)
      (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost) :=
  let P := highProbeRegion E setupBuild R1 R2 copyCS
  letI := P.growth
  let ob : OutputBound (highProbeFn E setupBuild) :=
    Classical.choice (P.code.outputBound P.plan.correct)
  let env := bisectEnvelope ob.cap
  { cap := env
    inv := fun M _ (s : BisectState) =>
      SizeOK M s.1 ∧
      SizeOK M s.2.1.1 ∧
      SizeOK (M + 2) s.2.1.2.1 ∧
      SizeOK M s.2.1.2.2.1 ∧
      SizeOK M s.2.1.2.2.2 ∧
      SizeOK (env.eval M 0) s.2.2.1 ∧
      SizeOK (env.eval M 0) s.2.2.2
    start := fun {M s} h => by
      obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp h
      obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
      obtain ⟨hrem, h212⟩ := SizeOK.pair_iff.mp h21
      obtain ⟨hok, h2122⟩ := SizeOK.pair_iff.mp h212
      obtain ⟨ha, hb⟩ := SizeOK.pair_iff.mp h2122
      obtain ⟨hcA, hcB⟩ := SizeOK.pair_iff.mp h22
      have hM_env : M ≤ env.eval M 0 := by dsimp only [env, bisectEnvelope]; omega
      exact ⟨h1, hrem, SizeOK.widen hok (by omega), ha, hb,
        SizeOK.widen hcA hM_env, SizeOK.widen hcB hM_env⟩
    step := fun {M k s y j} hinv hstep => by
      obtain ⟨rfl, _⟩ := hstep
      obtain ⟨hfix, hrem, hok, ha, hb, hcA, hcB⟩ := hinv
      have hsteps : s.1.2.2.2.1.2.2.1 < M := by
        have h1 := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp
          (SizeOK.pair_iff.mp hfix).2).2).2).1
        have h2 := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h1).2).2
        exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h2).1
      have ha_lt : s.2.1.2.2.1 < M := SizeOK.nat_iff.mp ha
      have hb_lt : s.2.1.2.2.2 < M := SizeOK.nat_iff.mp hb
      have hmid_lt : (s.2.1.2.2.1 + s.2.1.2.2.2) / 2 < M := by omega
      have hidx_lt : 2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1) < M + 3 := by omega
      have hpin : SizeOK (M + 3) (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
          2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1))) :=
        SizeOK.pair_iff.mpr ⟨SizeOK.widen hfix (by omega),
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hidx_lt⟩⟩
      have hpout : SizeOK (ob.cap.eval (M + 3) 0)
          (highProbeFn E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
            2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))) :=
        ob.size hpin
      have hcandM : SizeOK (env.eval M 0)
          (highProbeFn E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
            2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))).2.2.2 := by
        have hc := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hpout).2).2).2
        exact SizeOK.widen hc (by dsimp only [env, bisectEnvelope]; omega)
      have hpres := highProbe_preserves E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
        2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))
      have hrem' : SizeOK M (s.2.1.1 - 1) :=
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem))
      have hok' : SizeOK (M + 2) (if s.2.1.2.1 = 1 ∧ (highProbeFn E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
          2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))).2.1 = 1 then 1 else 0) := by
        apply SizeOK.nat_iff.mpr; split_ifs <;> omega
      dsimp only [highBisectTick]
      by_cases hacc : (highProbeFn E setupBuild (s.1, ((s.2.1.2.2.1 + s.2.1.2.2.2) / 2,
          2 + (s.1.2.2.2.1.2.2.1 - s.2.1.1)))).2.2.1 = 1
      · rw [if_pos hacc]
        exact ⟨by rw [hpres]; exact hfix, hrem', hok', ha, SizeOK.nat_iff.mpr hmid_lt, hcA, hcandM⟩
      · rw [if_neg hacc]
        exact ⟨by rw [hpres]; exact hfix, hrem', hok', SizeOK.nat_iff.mpr hmid_lt, hb, hcandM, hcB⟩
    fits := by
      intro M k s _ hinv
      obtain ⟨hfix, hrem, hok, ha, hb, hcA, hcB⟩ := hinv
      have hM_env : M ≤ env.eval M 0 := by dsimp only [env, bisectEnvelope]; omega
      have hM2_env : M + 2 ≤ env.eval M 0 := by dsimp only [env, bisectEnvelope]; omega
      exact SizeOK.pair_iff.mpr ⟨SizeOK.widen hfix hM_env,
        SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.widen hrem hM_env,
          SizeOK.pair_iff.mpr ⟨SizeOK.widen hok hM2_env,
            SizeOK.pair_iff.mpr ⟨SizeOK.widen ha hM_env, SizeOK.widen hb hM_env⟩⟩⟩,
          SizeOK.pair_iff.mpr ⟨hcA, hcB⟩⟩⟩ }

/-- Complete Stage 1 wide adaptive bisection function. -/
noncomputable def highStage1Fn (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (inp : HighStage1In) : HighStage1Out :=
  let h := inp.1
  let bs := inp.2.1
  let seeds := inp.2.2.1
  let xs := inp.2.2.2
  let steps := seeds.2.2.1
  let tps := seeds.2.2.2.1
  let fixed0 : ProbeFixed := (h, h.toSubCore, bs, seeds, xs)
  let a0 := h.lo * tps
  let b0 := 8 * h.hi * tps
  let pr0 := highProbeFn E setupBuild (fixed0, (a0, 0))
  let pr1 := highProbeFn E setupBuild (pr0.1, (b0, 1))
  let ok0 := if pr0.2.1 = 1 ∧ pr0.2.2.1 = 0 ∧ pr1.2.1 = 1 ∧ pr1.2.2.1 = 1 then 1 else 0
  let st0 : BisectState := (pr1.1, (steps, ok0, a0, b0), pr0.2.2.2, pr1.2.2.2)
  let stF := Countdown.output bisectRem bisectFlag (highBisectTick E setupBuild) st0
  (stF.2.1.2.1, (stF.2.1.2.2.1, stF.2.1.2.2.2), stF.2.2.1, stF.2.2.2)

set_option maxHeartbeats 2000000 in
/-- Compiled Stage 1 wide `VerifiedRegion`. -/
noncomputable def highStage1Region (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s))) :
    VerifiedRegion (highStage1Fn E setupBuild) :=
  let P := highProbeRegion E setupBuild R1 R2 copyCS
  let loopReg : VerifiedRegion (Countdown.output bisectRem bisectFlag (highBisectTick E setupBuild)) :=
    VerifiedRegion.countdown bisectRem bisectFlag (highBisectTick E setupBuild)
      (highBisectTickRegion E setupBuild R1 R2 copyCS)
      (compile_checked_probe(Countdown.more bisectRem bisectFlag))
      (fun s _ => by
        dsimp only [bisectRem, highBisectTick]
        split_ifs <;> rfl)
      (bisectIterationBound E setupBuild R1 R2 copyCS)
  let s0 :=
    (toSubCoreKeepRegion.first (CircuitStore × HighStage1Seeds × List ℕ)).thenDo
    (verified_action(fun z : (ParsedHigh × ParsedCore) × (CircuitStore × HighStage1Seeds × List ℕ) =>
      let h := z.1.1
      let subCore := z.1.2
      let bs := z.2.1
      let seeds := z.2.2.1
      let xs := z.2.2.2
      let tps := seeds.2.2.2.1
      (((h, subCore, bs, seeds, xs), (h.lo * tps, (0 : ℕ))), (h.lo * tps, 8 * h.hi * tps))))
  let s1 :=
    (s0.thenDo (P.first (ℕ × ℕ))).thenDo
    (verified_action(fun z : ProbeOut × (ℕ × ℕ) =>
      ((z.1.1, (z.2.2, (1 : ℕ))), (z.1.2.1, z.1.2.2.1, z.2.1, z.2.2, z.1.2.2.2))))
  let s2 :=
    (s1.thenDo (P.first (ℕ × ℕ × ℕ × ℕ × CandPair))).thenDo
    (verified_action(fun z : ProbeOut × (ℕ × ℕ × ℕ × ℕ × CandPair) =>
      let steps := z.1.1.2.2.2.1.2.2.1
      let ok0 := if z.2.1 = 1 ∧ z.2.2.1 = 0 ∧ z.1.2.1 = 1 ∧ z.1.2.2.1 = 1 then 1 else 0
      ((z.1.1, (steps, ok0, z.2.2.2.1, z.2.2.2.2.1), z.2.2.2.2.2, z.1.2.2.2) : BisectState)))
  ((s2.thenDo loopReg).thenDo
    (verified_moving_action(fun stF : BisectState =>
      ((stF.2.1.2.1, (stF.2.1.2.2.1, stF.2.1.2.2.2), stF.2.2.1, stF.2.2.2) : HighStage1Out)))).congr
    (fun _ => rfl)

/-- Helper: `Countdown.run` with `bisectFlag = 0` runs `highBisectTick` exactly `k` times. -/
private theorem bisect_countdown_run (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s)))
    (k : ℕ) (s : BisectState) (hrem : s.2.1.1 = k) :
    Countdown.run bisectFlag (highBisectTick E setupBuild) k s =
      (highBisectTick E setupBuild)^[k] s ∧
    Countdown.charge bisectFlag (highBisectTick E setupBuild)
      (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost k s =
      ∑ j ∈ Finset.range k,
        ((highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost
          ((highBisectTick E setupBuild)^[j] s) + 2) + 1 := by
  induction k generalizing s with
  | zero =>
    simp [Countdown.run, Countdown.charge]
  | succ k ih =>
    have hrem' : (highBisectTick E setupBuild s).2.1.1 = k := by
      dsimp only [highBisectTick]; split_ifs <;> dsimp only <;> omega
    have h1 := ih (highBisectTick E setupBuild s) hrem'
    constructor
    · simp only [Countdown.run, bisectFlag, ite_true, Function.iterate_succ_apply]
      exact h1.1
    · simp only [Countdown.charge, bisectFlag, ite_true]
      rw [h1.2, Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
      omega

/-- Completeness + cost of a single probe on a good tape slice. -/
theorem highProbe_good_spec (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s)))
    (x : HighInput) (hm : 1 ≤ x.1.m)
    (a_hier A_setup C_w W_ext A_clip : ℕ) (w : WideSeeds)
    (b_eval W_eval steps twoPowSteps tapeSlice : ℕ)
    (xs : List ℕ) (r_num idx : ℕ)
    (hr_pos : 0 < r_num) (htps : 0 < twoPowSteps)
    (hr_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / (2 * x.1.U * twoPowSteps))
    (hr_le : r_num ≤ 2 ^ W_ext) (hrd_le : 2 * x.1.U * twoPowSteps ≤ 2 ^ W_ext)
    (hE : Implements E
      (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p
        ((r_num : ℝ) / (2 * x.1.U * twoPowSteps)))
      (highCircuitStore x.1.toCircData, (x.1.p, r_num, 2 * x.1.U * twoPowSteps))
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
      (clipWork A_clip x.1.size (blockArity x.1.block)
        (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
      (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p))
    (hw : SeedsValid a_hier A_setup C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w)
    (hb1 : 1 ≤ b_eval)
    (hW0 : max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ Precision.scale b_eval)
    (B_R1 B_R2 : ℕ)
    (hR1_ok :
      let h := ParsedHigh.ofHighData x.1
      let bs := highCircuitStore x.1.toCircData
      let r_den := 2 * x.1.U * twoPowSteps
      let slice := (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2
      let out1 := stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice)
      out1.1 = 1 ∧
      Exit.flag out1.2 = 1 ∧
      (∃ x1 : Exit.Call,
        out1.2 = (Exit.exitRun E ((bs, (x.1.p, r_num, r_den)), x1)).2 ∧
        ExitStaticMatch x1.1
          (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.1 ∧
        x1.2.1 = (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.2.1 ∧
        Exit.collapse x1 = List.range x1.1.1.1) ∧
      R1.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice) ≤ B_R1)
    (hR2_cost :
      let h := ParsedHigh.ofHighData x.1
      let bs := highCircuitStore x.1.toCircData
      let r_den := 2 * x.1.U * twoPowSteps
      let slice := (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2
      let out1 := stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice)
      R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), out1.2.2.1, out1.2.2.2.1) ≤ B_R2)
    (T_eval : ℕ)
    (hTeval : clipWork A_clip x.1.size (blockArity x.1.block)
      (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval ≤ T_eval) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let r_den := 2 * x.1.U * twoPowSteps
    let seeds : HighStage1Seeds := (w, (b_eval, Precision.scale b_eval, W_eval), (steps, twoPowSteps, tapeSlice))
    let fixed : ProbeFixed := (h, h.toSubCore, bs, seeds, xs)
    let out := highProbeFn E setupBuild (fixed, (r_num, idx))
    let y2 := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), out.2.2.2.1, out.2.2.2.2)
    let ev := evalTotalFn E (h, (bs, (x.1.p, r_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y2)
    out.1 = fixed ∧
    out.2.1 = 1 ∧
    y2.1 = 1 ∧
    out.2.2.1 = ev.2.2.1 ∧
    ApproxGood x ((r_num : ℝ) / r_den) (interiorFlow x.1 y2.flow) ∧
    TotalApprox x ((r_num : ℝ) / r_den) (interiorFlow x.1 y2.flow) (real b_eval ev.2.2.2.1) ∧
    (ev.2.2.1 = 1 ↔ real b_eval ev.2.2.2.1 ≤ 1 / 2) ∧
    out.2.2.2.1.length = x.1.m ∧
    out.2.2.2.2.length ≤ x.1.n ∧
    (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (fixed, (r_num, idx)) ≤
      B_R1 + B_R2 + 2 * copyCS.plan.cost bs + 5 * tapeSlice +
        25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 300 := by
  intro h bs r_den seeds fixed out y2 ev
  have hUpos : 0 < x.1.U := by exact_mod_cast x.2.shape.net.U_pos
  have hrden_pos : 0 < r_den := Nat.mul_pos (Nat.mul_pos (by decide) hUpos) htps
  have hrd_cast : (r_den : ℝ) = 2 * (x.1.U : ℝ) * twoPowSteps := by
    dsimp only [r_den]; push_cast; rfl
  have hr_lo' : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den := by
    rw [hrd_cast]; exact hr_lo
  set ci := highSubCore x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
  have hparse : ci.toParsed h.subR = h.toSubCore :=
    highSubCore_toParsed x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
  have hdims := highSubCore_dims x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
  have hEci : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp := by
    dsimp only [ci, highSubCore]; rw [hrd_cast]; exact hE
  obtain ⟨h1_ok, h1_flag, ⟨x1, hx1_eq, hx1_st, hx1_par, hx1_col⟩, h1_cost⟩ := hR1_ok
  have hx1_st' : ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1 := by
    change ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed h.subR, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.1
    rw [hparse]; exact hx1_st
  have hx1_par' : x1.2.1 = (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.2.1 := by
    change x1.2.1 = (wideCheckPrep (ci.toParsed h.subR, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.2.1
    rw [hparse]; exact hx1_par
  have h1_flag' : Exit.flag (Exit.exitRun E (ci.store, x1)).2 = 1 := by
    change Exit.flag (Exit.exitRun E ((bs, (x.1.p, r_num, r_den)), x1)).2 = 1
    rw [← hx1_eq]; exact h1_flag
  have hidem := wideCheckPrep_idempotent E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
    a_hier A_setup C_w w hw x1 h1_flag' hx1_st' hx1_par' hx1_col
  have hcand_eq : out.2.2.2 = ((Exit.exitRun E (ci.store, x1)).2.2.1, (Exit.exitRun E (ci.store, x1)).2.2.2.1) := by
    dsimp only [out, highProbeFn, fixed, seeds]
    change ((stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)),
      (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.1,
      (stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)),
      (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.2.1) = _
    rw [hx1_eq]; rfl
  have hy2_flag : Exit.flag (Exit.exitRun E
      (wideCheckPrep (ci.toParsed h.subR, w, ci.store, out.2.2.2.1, out.2.2.2.2))).2 = 1 := by
    have hc1 : out.2.2.2.1 = (Exit.exitRun E (ci.store, x1)).2.2.1 := congrArg Prod.fst hcand_eq
    have hc2 : out.2.2.2.2 = (Exit.exitRun E (ci.store, x1)).2.2.2.1 := congrArg Prod.snd hcand_eq
    rw [hc1, hc2]; exact hidem.1
  have hy2_eq : y2 = stage2Fn E (ci.toParsed h.subR, w, ci.store, out.2.2.2.1, out.2.2.2.2) := by
    rw [hparse]; rfl
  have hy2_1 : y2.1 = 1 := by
    rw [hy2_eq]; unfold stage2Fn replyToOutput
    have hf1 : (Exit.exitRun E (wideCheckPrep (ci.toParsed h.subR, w, ci.store, out.2.2.2.1, out.2.2.2.2))).2.1 = 1 := hy2_flag
    rw [if_pos hf1]
  have hdual : AcceptsDual ci.inst ci.net.ε ci.net.δ y2 := by
    rw [hy2_eq]
    exact stage2_sound E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
      a_hier A_setup C_w w hw out.2.2.2.1 out.2.2.2.2 hy2_flag
  have hden : y2.2.1 = highSubU x.1 * w.B ^ 120 := by
    rw [hy2_eq]
    exact stage2Fn_denom E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
      a_hier A_setup C_w w hw out.2.2.2.1 out.2.2.2.2 (hy2_eq ▸ hy2_1)
  have hfeas : x.1.toNetData.Feasible y2.flow :=
    (highSubNet_feasible_iff x.1 (le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le) _).mp
      hdual.2.2.2.1
  have hgood := highSubCore_acceptsDual_to_approxGood x r_num r_den hr_pos hrden_pos hr_lo'
    W_ext A_clip y2 hdual
  have hev_spec := evalTotal_spec E x r_num r_den _ _ _ _ b_eval W_eval y2
    hr_pos hrden_pos hr_lo' hEci hdual.1 hfeas hb1 hW0 (hden ▸ hW_load) hb_κ hb_K
  have hlen_flow : out.2.2.2.1.length = x.1.m := by
    have hfl_eq : y2.2.2.1 = out.2.2.2.1 := by
      rw [hy2_eq]; unfold stage2Fn replyToOutput
      have hf1 : (Exit.exitRun E (wideCheckPrep (ci.toParsed h.subR, w, ci.store, out.2.2.2.1, out.2.2.2.2))).2.1 = 1 := hy2_flag
      rw [if_pos hf1]
      dsimp only
      have hc1 : out.2.2.2.1 = (Exit.exitRun E (ci.store, x1)).2.2.1 := congrArg Prod.fst hcand_eq
      have hc2 : out.2.2.2.2 = (Exit.exitRun E (ci.store, x1)).2.2.2.1 := congrArg Prod.snd hcand_eq
      rw [hc1, hc2]
      exact hidem.2.1
    rw [← hfl_eq]
    exact hdual.2.1
  have hlen_price : out.2.2.2.2.length ≤ x.1.n := by
    have hc2 : out.2.2.2.2 = (Exit.exitRun E (ci.store, x1)).2.2.2.1 := congrArg Prod.snd hcand_eq
    rw [hc2]
    dsimp only [Exit.exitRun, Exit.priceOut]
    have hcol_len : (Exit.collapse x1).length = x1.1.1.1 := by rw [hx1_col, List.length_range]
    have hst_n : x1.1.1.1 ≤ x.1.n := by
      obtain ⟨_, hkn, num, _, hnum, _⟩ := collapse_spec ci.net.graph hm
      have hready := wideCheckPrep_ready E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
        a_hier A_setup C_w w hw [] [] num hnum
      obtain ⟨g_eu, _, hg_eq⟩ := hready.2.2.1.static.graph
      have h1 : x1.1.1.1 = (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1.1.1 :=
        congrArg Prod.fst hx1_st'.1
      have h2 : (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1.1.1 =
          (ci.inst.joinWith ci.net.startFlow num).n := congrArg Prod.fst hg_eq
      change x1.1.1.1 ≤ ci.net.n
      exact (le_of_eq (h1.trans h2)).trans hkn
    simp only [List.length_map, hcol_len]
    exact hst_n
  refine ⟨highProbe_preserves E setupBuild _, ?_, hy2_1, rfl, hgood, hev_spec.2.1, hev_spec.2.2.1,
    hlen_flow, hlen_price, ?_⟩
  · dsimp only [out, highProbeFn, fixed, seeds]
    rw [if_pos ⟨h1_ok, hy2_1⟩]
  · simp only [highProbeRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hsub_e : h.toSubCore.edges.length = x.1.m := by
      simp [h, ParsedHigh.ofHighData, ParsedHigh.toSubCore, ParsedCore.edges, ParsedHigh.edges]
    have hsub_d : h.toSubCore.demands.length = x.1.n := by
      simp [h, ParsedHigh.ofHighData, ParsedHigh.toSubCore, ParsedCore.demands, ParsedHigh.demands]
    have hsub_b : h.toSubCore.blocks.length = x.1.J := by
      simp [h, ParsedHigh.ofHighData, ParsedHigh.toSubCore, ParsedCore.blocks, ParsedHigh.blocks]
    have hc_sub := copyParsedCoreRegion_cost_le h.toSubCore
    rw [hsub_e, hsub_d, hsub_b] at hc_sub
    have hc_sl : sliceTapeRegion.plan.cost ((idx * tapeSlice, tapeSlice), xs) ≤ 5 * tapeSlice + 10 :=
      sliceTapeRegion_cost_le ((idx * tapeSlice, tapeSlice), xs)
    have hc_cp := copyCandPairRegion_cost_le out.2.2.2
    have hK_le : x.1.K * (clipWork A_clip x.1.size (blockArity x.1.block)
        (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval + 10 * b_eval + 70) ≤
        x.1.K * (T_eval + 10 * b_eval + 70) :=
      Nat.mul_le_mul_left x.1.K (by omega)
    have hc_ev : (evalTotalRegion E).plan.cost
        (h, (bs, (x.1.p, r_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y2) ≤
        10 * x.1.m + 22 * x.1.J + x.1.K * (T_eval + 10 * b_eval + 70) + 120 := by
      have h1 : (evalTotalRegion E).plan.cost
          (h, (bs, (x.1.p, r_num, r_den)), (b_eval, Precision.scale b_eval, W_eval), y2) ≤
          10 * x.1.m + 22 * x.1.J + x.1.K * (clipWork A_clip x.1.size (blockArity x.1.block)
            (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval + 10 * b_eval + 70) + 120 :=
        hev_spec.2.2.2
      omega
    dsimp only [fixed, seeds, out, highProbeFn, y2] at hc_cp hc_ev hlen_flow hlen_price ⊢
    have hpeq : h.p = x.1.p := rfl
    have hUeq : h.U = x.1.U := rfl
    have hrdeq : r_den = 2 * x.1.U * twoPowSteps := rfl
    rw [hpeq, hUeq] at hc_cp hc_ev hlen_flow hlen_price ⊢
    rw [hrdeq] at hc_ev
    have h1_c : R1.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * twoPowSteps)),
        (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2) ≤ B_R1 := h1_cost
    have h2_c : R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * twoPowSteps)),
        (stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * twoPowSteps)),
          (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.1,
        (stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * twoPowSteps)),
          (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.2.1) ≤ B_R2 := hR2_cost
    omega

/-! ## 4. Adaptive union bound over `t` disjoint tape blocks of length `S` -/

private theorem card_filter_append_fin (t S : ℕ) (P : List (Fin 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : Fin ((t + 1) * S) → Fin 2 => P (List.ofFn f))).card =
      ∑ pref : Fin (t * S) → Fin 2,
        (Finset.univ.filter (fun suf : Fin S → Fin 2 =>
          P (List.ofFn pref ++ List.ofFn suf))).card := by
  let e : (Fin (t * S) → Fin 2) × (Fin S → Fin 2) ≃ (Fin ((t + 1) * S) → Fin 2) :=
    { toFun := fun ⟨p, s⟩ i =>
        if h : i.val < t * S then p ⟨i.val, h⟩
        else s ⟨i.val - t * S, by
          have hi : i.val < (t + 1) * S := i.isLt
          have hmul : (t + 1) * S = t * S + S := Nat.succ_mul t S
          omega⟩
      invFun := fun f =>
        (fun i => f ⟨i.val, by have hi : i.val < t * S := i.isLt; have hm : (t + 1) * S = t * S + S := Nat.succ_mul t S; omega⟩,
         fun j => f ⟨t * S + j.val, by have hj : j.val < S := j.isLt; have hm : (t + 1) * S = t * S + S := Nat.succ_mul t S; omega⟩)
      left_inv := fun ⟨p, s⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (t * S + i.val < t * S) := by omega
          simp [hnot]
      right_inv := fun f => by
        ext i
        by_cases h : i.val < t * S
        · simp [h]
        · simp only [dif_neg h]
          congr 1; apply Fin.ext; simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)] }
  have hofFn : ∀ p s, List.ofFn (e (p, s)) = List.ofFn p ++ List.ofFn s := by
    intro p s
    apply List.ext_getElem
    · simp [Nat.succ_mul]
    · intro i h1 h2
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hlt : i < t * S
      · have hlt' : i < (List.ofFn p).length := by simpa using hlt
        rw [dif_pos hlt', List.getElem_ofFn]
        dsimp only [e, Equiv.coe_fn_mk]; rw [dif_pos hlt]
      · have hlt' : ¬ i < (List.ofFn p).length := by simpa using hlt
        rw [dif_neg hlt', List.getElem_ofFn]
        dsimp only [e, Equiv.coe_fn_mk]; rw [dif_neg hlt]
        simp [List.length_ofFn]
  have hcard1 : (Finset.univ.filter (fun f : Fin ((t + 1) * S) → Fin 2 => P (List.ofFn f))).card =
      (Finset.univ.filter (fun ps : (Fin (t * S) → Fin 2) × (Fin S → Fin 2) =>
        P (List.ofFn ps.1 ++ List.ofFn ps.2))).card := by
    refine Finset.card_bij (fun f _ => e.symm f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [← hofFn, e.apply_symm_apply]
      exact hf
    · intro f1 _ f2 _ h; exact e.symm.injective h
    · intro ps hps
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hps
      refine ⟨e ps, ?_, e.symm_apply_apply ps⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hofFn]
      exact hps
  rw [hcard1]
  rw [show (Finset.univ : Finset ((Fin (t * S) → Fin 2) × (Fin S → Fin 2))) =
      Finset.univ ×ˢ Finset.univ from rfl]
  rw [Finset.card_filter, Finset.sum_product]
  congr 1; ext pref
  rw [Finset.card_filter]

/-- **Adaptive sequential union bound** over `t` disjoint tape blocks of length `S`:
if at each step `i < t`, conditioned on the prefix of length `i * S`, the fresh block of
length `S` is bad with probability `≤ p`, then the probability that ANY block `i < t` is
bad is `≤ t * p`. -/
theorem adaptive_union_bound (t S : ℕ) (bad : (i : ℕ) → List (Fin 2) → List (Fin 2) → Prop)
    (p : ℝ) (hp0 : 0 ≤ p)
    (hstep : ∀ (i : ℕ) (pref : List (Fin 2)), i < t → pref.length = i * S →
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction S
        (fun bs => bad i pref (bs.map fun b => if b then 1 else 0)) : ℝ) ≤ p) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction (t * S)
      (fun bs =>
        let xs := bs.map fun b => if b then 1 else 0
        ∃ i < t, bad i (xs.take (i * S)) ((xs.drop (i * S)).take S)) : ℝ) ≤ (t : ℝ) * p := by
  classical
  have hmap_equiv : ∀ (m : ℕ) (f : Fin m → Fin 2),
      ((List.ofFn f).map _root_.finTwoEquiv).map
        (fun b => if b then (1 : Fin 2) else 0) = List.ofFn f := by
    intro m f
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (List.ofFn f)]
    refine List.map_congr_left fun x _ => ?_
    fin_cases x <;> rfl
  suffices hmain : ∀ (k : ℕ), k ≤ t →
      ((Finset.univ.filter (fun f : Fin (k * S) → Fin 2 =>
        ∃ i < k, bad i ((List.ofFn f).take (i * S))
          (((List.ofFn f).drop (i * S)).take S))).card : ℝ) ≤
      (k : ℝ) * p * (2 : ℝ) ^ (k * S) by
    have ht := hmain t le_rfl
    unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction
    push_cast
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t * S))]
    have hfilt : (Finset.univ.filter (fun bits : Fin (t * S) → Fin 2 =>
        ∃ i < t, bad i
          ((((List.ofFn bits).map _root_.finTwoEquiv).map fun b => if b then (1 : Fin 2) else 0).take (i * S))
          (((((List.ofFn bits).map _root_.finTwoEquiv).map fun b => if b then (1 : Fin 2) else 0).drop (i * S)).take S))) =
        Finset.univ.filter (fun f : Fin (t * S) → Fin 2 =>
          ∃ i < t, bad i ((List.ofFn f).take (i * S)) (((List.ofFn f).drop (i * S)).take S)) := by
      congr 1; ext f; simp only [hmap_equiv]
    rw [hfilt]; exact ht
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep_k := ih (Nat.le_of_succ_le hk)
    rw [card_filter_append_fin k S (fun xs =>
      ∃ i < k + 1, bad i (xs.take (i * S)) ((xs.drop (i * S)).take S))]
    push_cast
    have hterm : ∀ pref : Fin (k * S) → Fin 2,
        ((Finset.univ.filter (fun suf : Fin S → Fin 2 =>
          ∃ i < k + 1, bad i ((List.ofFn pref ++ List.ofFn suf).take (i * S))
            (((List.ofFn pref ++ List.ofFn suf).drop (i * S)).take S))).card : ℝ) ≤
        (if ∃ i < k, bad i ((List.ofFn pref).take (i * S)) (((List.ofFn pref).drop (i * S)).take S)
          then (2 : ℝ) ^ S else 0) +
        ((Finset.univ.filter (fun suf : Fin S → Fin 2 =>
          bad k (List.ofFn pref) (List.ofFn suf))).card : ℝ) := by
      intro pref
      have hlen_p : (List.ofFn pref).length = k * S := List.length_ofFn
      by_cases hprev : ∃ i < k, bad i ((List.ofFn pref).take (i * S))
          (((List.ofFn pref).drop (i * S)).take S)
      · rw [if_pos hprev]
        have hle : ((Finset.univ.filter (fun suf : Fin S → Fin 2 =>
            ∃ i < k + 1, bad i ((List.ofFn pref ++ List.ofFn suf).take (i * S))
              (((List.ofFn pref ++ List.ofFn suf).drop (i * S)).take S))).card : ℝ) ≤
            (2 : ℝ) ^ S := by
          have h1 : (Finset.univ.filter (fun suf : Fin S → Fin 2 =>
            ∃ i < k + 1, bad i ((List.ofFn pref ++ List.ofFn suf).take (i * S))
              (((List.ofFn pref ++ List.ofFn suf).drop (i * S)).take S))).card ≤
            Fintype.card (Fin S → Fin 2) := Finset.card_le_univ _
          have h2 : Fintype.card (Fin S → Fin 2) = 2 ^ S := by simp
          rw [h2] at h1
          exact_mod_cast h1
        linarith [Nat.cast_nonneg (α := ℝ)
          (Finset.univ.filter (fun suf : Fin S → Fin 2 => bad k (List.ofFn pref) (List.ofFn suf))).card]
      · rw [if_neg hprev, zero_add]
        suffices hsub : Finset.univ.filter (fun suf : Fin S → Fin 2 =>
            ∃ i < k + 1, bad i ((List.ofFn pref ++ List.ofFn suf).take (i * S))
              (((List.ofFn pref ++ List.ofFn suf).drop (i * S)).take S)) ⊆
          Finset.univ.filter (fun suf : Fin S → Fin 2 => bad k (List.ofFn pref) (List.ofFn suf)) by
          exact_mod_cast Finset.card_le_card hsub
        intro suf hsuf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsuf ⊢
        obtain ⟨i, hi, hbad⟩ := hsuf
        by_cases hik : i < k
        · exfalso; apply hprev; refine ⟨i, hik, ?_⟩
          have hiS : i * S ≤ (List.ofFn pref).length := by
            rw [hlen_p]; exact Nat.mul_le_mul_right S hik.le
          have hi1S : i * S + S ≤ (List.ofFn pref).length := by
            rw [hlen_p]; have : i + 1 ≤ k := hik; calc i * S + S = (i + 1) * S := by ring
              _ ≤ k * S := Nat.mul_le_mul_right S this
          rw [List.take_append_of_le_length hiS] at hbad
          rw [List.drop_append_of_le_length hiS] at hbad
          have hrem_len : S ≤ ((List.ofFn pref).drop (i * S)).length := by
            rw [List.length_drop]; omega
          rw [List.take_append_of_le_length hrem_len] at hbad
          exact hbad
        · have hik_eq : i = k := by omega
          subst hik_eq
          have ht1 : (List.ofFn pref ++ List.ofFn suf).take (i * S) = List.ofFn pref := by
            rw [List.take_append_of_le_length (by rw [hlen_p]), List.take_of_length_le (le_of_eq hlen_p)]
          have hd1 : ((List.ofFn pref ++ List.ofFn suf).drop (i * S)).take S = List.ofFn suf := by
            rw [List.drop_append_of_le_length (by rw [hlen_p]), List.drop_eq_nil_of_le (le_of_eq hlen_p),
              List.nil_append, List.take_of_length_le (le_of_eq List.length_ofFn)]
          rw [ht1, hd1] at hbad
          exact hbad
    have hsum1 := Finset.sum_le_sum fun pref (_ : pref ∈ Finset.univ) => hterm pref
    rw [Finset.sum_add_distrib] at hsum1
    have hsum_prev : ∑ pref : Fin (k * S) → Fin 2,
        (if ∃ i < k, bad i ((List.ofFn pref).take (i * S)) (((List.ofFn pref).drop (i * S)).take S)
          then (2 : ℝ) ^ S else 0) =
        ((Finset.univ.filter (fun pref : Fin (k * S) → Fin 2 =>
          ∃ i < k, bad i ((List.ofFn pref).take (i * S))
            (((List.ofFn pref).drop (i * S)).take S))).card : ℝ) * (2 : ℝ) ^ S := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsum_new : ∀ pref : Fin (k * S) → Fin 2,
        ((Finset.univ.filter (fun suf : Fin S → Fin 2 =>
          bad k (List.ofFn pref) (List.ofFn suf))).card : ℝ) ≤ p * (2 : ℝ) ^ S := by
      intro pref
      have hst := hstep k (List.ofFn pref) (by omega) List.length_ofFn
      unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction at hst
      push_cast at hst
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)] at hst
      have hfilt : (Finset.univ.filter (fun bits : Fin S → Fin 2 =>
          bad k (List.ofFn pref)
            (((List.ofFn bits).map _root_.finTwoEquiv).map fun b => if b then (1 : Fin 2) else 0))) =
          Finset.univ.filter (fun suf : Fin S → Fin 2 => bad k (List.ofFn pref) (List.ofFn suf)) := by
        congr 1; ext suf; simp only [hmap_equiv]
      rw [hfilt] at hst
      exact hst
    have hsum_new_tot : ∑ pref : Fin (k * S) → Fin 2,
        ((Finset.univ.filter (fun suf : Fin S → Fin 2 =>
          bad k (List.ofFn pref) (List.ofFn suf))).card : ℝ) ≤
        (2 : ℝ) ^ (k * S) * (p * (2 : ℝ) ^ S) := by
      refine (Finset.sum_le_sum fun pref _ => hsum_new pref).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; rfl
    rw [hsum_prev] at hsum1
    have hpow : (2 : ℝ) ^ ((k + 1) * S) = (2 : ℝ) ^ (k * S) * (2 : ℝ) ^ S := by
      rw [Nat.succ_mul, pow_add]
    rw [hpow]
    have h1 := mul_le_mul_of_nonneg_right hstep_k (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S)
    push_cast
    nlinarith only [hsum1, h1, hsum_new_tot]

/-! ## 5. Stage 1 completeness, Stage 2 acceptance, and union-bounded risk -/

private theorem sliceTape_take_eq (xs : List ℕ) (idx S k : ℕ) (h : idx < k) :
    (sliceTape ((idx * S, S), xs.take (k * S))).2 = (sliceTape ((idx * S, S), xs)).2 := by
  unfold sliceTape
  dsimp only
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  have hlt : idx * S + i < k * S := by
    have h1 : (idx + 1) * S ≤ k * S := Nat.mul_le_mul_right S h
    rw [Nat.succ_mul] at h1; omega
  simp only [List.getD, List.getElem?_take, if_pos hlt]

private theorem sliceTape_drop_take_eq (bs : List (Fin 2)) (idx S : ℕ)
    (hlen : (idx + 1) * S ≤ bs.length) :
    (sliceTape ((idx * S, S), bs.map Fin.val)).2 =
      (((bs.drop (idx * S)).take S).map Fin.val) := by
  unfold sliceTape
  dsimp only
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_map, List.length_take, List.length_drop]
    rw [Nat.succ_mul] at hlen; omega
  · intro i h1 h2
    have hi : i < S := by simpa using h1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_take, List.getElem_drop]
    have hlt : idx * S + i < bs.length := by rw [Nat.succ_mul] at hlen; omega
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]

private theorem highProbeFn_take_eq (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (h : ParsedHigh) (subCore : ParsedCore) (bs : CircuitStore)
    (w : WideSeeds) (ep : ℕ × ℕ × ℕ) (steps tps S : ℕ)
    (xs : List ℕ) (r_num idx k : ℕ) (hidx : idx < k) :
    (highProbeFn E setupBuild
      ((h, subCore, bs, (w, ep, (steps, tps, S)), xs.take (k * S)), (r_num, idx))).2 =
    (highProbeFn E setupBuild
      ((h, subCore, bs, (w, ep, (steps, tps, S)), xs), (r_num, idx))).2 := by
  dsimp only [highProbeFn]
  rw [sliceTape_take_eq xs idx S k hidx]

/-- Helper: initial bisection state on tape `xs`. -/
private noncomputable def bisectInit (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (h : ParsedHigh) (subCore : ParsedCore) (bs : CircuitStore)
    (w : WideSeeds) (ep : ℕ × ℕ × ℕ) (steps tps S a0 b0 : ℕ) (xs : List ℕ) : BisectState :=
  let seeds1 : HighStage1Seeds := (w, ep, (steps, tps, S))
  let fixed0 : ProbeFixed := (h, subCore, bs, seeds1, xs)
  let pr0 := highProbeFn E setupBuild (fixed0, (a0, 0))
  let pr1 := highProbeFn E setupBuild (pr0.1, (b0, 1))
  let ok0 := if pr0.2.1 = 1 ∧ pr0.2.2.1 = 0 ∧ pr1.2.1 = 1 ∧ pr1.2.2.1 = 1 then 1 else 0
  (pr1.1, (steps, ok0, a0, b0), pr0.2.2.2, pr1.2.2.2)

/-- Unconditional prefix-independence of `highBisectTick^[m]`: the first `m` ticks only read
tape blocks `0, 1, ..., m + 1`, so truncating `xs` to `N * S` (`N ≥ m + 2`) produces the
exact same `(rem, ok, a_num, b_num, candA, candB)`! -/
private theorem bisect_take_eq (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (h : ParsedHigh) (subCore : ParsedCore) (bs : CircuitStore)
    (w : WideSeeds) (ep : ℕ × ℕ × ℕ) (steps tps S a0 b0 : ℕ) (xs : List ℕ)
    (N m : ℕ) (hm : m ≤ steps) (hN : m + 2 ≤ N) :
    let seeds1 : HighStage1Seeds := (w, ep, (steps, tps, S))
    let stT := (highBisectTick E setupBuild)^[m] (bisectInit E setupBuild h subCore bs w ep steps tps S a0 b0 (xs.take (N * S)))
    let stF := (highBisectTick E setupBuild)^[m] (bisectInit E setupBuild h subCore bs w ep steps tps S a0 b0 xs)
    stT.1 = (h, subCore, bs, seeds1, xs.take (N * S)) ∧
    stF.1 = (h, subCore, bs, seeds1, xs) ∧
    stF.2.1.1 = steps - m ∧
    stT.2 = stF.2 := by
  intro seeds1
  induction m with
  | zero =>
    dsimp only [Function.iterate_zero_apply, bisectInit]
    have hp0T := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs.take (N * S)), (a0, 0))
    have hp0F := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs), (a0, 0))
    have hp1T := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs.take (N * S)), (b0, 1))
    have hp1F := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs), (b0, 1))
    have heq0 := highProbeFn_take_eq E setupBuild h subCore bs w ep steps tps S xs a0 0 N (by omega)
    have heq1 := highProbeFn_take_eq E setupBuild h subCore bs w ep steps tps S xs b0 1 N (by omega)
    rw [hp0T, hp0F, hp1T, hp1F]
    refine ⟨rfl, rfl, by simp, ?_⟩
    change ((steps, _, a0, b0), _, _) = ((steps, _, a0, b0), _, _)
    rw [heq0, heq1]
  | succ m ih =>
    obtain ⟨hT1, hF1, hremF, h2⟩ := ih (Nat.le_of_succ_le hm) (by omega)
    set stT := (highBisectTick E setupBuild)^[m] (bisectInit E setupBuild h subCore bs w ep steps tps S a0 b0 (xs.take (N * S)))
    set stF := (highBisectTick E setupBuild)^[m] (bisectInit E setupBuild h subCore bs w ep steps tps S a0 b0 xs)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    dsimp only [highBisectTick]
    rw [hT1, hF1]
    have hremT : stT.2.1.1 = stF.2.1.1 := by rw [h2]
    have hokT : stT.2.1.2.1 = stF.2.1.2.1 := by rw [h2]
    have haT : stT.2.1.2.2.1 = stF.2.1.2.2.1 := by rw [h2]
    have hbT : stT.2.1.2.2.2 = stF.2.1.2.2.2 := by rw [h2]
    have hcAT : stT.2.2.1 = stF.2.2.1 := by rw [h2]
    have hcBT : stT.2.2.2 = stF.2.2.2 := by rw [h2]
    rw [hremT, hokT, haT, hbT, hcAT, hcBT]
    set mid := (stF.2.1.2.2.1 + stF.2.1.2.2.2) / 2
    set idx := 2 + (steps - stF.2.1.1)
    have hidx_eq : idx = m + 2 := by dsimp only [idx]; omega
    have hprT := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs.take (N * S)), (mid, idx))
    have hprF := highProbe_preserves E setupBuild ((h, subCore, bs, seeds1, xs), (mid, idx))
    have hpr2 := highProbeFn_take_eq E setupBuild h subCore bs w ep steps tps S xs mid idx N (by omega)
    set prT := highProbeFn E setupBuild ((h, subCore, bs, seeds1, xs.take (N * S)), (mid, idx))
    set prF := highProbeFn E setupBuild ((h, subCore, bs, seeds1, xs), (mid, idx))
    have hacc_eq : prT.2.2.1 = prF.2.2.1 := by dsimp only [prT, prF]; rw [hpr2]
    have hok_eq : prT.2.1 = prF.2.1 := by dsimp only [prT, prF]; rw [hpr2]
    have hcand_eq : prT.2.2.2 = prF.2.2.2 := by dsimp only [prT, prF]; rw [hpr2]
    by_cases hacc : prF.2.2.1 = 1
    · have haccT : prT.2.2.1 = 1 := hacc_eq.trans hacc
      simp only [if_pos hacc, if_pos haccT, hprT, hprF, hok_eq, hcand_eq]
      exact ⟨trivial, trivial, by rw [hremF]; omega, rfl⟩
    · have haccT : prT.2.2.1 ≠ 1 := fun h1 => hacc (hacc_eq.symm.trans h1)
      simp only [if_neg hacc, if_neg haccT, hprT, hprF, hok_eq, hcand_eq]
      exact ⟨trivial, trivial, by rw [hremF]; omega, rfl⟩

set_option maxHeartbeats 1500000 in
/-- **Main Stage 1 completeness + Stage 2 acceptance + adaptive union bound theorem:**
given a uniform per-query failure probability `≤ 1 / R_sub ^ a_sub` from `stage1_region`,
there is a bad-tape event of fraction `≤ (steps + 2) / R_sub ^ a_sub` on tapes of length
`(steps + 2) * tapeSlice` outside of which:
1. `highStage1Fn` returns `okFlag = 1` with candidate lengths `(m, ≤ n)` and `(m, ≤ n)`,
2. `highStage2Fn` accepts (`flag = 1`) on Stage 1's output, and
3. `highStage1Region.plan.cost` is bounded by `(steps + 2)` times the single-probe cost! -/
theorem highStage1_good_run (E : Evaluator ClipStore)
    (setupBuild : ClipStore × Setup.Words → Setup.Words × Trial.Head (Setup.FullCtx ClipStore))
    (R1 : VerifiedRegion (stage1Fn E setupBuild))
    (R2 : VerifiedRegion (stage2Fn E))
    (copyCS : VerifiedRegion (fun s : CircuitStore => (s, s)))
    (x : HighInput) (hm : 1 ≤ x.1.m)
    (a_sub A_setup C_w W_ext A_clip : ℕ) (w : WideSeeds)
    (b_eval W_eval tapeSlice B_R1 B_R2 T_eval : ℕ)
    (hWext_r : max (8 * x.1.hi) (2 * x.1.U) * 2 ^ highBisectSteps x.1 ≤ 2 ^ W_ext)
    (hE : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
      Implements E
        (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
        (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den))
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
        (clipWork A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
        (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p))
    (hw : SeedsValid a_sub A_setup C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w)
    (hb1 : 1 ≤ b_eval)
    (hW0 : max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ Precision.scale b_eval)
    (hTeval : clipWork A_clip x.1.size (blockArity x.1.block)
      (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p W_eval b_eval ≤ T_eval)
    (hR1_family : ∀ r_num : ℕ,
      x.1.lo * 2 ^ highBisectSteps x.1 ≤ r_num → r_num ≤ 8 * x.1.hi * 2 ^ highBisectSteps x.1 →
      ∃ goodSlice : List (Fin 2) → Prop,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction tapeSlice
          (fun bs => ¬ goodSlice (bs.map fun b => if b then 1 else 0)) : ℝ) ≤
          1 / ((ParsedHigh.ofHighData x.1).subR : ℝ) ^ a_sub ∧
        ∀ bits : List (Fin 2), bits.length = tapeSlice → goodSlice bits →
          let h := ParsedHigh.ofHighData x.1
          let bs := highCircuitStore x.1.toCircData
          let r_den := 2 * x.1.U * 2 ^ highBisectSteps x.1
          let slice := bits.map Fin.val
          let out1 := stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice)
          out1.1 = 1 ∧
          Exit.flag out1.2 = 1 ∧
          (∃ x1 : Exit.Call,
            out1.2 = (Exit.exitRun E ((bs, (x.1.p, r_num, r_den)), x1)).2 ∧
            ExitStaticMatch x1.1
              (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.1 ∧
            x1.2.1 = (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.2.1 ∧
            Exit.collapse x1 = List.range x1.1.1.1) ∧
          R1.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice) ≤ B_R1)
    (hR2_unif : ∀ r_num : ℕ,
      x.1.lo * 2 ^ highBisectSteps x.1 ≤ r_num → r_num ≤ 8 * x.1.hi * 2 ^ highBisectSteps x.1 →
      ∀ flowOut priceW : List FixedGrid.Parts,
        flowOut.length ≤ x.1.m → priceW.length ≤ x.1.n →
        R2.plan.cost ((ParsedHigh.ofHighData x.1).toSubCore, w,
          (highCircuitStore x.1.toCircData, (x.1.p, r_num, 2 * x.1.U * 2 ^ highBisectSteps x.1)),
          flowOut, priceW) ≤ B_R2) :
    let steps := highBisectSteps x.1
    let tps := 2 ^ steps
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let ep := (b_eval, Precision.scale b_eval, W_eval)
    let seeds1 : HighStage1Seeds := (w, ep, (steps, tps, tapeSlice))
    ∃ badTape : List Bool → Prop,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction ((steps + 2) * tapeSlice) badTape : ℝ) ≤
        ((steps + 2 : ℕ) : ℝ) / (h.subR : ℝ) ^ a_sub ∧
      ∀ rawBits : List Bool, rawBits.length = (steps + 2) * tapeSlice → ¬ badTape rawBits →
        let xs := rawBits.map (fun b => if b then (1 : ℕ) else 0)
        let out1 := highStage1Fn E setupBuild (h, bs, seeds1, xs)
        out1.1 = 1 ∧
        out1.2.2.1.1.length = x.1.m ∧
        out1.2.2.1.2.length ≤ x.1.n ∧
        out1.2.2.2.1.length = x.1.m ∧
        out1.2.2.2.2.length ≤ x.1.n ∧
        (highStage2Fn E (h, bs, (w, ep, tps), out1.2.1, out1.2.2.1, out1.2.2.2)).1 = 1 ∧
        (highStage1Region E setupBuild R1 R2 copyCS).plan.cost (h, bs, seeds1, xs) ≤
          (steps + 2) * (B_R1 + B_R2 + 2 * copyCS.plan.cost bs + 5 * tapeSlice +
            25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 400) +
          20 * x.1.m + 20 * x.1.n + 20 * x.1.J + 2 * (x.1.p + 1).log2 + 200 := by
  classical
  intro steps tps h bs ep seeds1
  set a0 := x.1.lo * tps
  set b0 := 8 * x.1.hi * tps
  have hlo1 : 1 ≤ x.1.lo := x.2.lo_pos
  have hlo_hi : x.1.lo ≤ x.1.hi := by
    have hsb := (scaleBounds_of_high x).order
    rw [div_le_div_iff_of_pos_right x.2.shape.net.U_pos] at hsb
    exact_mod_cast hsb
  have ha0_pos : 0 < a0 := Nat.mul_pos hlo1 (Nat.pow_pos (by decide))
  have ha0_le_b0 : a0 ≤ b0 := Nat.mul_le_mul_right _ (by omega)
  have htps_pos : 0 < tps := Nat.pow_pos (by decide)
  have hUpos : 0 < x.1.U := by exact_mod_cast x.2.shape.net.U_pos
  have hRsub_pos : (0 : ℝ) < h.subR := by
    have h2 : 2 ≤ h.subR := (highSubCore_dims x a0 (2 * x.1.U * tps) ha0_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) hUpos) htps_pos)
      (by
        dsimp only [a0]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith) W_ext A_clip).1
    have hpos : 0 < h.subR := Nat.lt_of_lt_of_le (by decide) h2
    exact_mod_cast hpos
  let stAfter (pref : List (Fin 2)) (k : ℕ) : BisectState :=
    (highBisectTick E setupBuild)^[k]
      (bisectInit E setupBuild h h.toSubCore bs w ep steps tps tapeSlice a0 b0 (pref.map Fin.val))
  let queryNum (i : ℕ) (pref : List (Fin 2)) : ℕ :=
    if i = 0 then a0
    else if i = 1 then b0
    else
      let st := stAfter pref (i - 2)
      let raw := (st.2.1.2.2.1 + st.2.1.2.2.2) / 2
      min b0 (max a0 raw)
  have hq_bounds : ∀ i pref, a0 ≤ queryNum i pref ∧ queryNum i pref ≤ b0 := by
    intro i pref
    dsimp only [queryNum]
    split_ifs
    · exact ⟨le_rfl, ha0_le_b0⟩
    · exact ⟨ha0_le_b0, le_rfl⟩
    · exact ⟨le_min ha0_le_b0 (le_max_left _ _), min_le_left _ _⟩
  let goodFor (r_num : ℕ) (h1 : a0 ≤ r_num) (h2 : r_num ≤ b0) : List (Fin 2) → Prop :=
    (hR1_family r_num h1 h2).choose
  let bad (i : ℕ) (pref : List (Fin 2)) (blk : List (Fin 2)) : Prop :=
    ¬ goodFor (queryNum i pref) (hq_bounds i pref).1 (hq_bounds i pref).2 blk
  let badTape : List Bool → Prop := fun rawBits =>
    let xs := rawBits.map fun b => if b then (1 : Fin 2) else 0
    ∃ i < steps + 2, bad i (xs.take (i * tapeSlice)) ((xs.drop (i * tapeSlice)).take tapeSlice)
  refine ⟨badTape, ?_, ?_⟩
  · have hub := adaptive_union_bound (steps + 2) tapeSlice bad
      (1 / (h.subR : ℝ) ^ a_sub) (by positivity) (fun i pref _ _ => by
        exact (hR1_family (queryNum i pref) (hq_bounds i pref).1 (hq_bounds i pref).2).choose_spec.1)
    simpa [badTape, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hub
  · intro rawBits hrawLen hnotBad
    intro xs out1
    set bits : List (Fin 2) := rawBits.map fun b => if b then 1 else 0
    have hbits_len : bits.length = (steps + 2) * tapeSlice := by simpa [bits] using hrawLen
    have hxs_eq : xs = bits.map Fin.val := by
      dsimp only [xs, bits]; rw [List.map_map]; refine List.map_congr_left fun b _ => ?_; cases b <;> rfl
    have hallGood : ∀ i < steps + 2,
        goodFor (queryNum i (bits.take (i * tapeSlice)))
          (hq_bounds i (bits.take (i * tapeSlice))).1
          (hq_bounds i (bits.take (i * tapeSlice))).2
          ((bits.drop (i * tapeSlice)).take tapeSlice) := by
      intro i hi
      by_contra hnb
      exact hnotBad ⟨i, hi, hnb⟩
    have hprobe_at : ∀ (r_num idx : ℕ),
        a0 ≤ r_num → r_num ≤ b0 → idx < steps + 2 →
        queryNum idx (bits.take (idx * tapeSlice)) = r_num →
        let fixed : ProbeFixed := (h, h.toSubCore, bs, seeds1, xs)
        let out := highProbeFn E setupBuild (fixed, (r_num, idx))
        let r_den := 2 * x.1.U * tps
        let y2 := stage2Fn E (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), out.2.2.2.1, out.2.2.2.2)
        let ev := evalTotalFn E (h, (bs, (x.1.p, r_num, r_den)), ep, y2)
        out.1 = fixed ∧
        out.2.1 = 1 ∧
        y2.1 = 1 ∧
        out.2.2.1 = ev.2.2.1 ∧
        ApproxGood x ((r_num : ℝ) / r_den) (interiorFlow x.1 y2.flow) ∧
        TotalApprox x ((r_num : ℝ) / r_den) (interiorFlow x.1 y2.flow) (real b_eval ev.2.2.2.1) ∧
        (ev.2.2.1 = 1 ↔ real b_eval ev.2.2.2.1 ≤ 1 / 2) ∧
        out.2.2.2.1.length = x.1.m ∧
        out.2.2.2.2.length ≤ x.1.n ∧
        (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (fixed, (r_num, idx)) ≤
          B_R1 + B_R2 + 2 * copyCS.plan.cost bs + 5 * tapeSlice +
            25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
            x.1.K * (T_eval + 10 * b_eval + 70) + 300 := by
      intro r_num idx ha_r hr_b hidx hq_eq
      set blk := (bits.drop (idx * tapeSlice)).take tapeSlice
      have hblk_len : blk.length = tapeSlice := by
        rw [List.length_take, List.length_drop, hbits_len]
        have h1 : (idx + 1) * tapeSlice ≤ (steps + 2) * tapeSlice :=
          Nat.mul_le_mul_right _ hidx
        rw [Nat.succ_mul] at h1; omega
      have hslice_eq : (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2 = blk.map Fin.val := by
        rw [hxs_eq]
        exact sliceTape_drop_take_eq bits idx tapeSlice (by
          rw [hbits_len]; exact Nat.mul_le_mul_right _ hidx)
      have hgood_blk : goodFor r_num ha_r hr_b blk := by
        have hg := hallGood idx hidx
        have htr : ∀ (r1 r2 : ℕ) (h1a : a0 ≤ r1) (h1b : r1 ≤ b0) (h2a : a0 ≤ r2) (h2b : r2 ≤ b0),
            r1 = r2 → goodFor r1 h1a h1b blk → goodFor r2 h2a h2b blk := by
          rintro r1 _ _ _ _ _ rfl h; exact h
        exact htr (queryNum idx (bits.take (idx * tapeSlice))) r_num
          (hq_bounds idx (bits.take (idx * tapeSlice))).1
          (hq_bounds idx (bits.take (idx * tapeSlice))).2 ha_r hr_b hq_eq hg
      have hspec1 := (hR1_family r_num ha_r hr_b).choose_spec.2 blk hblk_len hgood_blk
      have hR1_ok :
          let r_den := 2 * x.1.U * tps
          let slice := (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2
          let out1 := stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice)
          out1.1 = 1 ∧ Exit.flag out1.2 = 1 ∧
          (∃ x1 : Exit.Call,
            out1.2 = (Exit.exitRun E ((bs, (x.1.p, r_num, r_den)), x1)).2 ∧
            ExitStaticMatch x1.1 (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.1 ∧
            x1.2.1 = (wideCheckPrep (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.2.1 ∧
            Exit.collapse x1 = List.range x1.1.1.1) ∧
          R1.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, r_den)), slice) ≤ B_R1 := by
        dsimp only; rw [hslice_eq]; exact hspec1
      have hr_pos : 0 < r_num := lt_of_lt_of_le ha0_pos ha_r
      have hr_lo : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / (2 * (x.1.U : ℝ) * tps) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (x.1.lo : ℝ) * tps ≤ r_num := by exact_mod_cast ha_r
        nlinarith only [h1, x.2.shape.net.U_pos]
      have hr_le : r_num ≤ 2 ^ W_ext :=
        hr_b.trans ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hWext_r)
      have hrd_le : 2 * x.1.U * tps ≤ 2 ^ W_ext :=
        (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hWext_r
      have hE_r : Implements E
          (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p
            ((r_num : ℝ) / (2 * (x.1.U : ℝ) * tps)))
          (bs, (x.1.p, r_num, 2 * x.1.U * tps))
          (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
          (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
          (clipWork A_clip x.1.size (blockArity x.1.block)
            (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
          (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p) := by
        have h1 := hE r_num (2 * x.1.U * tps) hr_pos
          (Nat.mul_pos (Nat.mul_pos (by decide) hUpos) htps_pos) hr_le hrd_le
        have hcast : ((2 * x.1.U * tps : ℕ) : ℝ) = 2 * (x.1.U : ℝ) * tps := by push_cast; rfl
        rw [hcast] at h1
        exact h1
      have hR2_cost :
          R2.plan.cost (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * tps)),
            (stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * tps)),
              (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.1,
            (stage1Fn E setupBuild (h.toSubCore, w, (bs, (x.1.p, r_num, 2 * x.1.U * tps)),
              (sliceTape ((idx * tapeSlice, tapeSlice), xs)).2)).2.2.2.1) ≤ B_R2 := by
        obtain ⟨_, h1_flag, ⟨x1, hx1_eq, hx1_st, hx1_par, hx1_col⟩, _⟩ := hR1_ok
        set r_den := 2 * x.1.U * tps
        have hrden_pos : 0 < r_den := Nat.mul_pos (Nat.mul_pos (by decide) hUpos) htps_pos
        have hrd_cast : (r_den : ℝ) = 2 * (x.1.U : ℝ) * tps := by dsimp only [r_den]; push_cast; rfl
        have hr_lo' : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den := by
          rw [hrd_cast]; exact hr_lo
        set ci := highSubCore x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
        have hparse : ci.toParsed h.subR = h.toSubCore :=
          highSubCore_toParsed x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
        have hdims := highSubCore_dims x r_num r_den hr_pos hrden_pos hr_lo' W_ext A_clip
        have hEci : Implements E ci.family ci.store ci.κ ci.W₀ ci.queryWork ci.queryExp := by
          dsimp only [ci, highSubCore]; rw [hrd_cast]; exact hE_r
        have hx1_st' : ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1 := by
          change ExitStaticMatch x1.1 (wideCheckPrep (ci.toParsed h.subR, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.1
          rw [hparse]; exact hx1_st
        have hx1_par' : x1.2.1 = (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.2.1 := by
          change x1.2.1 = (wideCheckPrep (ci.toParsed h.subR, w, (bs, (x.1.p, r_num, r_den)), [], [])).2.2.1
          rw [hparse]; exact hx1_par
        have h1_flag' : Exit.flag (Exit.exitRun E (ci.store, x1)).2 = 1 := by
          change Exit.flag (Exit.exitRun E ((bs, (x.1.p, r_num, r_den)), x1)).2 = 1
          rw [← hx1_eq]; exact h1_flag
        have hidem := wideCheckPrep_idempotent E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
          a_sub A_setup C_w w hw x1 h1_flag' hx1_st' hx1_par' hx1_col
        have hdual := stage2_sound E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
          a_sub A_setup C_w w hw (Exit.exitRun E (ci.store, x1)).2.2.1
          (Exit.exitRun E (ci.store, x1)).2.2.2.1 hidem.1
        have hfl_len : (Exit.exitRun E (ci.store, x1)).2.2.1.length = x.1.m := by
          rw [← hidem.2.1]
          have h2 := hdual.2.1
          have hf1 : (Exit.exitRun E (wideCheckPrep (ci.toParsed h.subR, w, ci.store,
              (Exit.exitRun E (ci.store, x1)).2.2.1, (Exit.exitRun E (ci.store, x1)).2.2.2.1))).2.1 = 1 := hidem.1
          unfold replyToOutput at h2; rw [if_pos hf1] at h2
          exact h2
        have hpr_len : (Exit.exitRun E (ci.store, x1)).2.2.2.1.length ≤ x.1.n := by
          dsimp only [Exit.exitRun, Exit.priceOut]
          have hcol_len : (Exit.collapse x1).length = x1.1.1.1 := by rw [hx1_col, List.length_range]
          obtain ⟨_, hkn, num, _, hnum, _⟩ := collapse_spec ci.net.graph hm
          have hready := wideCheckPrep_ready E ci hm h.subR hdims.1 hdims.2.1 hdims.2.2 hEci
            a_sub A_setup C_w w hw [] [] num hnum
          obtain ⟨g_eu, _, hg_eq⟩ := hready.2.2.1.static.graph
          have h1 : x1.1.1.1 = (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1.1.1 :=
            congrArg Prod.fst hx1_st'.1
          have h2 : (wideCheckPrep (ci.toParsed h.subR, w, ci.store, [], [])).2.1.1.1 =
              (ci.inst.joinWith ci.net.startFlow num).n := congrArg Prod.fst hg_eq
          have hst_n : x1.1.1.1 ≤ ci.net.n := (le_of_eq (h1.trans h2)).trans hkn
          simp only [List.length_map, hcol_len]
          exact hst_n
        rw [hx1_eq]
        exact hR2_unif r_num ha_r hr_b _ _ (le_of_eq hfl_len) hpr_len
      exact highProbe_good_spec E setupBuild R1 R2 copyCS x hm a_sub A_setup C_w W_ext A_clip
        w b_eval W_eval steps tps tapeSlice xs r_num idx hr_pos htps_pos hr_lo hr_le hrd_le
        hE_r hw hb1 hW0 hW_load hb_κ hb_K B_R1 B_R2 hR1_ok hR2_cost T_eval hTeval
    set fixed0 : ProbeFixed := (h, h.toSubCore, bs, seeds1, xs)
    have hp0 := hprobe_at a0 0 le_rfl ha0_le_b0 (by omega) (by simp [queryNum])
    set pr0 := highProbeFn E setupBuild (fixed0, (a0, 0))
    have hpr0_fix : pr0.1 = fixed0 := hp0.1
    have hp1 := hprobe_at b0 1 ha0_le_b0 le_rfl (by omega) (by simp [queryNum])
    set pr1 := highProbeFn E setupBuild (pr0.1, (b0, 1))
    have hpr1_eq : pr1 = highProbeFn E setupBuild (fixed0, (b0, 1)) := by dsimp only [pr1]; rw [hpr0_fix]
    have hacc0 : pr0.2.2.1 = 0 := by
      have hr0_eq : (a0 : ℝ) / ((2 * x.1.U * tps : ℕ) : ℝ) = (x.1.lo : ℝ) / (2 * x.1.U) := by
        dsimp only [a0]; push_cast
        have htpsR : (tps : ℝ) ≠ 0 := by exact_mod_cast htps_pos.ne'
        field_simp [htpsR]
      have hg0 := hp0.2.2.2.2.1
      have hv0 := hp0.2.2.2.2.2.1
      rw [hr0_eq] at hg0 hv0
      have hgt := approx_bisect_reject_initial x hg0 hv0
      have hnot1 : pr0.2.2.1 ≠ 1 := by
        intro h1
        have hle := hp0.2.2.2.2.2.2.1.mp (hp0.2.2.2.1.symm.trans h1)
        linarith
      have h01 : pr0.2.2.1 = 0 ∨ pr0.2.2.1 = 1 := by
        rw [hp0.2.2.2.1]
        dsimp only [evalTotalFn, isLeHalf]
        split_ifs <;> simp
      rcases h01 with h0 | h1
      · exact h0
      · exact absurd h1 hnot1
    have hacc1 : pr1.2.2.1 = 1 := by
      rw [hpr1_eq]
      have hr1_eq : (b0 : ℝ) / ((2 * x.1.U * tps : ℕ) : ℝ) = 4 * ((x.1.hi : ℝ) / x.1.U) := by
        dsimp only [b0]; push_cast
        have htpsR : (tps : ℝ) ≠ 0 := by exact_mod_cast htps_pos.ne'
        have hUR : (x.1.U : ℝ) ≠ 0 := x.2.shape.net.U_pos.ne'
        field_simp [htpsR, hUR]; ring
      have hg1 := hp1.2.2.2.2.1
      have hv1 := hp1.2.2.2.2.2.1
      rw [hr1_eq] at hg1 hv1
      have hle := approx_bisect_accept_initial x hg1 hv1
      exact hp1.2.2.2.1.trans (hp1.2.2.2.2.2.2.1.mpr hle)
    set ok0 := if pr0.2.1 = 1 ∧ pr0.2.2.1 = 0 ∧ pr1.2.1 = 1 ∧ pr1.2.2.1 = 1 then 1 else 0
    have hok0 : ok0 = 1 := by
      have hp1_ok : pr1.2.1 = 1 := by rw [hpr1_eq]; exact hp1.2.1
      dsimp only [ok0]; rw [if_pos ⟨hp0.2.1, hacc0, hp1_ok, hacc1⟩]
    set st0 : BisectState := bisectInit E setupBuild h h.toSubCore bs w ep steps tps tapeSlice a0 b0 xs
    set B_probe := B_R1 + B_R2 + 2 * copyCS.plan.cost bs + 5 * tapeSlice +
      25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
      x.1.K * (T_eval + 10 * b_eval + 70) + 300
    have hinv : ∀ k ≤ steps,
        let st := (highBisectTick E setupBuild)^[k] st0
        let a := st.2.1.2.2.1
        let b := st.2.1.2.2.2
        let r_den := 2 * x.1.U * tps
        st.1 = fixed0 ∧
        st.2.1.1 = steps - k ∧
        st.2.1.2.1 = 1 ∧
        a0 ≤ a ∧ a ≤ b ∧ b ≤ b0 ∧
        b - a ≤ 8 * x.1.hi * 2 ^ (steps - k) ∧
        st.2.2.1.1.length = x.1.m ∧ st.2.2.1.2.length ≤ x.1.n ∧
        st.2.2.2.1.length = x.1.m ∧ st.2.2.2.2.length ≤ x.1.n ∧
        (stage2Fn E (h.toSubCore, w, (bs, (x.1.p, a, r_den)), st.2.2.1.1, st.2.2.1.2)).1 = 1 ∧
        (evalTotalFn E (h, (bs, (x.1.p, a, r_den)), ep,
          stage2Fn E (h.toSubCore, w, (bs, (x.1.p, a, r_den)), st.2.2.1.1, st.2.2.1.2))).2.2.1 = 0 ∧
        (stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b, r_den)), st.2.2.2.1, st.2.2.2.2)).1 = 1 ∧
        (evalTotalFn E (h, (bs, (x.1.p, b, r_den)), ep,
          stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b, r_den)), st.2.2.2.1, st.2.2.2.2))).2.2.1 = 1 ∧
        (∀ j < k, (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost
          ((highBisectTick E setupBuild)^[j] st0) ≤ B_probe + 10) := by
      intro k hk
      induction k with
      | zero =>
        have hpr1_fix : pr1.1 = fixed0 := by rw [hpr1_eq]; exact hp1.1
        have hpr1_len1 : pr1.2.2.2.1.length = x.1.m := by rw [hpr1_eq]; exact hp1.2.2.2.2.2.2.2.1
        have hpr1_len2 : pr1.2.2.2.2.length ≤ x.1.n := by rw [hpr1_eq]; exact hp1.2.2.2.2.2.2.2.2.1
        have hpr1_s2 : (stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b0, 2 * x.1.U * tps)),
            pr1.2.2.2.1, pr1.2.2.2.2)).1 = 1 := by rw [hpr1_eq]; exact hp1.2.2.1
        have hpr1_ev : (evalTotalFn E (h, (bs, (x.1.p, b0, 2 * x.1.U * tps)), ep,
            stage2Fn E (h.toSubCore, w, (bs, (x.1.p, b0, 2 * x.1.U * tps)),
              pr1.2.2.2.1, pr1.2.2.2.2))).2.2.1 = 1 := by
          rw [hpr1_eq]; exact hp1.2.2.2.1.symm.trans (hpr1_eq ▸ hacc1)
        refine ⟨hpr1_fix, rfl, hok0, le_rfl, ha0_le_b0, le_rfl,
          by change b0 - a0 ≤ 8 * x.1.hi * 2 ^ (steps - 0); simp only [Nat.sub_zero]; dsimp only [a0, b0, tps]; omega,
          hp0.2.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.2.1, hpr1_len1, hpr1_len2,
          hp0.2.2.1, hp0.2.2.2.1.symm.trans hacc0, hpr1_s2, hpr1_ev, fun j hj => by omega⟩
      | succ k ih =>
        have hk_le : k ≤ steps := Nat.le_of_succ_le hk
        obtain ⟨hfix, hrem, hok, ha_lo, hab, hb_hi, hdiff, hA1, hA2, hB1, hB2,
          hyA1, heA0, hyB1, heB1, hcost_prev⟩ := ih hk_le
        set st := (highBisectTick E setupBuild)^[k] st0
        set a := st.2.1.2.2.1
        set b := st.2.1.2.2.2
        set mid := (a + b) / 2
        have hmid_a : a ≤ mid := by dsimp only [mid]; omega
        have hmid_b : mid ≤ b := by dsimp only [mid]; omega
        have hmid_lo : a0 ≤ mid := ha_lo.trans hmid_a
        have hmid_hi : mid ≤ b0 := hmid_b.trans hb_hi
        have hidx_eq : 2 + (steps - st.2.1.1) = k + 2 := by omega
        -- Prove `queryNum (k + 2) (bits.take ((k + 2) * tapeSlice)) = mid` via `bisect_take_eq`!
        have hq_mid : queryNum (k + 2) (bits.take ((k + 2) * tapeSlice)) = mid := by
          dsimp only [queryNum]
          have hne0 : k + 2 ≠ 0 := by omega
          have hne1 : k + 2 ≠ 1 := by omega
          rw [if_neg hne0, if_neg hne1]
          have hsub2 : k + 2 - 2 = k := by omega
          rw [hsub2]
          have htake_eq : (bits.take ((k + 2) * tapeSlice)).map Fin.val = xs.take ((k + 2) * tapeSlice) := by
            rw [hxs_eq, List.map_take]
          have hbt := (bisect_take_eq E setupBuild h h.toSubCore bs w ep steps tps tapeSlice a0 b0 xs
            (k + 2) k hk_le le_rfl).2.2.2
          have hst_ab : (stAfter (bits.take ((k + 2) * tapeSlice)) k).2 = st.2 := by
            dsimp only [stAfter]; rw [htake_eq]; exact hbt
          have ha_eq : (stAfter (bits.take ((k + 2) * tapeSlice)) k).2.1.2.2.1 = a := by rw [hst_ab]
          have hb_eq : (stAfter (bits.take ((k + 2) * tapeSlice)) k).2.1.2.2.2 = b := by rw [hst_ab]
          rw [ha_eq, hb_eq]
          change min b0 (max a0 mid) = mid
          rw [max_eq_right hmid_lo, min_eq_right hmid_hi]
        have hpm := hprobe_at mid (k + 2) hmid_lo hmid_hi (by omega) hq_mid
        have htick_eq : (highBisectTick E setupBuild)^[k + 1] st0 = highBisectTick E setupBuild st := by
          rw [Function.iterate_succ_apply']
        have hpow_split : 8 * x.1.hi * 2 ^ (steps - k) = 2 * (8 * x.1.hi * 2 ^ (steps - (k + 1))) := by
          have hs : steps - k = (steps - (k + 1)) + 1 := by omega
          rw [hs, pow_succ]; ring
        have hdiff_lo : mid - a ≤ 8 * x.1.hi * 2 ^ (steps - (k + 1)) := by
          dsimp only [mid]; omega
        have hdiff_hi : b - mid ≤ 8 * x.1.hi * 2 ^ (steps - (k + 1)) := by
          dsimp only [mid]; omega
        have htick_cost : (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost st ≤ B_probe + 10 := by
          simp only [highBisectTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
            VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
          have hpr_c : (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost
              (st.1, ((st.2.1.2.2.1 + st.2.1.2.2.2) / 2, 2 + (st.1.2.2.2.1.2.2.1 - st.2.1.1))) ≤ B_probe := by
            rw [hfix]
            change (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (fixed0, (mid, 2 + (steps - st.2.1.1))) ≤ B_probe
            rw [hidx_eq]
            exact hpm.2.2.2.2.2.2.2.2.2
          split_ifs <;> omega
        rw [htick_eq]
        dsimp only [highBisectTick]
        rw [hfix]
        have hidx_step : 2 + (fixed0.2.2.2.1.2.2.1 - st.2.1.1) = k + 2 := hidx_eq
        rw [hidx_step]
        set prm := highProbeFn E setupBuild (fixed0, (mid, k + 2))
        have hok_next : (if st.2.1.2.1 = 1 ∧ prm.2.1 = 1 then 1 else 0) = 1 := by
          rw [if_pos ⟨hok, hpm.2.1⟩]
        by_cases hacc_m : prm.2.2.1 = 1
        · rw [if_pos hacc_m]
          refine ⟨hpm.1, by dsimp only; omega, hok_next, ha_lo, hmid_a, hmid_hi, hdiff_lo,
            hA1, hA2, hpm.2.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2.2.1,
            hyA1, heA0, hpm.2.2.1, hpm.2.2.2.1.symm.trans hacc_m, fun j hj => ?_⟩
          by_cases hjk : j < k
          · exact hcost_prev j hjk
          · have hjeq : j = k := by omega
            subst hjeq; exact htick_cost
        · rw [if_neg hacc_m]
          have hev_m0 : prm.2.2.1 = 0 := by
            have h01 : prm.2.2.1 = 0 ∨ prm.2.2.1 = 1 := by
              rw [hpm.2.2.2.1]; dsimp only [evalTotalFn, isLeHalf]; split_ifs <;> simp
            rcases h01 with h0 | h1
            · exact h0
            · exact absurd h1 hacc_m
          refine ⟨hpm.1, by dsimp only; omega, hok_next, hmid_lo, hmid_b, hb_hi, hdiff_hi,
            hpm.2.2.2.2.2.2.2.1, hpm.2.2.2.2.2.2.2.2.1, hB1, hB2,
            hpm.2.2.1, hpm.2.2.2.1.symm.trans hev_m0, hyB1, heB1, fun j hj => ?_⟩
          by_cases hjk : j < k
          · exact hcost_prev j hjk
          · have hjeq : j = k := by omega
            subst hjeq; exact htick_cost
    obtain ⟨_, _, hokF, haF_lo, haF_bF, hbF_hi, hdiffF, hA1F, hA2F, hB1F, hB2F,
      hyA1F, heA0F, hyB1F, heB1F, hticks_cost⟩ := hinv steps le_rfl
    have hcd := bisect_countdown_run E setupBuild R1 R2 copyCS steps st0 rfl
    have hout1_eq : out1 =
        let stF := (highBisectTick E setupBuild)^[steps] st0
        (stF.2.1.2.1, (stF.2.1.2.2.1, stF.2.1.2.2.2), stF.2.2.1, stF.2.2.2) := by
      dsimp only [out1, highStage1Fn, Countdown.output, bisectRem]
      have hlo_eq : h.lo = x.1.lo := rfl
      have hhi_eq : h.hi = x.1.hi := rfl
      rw [hlo_eq, hhi_eq]
      change (let stF := Countdown.run bisectFlag (highBisectTick E setupBuild) steps st0;
        (stF.2.1.2.1, (stF.2.1.2.2.1, stF.2.1.2.2.2), stF.2.2.1, stF.2.2.2)) = _
      rw [hcd.1]
    set stF := (highBisectTick E setupBuild)^[steps] st0
    have hbr_final : bracketValid h tps stF.2.1.2.2.1 stF.2.1.2.2.2 := by
      refine ⟨htps_pos, hUpos, lt_of_lt_of_le ha0_pos haF_lo, haF_bF, ?_, haF_lo, hbF_hi⟩
      have hdiff0 : stF.2.1.2.2.2 - stF.2.1.2.2.1 ≤ 8 * x.1.hi := by
        simpa [Nat.sub_self] using hdiffF
      exact highBisect_final_ratio x.1 hlo1 x.2.exponent haF_lo hdiff0
    have hs2_acc : (highStage2Fn E (h, bs, (w, ep, tps), out1.2.1, out1.2.2.1, out1.2.2.2)).1 = 1 := by
      rw [hout1_eq]
      dsimp only [highStage2Fn]
      rw [if_pos hbr_final]
      have hpeq : h.p = x.1.p := rfl
      have hUeq : h.U = x.1.U := rfl
      rw [hpeq, hUeq]
      change (if (stage2Fn E (h.toSubCore, w, (bs, (x.1.p, stF.2.1.2.2.1, 2 * x.1.U * tps)),
            stF.2.2.1.1, stF.2.2.1.2)).1 = 1 ∧
          (stage2Fn E (h.toSubCore, w, (bs, (x.1.p, stF.2.1.2.2.2, 2 * x.1.U * tps)),
            stF.2.2.2.1, stF.2.2.2.2)).1 = 1 then _ else (0, 1, [], [])).1 = 1
      rw [if_pos ⟨hyA1F, hyB1F⟩]
      have hea_pres := evalTotal_preserves E
        (h, (bs, (x.1.p, stF.2.1.2.2.1, 2 * x.1.U * tps)), ep,
         stage2Fn E (h.toSubCore, w, (bs, (x.1.p, stF.2.1.2.2.1, 2 * x.1.U * tps)),
           stF.2.2.1.1, stF.2.2.1.2))
      rw [hea_pres.1, congrArg Prod.fst hea_pres.2]
      rw [if_pos ⟨heA0F, heB1F⟩]
      rfl
    refine ⟨by rw [hout1_eq]; exact hokF,
            by rw [hout1_eq]; exact hA1F,
            by rw [hout1_eq]; exact hA2F,
            by rw [hout1_eq]; exact hB1F,
            by rw [hout1_eq]; exact hB2F,
            hs2_acc, ?_⟩
    simp only [highStage1Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.countdown]
    have hc_prep := toSubCoreKeepRegion_cost_le h
    have hlen_e : h.edges.length = x.1.m := by simp [h, ParsedHigh.ofHighData, ParsedHigh.edges]
    have hlen_d : h.demands.length = x.1.n := by simp [h, ParsedHigh.ofHighData, ParsedHigh.demands]
    have hlen_b : h.blocks.length = x.1.J := by simp [h, ParsedHigh.ofHighData, ParsedHigh.blocks]
    have hpeq : h.p = x.1.p := rfl
    rw [hlen_e, hlen_d, hlen_b, hpeq] at hc_prep
    have hc_p0 : (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (fixed0, (a0, 0)) ≤ B_probe :=
      hp0.2.2.2.2.2.2.2.2.2
    have hc_p1 : (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (pr0.1, (b0, 1)) ≤ B_probe := by
      rw [hpr0_fix]; exact hp1.2.2.2.2.2.2.2.2.2
    have hc_loop : Countdown.metered bisectRem bisectFlag (highBisectTick E setupBuild)
        (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost st0 ≤
        steps * (B_probe + 12) + 1 := by
      unfold Countdown.metered bisectRem
      change Countdown.charge bisectFlag (highBisectTick E setupBuild)
        (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost steps st0 ≤ _
      rw [hcd.2]
      have hsum : ∑ j ∈ Finset.range steps,
          ((highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost
            ((highBisectTick E setupBuild)^[j] st0) + 2) ≤
          ∑ _j ∈ Finset.range steps, (B_probe + 12) :=
        Finset.sum_le_sum fun j hj => Nat.add_le_add_right (hticks_cost j (Finset.mem_range.mp hj)) 2
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
      omega
    have hmul_tot : steps * (B_probe + 12) + B_probe + B_probe ≤ (steps + 2) * (B_probe + 100) := by
      have : (steps + 2) * (B_probe + 100) = steps * (B_probe + 100) + 2 * B_probe + 200 := by ring
      have h1 : steps * (B_probe + 12) ≤ steps * (B_probe + 100) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hB100 : B_probe + 100 =
        B_R1 + B_R2 + 2 * copyCS.plan.cost bs + 5 * tapeSlice +
        25 * x.1.m + 15 * x.1.n + 35 * x.1.J +
        x.1.K * (T_eval + 10 * b_eval + 70) + 400 := rfl
    rw [hB100] at hmul_tot
    change toSubCoreKeepRegion.plan.cost h + 1 +
      (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (fixed0, (a0, 0)) + 1 +
      (highProbeRegion E setupBuild R1 R2 copyCS).plan.cost (pr0.1, (b0, 1)) + 1 +
      Countdown.metered bisectRem bisectFlag (highBisectTick E setupBuild)
        (highBisectTickRegion E setupBuild R1 R2 copyCS).plan.cost st0 + 1 ≤ _
    omega

end BlockFlow.Word.Applications.High
