import BlockFlow.Word.Applications.High.Codec.SubCore

/-!
# Linear-time compiled parser for `HighInput` (`Code.encode (HighData.sections d)`)

Implements `parseHigh : List ℕ × ℕ → ParsedHigh × Eval.CircuitStore` and its compiled
`VerifiedRegion` `parseHighRegion`, running in `O(raw.length + K + 1)` time with zero
array aliasing and all fixed-storage `Physical.Scan.region` loops:

1. Header & section-offset readout (`n, m, U, eps, delta, J, K, pos2..pos6`).
2. Edge pass (`m` steps): decodes edge rows and `(group, coeff)` rows.
3. Demand pass (`n` steps): decodes signed vertex demands.
4. Block/rank pass (`J` steps): decodes `block`, computes ascending `localRanks`,
   per-block `counts`, and `arity = blockArity block`.
5. Circuit header pass (`K` steps): builds `dir = [(offset, size, out)]`, `rawPos`,
   `totalGates`, `sMax`, and final offset `posEnd` yielding `(p, lo, hi)`.
6. Circuit gate pass (`K + totalGates` steps): writes localized `RatRow`s and computes
   capped formal degree `degMax` (exact whenever `d.degree ≤ degCap`).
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
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.Rational
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Common `SizeOK` helpers for `Physical.Scan.region` -/

private theorem sizeOK_nat_lt {M a : ℕ} (h : SizeOK M a) : a < M := SizeOK.nat_iff.mp h

private theorem sizeOK_pos_of_nat {M a : ℕ} (h : SizeOK M a) : 0 < M :=
  Nat.lt_of_le_of_lt (Nat.zero_le a) (SizeOK.nat_iff.mp h)

private theorem sizeOK_default_edge' {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : ParsedEdge) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨⟨hM, hM⟩, ⟨⟨hM, hM⟩, ⟨hM, hM⟩, ⟨hM, hM⟩⟩, ⟨hM, hM⟩⟩

private theorem sizeOK_default_parts' {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : FixedGrid.Parts) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hM, SizeOK.nat_iff.mpr hM⟩

private theorem sizeOK_default_dir {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : ℕ × ℕ × ℕ) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨hM, hM, hM⟩

private theorem sizeOK_default_ratRow {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : RatRow) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨hM, hM, hM, ⟨hM, hM⟩, hM⟩

private theorem getD_nat_lt {M : ℕ} {xs : List ℕ} (h : SizeOK M xs) (hM : 0 < M) (i : ℕ) :
    xs.getD i 0 < M := by
  have h1 := SizeOK.rowGet (i := i) h (SizeOK.nat_iff.mpr hM)
  simpa [List.getD_eq_getElem?_getD] using SizeOK.nat_iff.mp h1

/-! ## 2. Pass 1: Edge decoding (`m` steps) -/

private abbrev EdgeParseFrame := (ℕ × ℕ) × List ℕ
private abbrev EdgeParseState := Physical.Scan.State EdgeParseFrame (List ParsedEdge)

private def parseEdgeAt (raw : List ℕ) (pos4 e : ℕ) : ParsedEdge :=
  let b1 := 9 + 9 * e
  let b4 := pos4 + 1 + 3 * e
  ((raw.getD (b1 + 1) 0, raw.getD (b1 + 2) 0),
   ((raw.getD (b1 + 3) 0, raw.getD (b1 + 4) 0),
    (raw.getD (b1 + 5) 0, raw.getD (b1 + 6) 0),
    (raw.getD (b1 + 7) 0, raw.getD (b1 + 8) 0)),
   (raw.getD (b4 + 1) 0, raw.getD (b4 + 2) 0))

private def parseEdgeTick : EdgeParseState → EdgeParseState :=
  Physical.Scan.forwardTick (fun p => p.1.1)
    (fun p acc e => acc.set e (parseEdgeAt p.2 p.1.2 e))

set_option maxHeartbeats 600000 in
private noncomputable def parseEdgeTickRegion : VerifiedRegion parseEdgeTick :=
  ((verified_action(fun s : EdgeParseState =>
      (parseEdgeAt s.1.2 s.1.1.2 (s.1.1.1 - s.2.2), s))).thenDo
    (verified_action(fun z : ParsedEdge × EdgeParseState =>
      (z.2.1, z.2.2.1.set (z.2.1.1.1 - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def parseEdgeAllocWork (p : EdgeParseFrame) : ℕ := p.1.1 + 2
private instance : Growth parseEdgeAllocWork := by unfold parseEdgeAllocWork; infer_instance

private theorem parseEdgeAlloc_cost (p : EdgeParseFrame) :
    (((Algorithm.appendRowsDefault ParsedEdge (fun q : EdgeParseFrame => q.1.1)).map
      (fun z => (z.1, z.2, z.1.1.1))).congr (fun _ => rfl)).cost p ≤ parseEdgeAllocWork p := by
  change p.1.1 + 1 + 1 ≤ p.1.1 + 2; omega

private noncomputable def parseEdgeAlloc :
    VerifiedRegion (fun p : EdgeParseFrame =>
      (p, List.replicate p.1.1 (default : ParsedEdge), p.1.1)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault ParsedEdge (fun q : EdgeParseFrame => q.1.1)).map
      (fun z => (z.1, z.2, z.1.1.1))).congr (fun _ => rfl),
    parseEdgeAllocWork, parseEdgeAlloc_cost)

private noncomputable def parseEdgeLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag parseEdgeTick) :=
  Physical.Scan.region parseEdgeTick parseEdgeTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := EdgeParseFrame) (A := List ParsedEdge)) Physical.Scan.flag))
    (fun _ => rfl)
    (fun M s h => by
      obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
      obtain ⟨hP1, hraw⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hm, _⟩ := SizeOK.pair_iff.mp hP1
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := sizeOK_pos_of_nat hm
      refine SizeOK.pair_iff.mpr ⟨hP, SizeOK.pair_iff.mpr ⟨?_, ?_⟩⟩
      · apply SizeOK.rowSet hacc
        simp only [parseEdgeAt, SizeOK.pair_iff, SizeOK.nat_iff]
        exact ⟨⟨getD_nat_lt hraw hMpos _, getD_nat_lt hraw hMpos _⟩,
          ⟨⟨getD_nat_lt hraw hMpos _, getD_nat_lt hraw hMpos _⟩,
           ⟨getD_nat_lt hraw hMpos _, getD_nat_lt hraw hMpos _⟩,
           ⟨getD_nat_lt hraw hMpos _, getD_nat_lt hraw hMpos _⟩⟩,
          ⟨getD_nat_lt hraw hMpos _, getD_nat_lt hraw hMpos _⟩⟩
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private def parseEdgesFn (p : EdgeParseFrame) : List ℕ × List ParsedEdge :=
  (p.2, (List.range p.1.1).map (parseEdgeAt p.2 p.1.2))

private noncomputable def parseEdgesRegion : VerifiedRegion parseEdgesFn :=
  ((parseEdgeAlloc.thenDo parseEdgeLoop).thenDo
    (verified_action(fun s : EdgeParseState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [parseEdgesFn, Countdown.output, Physical.Scan.remaining, parseEdgeTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

private theorem parseEdgesRegion_cost_le (p : EdgeParseFrame) :
    parseEdgesRegion.plan.cost p ≤ 5 * p.1.1 + 8 := by
  simp only [parseEdgesRegion, parseEdgeAlloc, parseEdgeLoop, Physical.Scan.region,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, parseEdgeAllocWork]
  change (p.1.1 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag parseEdgeTick
        parseEdgeTickRegion.plan.cost
        (p, List.replicate p.1.1 (default : ParsedEdge), p.1.1) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have hch := scan_charge_le (f := parseEdgeTick) (p := parseEdgeTickRegion.plan.cost) (B := 2)
    p.1.1 (p, List.replicate p.1.1 (default : ParsedEdge), p.1.1) (fun _ _ => by
      simp only [parseEdgeTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.action_cost]; omega)
  omega

/-! ## 3. Pass 2: Demand decoding (`n` steps) -/

private abbrev DemParseFrame := (ℕ × ℕ) × List ℕ
private abbrev DemParseState := Physical.Scan.State DemParseFrame (List FixedGrid.Parts)

private def parseDemAt (raw : List ℕ) (pos2 v : ℕ) : FixedGrid.Parts :=
  let b2 := pos2 + 1 + 3 * v
  (raw.getD (b2 + 1) 0, raw.getD (b2 + 2) 0)

private def parseDemTick : DemParseState → DemParseState :=
  Physical.Scan.forwardTick (fun p => p.1.1)
    (fun p acc v => acc.set v (parseDemAt p.2 p.1.2 v))

private def parseDemAllocWork (p : DemParseFrame) : ℕ := p.1.1 + 2
private instance : Growth parseDemAllocWork := by unfold parseDemAllocWork; infer_instance

private theorem parseDemAlloc_cost (p : DemParseFrame) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : DemParseFrame => q.1.1)).map
      (fun z => (z.1, z.2, z.1.1.1))).congr (fun _ => rfl)).cost p ≤ parseDemAllocWork p := by
  change p.1.1 + 1 + 1 ≤ p.1.1 + 2; omega

private noncomputable def parseDemAlloc :
    VerifiedRegion (fun p : DemParseFrame =>
      (p, List.replicate p.1.1 (default : FixedGrid.Parts), p.1.1)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : DemParseFrame => q.1.1)).map
      (fun z => (z.1, z.2, z.1.1.1))).congr (fun _ => rfl),
    parseDemAllocWork, parseDemAlloc_cost)

private noncomputable def parseDemLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag parseDemTick) :=
  Physical.Scan.region parseDemTick (verified_action(parseDemTick))
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := DemParseFrame) (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl)
    (fun M s h => by
      obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
      obtain ⟨hP1, hraw⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hn, _⟩ := SizeOK.pair_iff.mp hP1
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := sizeOK_pos_of_nat hn
      refine SizeOK.pair_iff.mpr ⟨hP, SizeOK.pair_iff.mpr ⟨?_, ?_⟩⟩
      · apply SizeOK.rowSet hacc
        exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (getD_nat_lt hraw hMpos _),
          SizeOK.nat_iff.mpr (getD_nat_lt hraw hMpos _)⟩
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private def parseDemsFn (p : DemParseFrame) : List ℕ × List FixedGrid.Parts :=
  (p.2, (List.range p.1.1).map (parseDemAt p.2 p.1.2))

private noncomputable def parseDemsRegion : VerifiedRegion parseDemsFn :=
  ((parseDemAlloc.thenDo parseDemLoop).thenDo
    (verified_action(fun s : DemParseState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [parseDemsFn, Countdown.output, Physical.Scan.remaining, parseDemTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

private theorem parseDemsRegion_cost_le (p : DemParseFrame) :
    parseDemsRegion.plan.cost p ≤ 4 * p.1.1 + 8 := by
  simp only [parseDemsRegion, parseDemAlloc, parseDemLoop, Physical.Scan.region,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, parseDemAllocWork]
  change (p.1.1 + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag parseDemTick
        (verified_action(parseDemTick)).plan.cost
        (p, List.replicate p.1.1 (default : FixedGrid.Parts), p.1.1) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only
  have hch := scan_charge_le (f := parseDemTick) (p := (verified_action(parseDemTick)).plan.cost)
    (B := 1) p.1.1 (p, List.replicate p.1.1 (default : FixedGrid.Parts), p.1.1) (fun _ _ => le_rfl)
  omega

/-! ## 4. Pass 3: Blocks, ascending local ranks, and `arity` (`J` steps) -/

private abbrev BlockRankFrame := (ℕ × ℕ × ℕ × ℕ) × List ℕ  -- ((J, K, pos5, 1), raw)
private abbrev BlockRankAcc := List ℕ × List ℕ × List ℕ × ℕ  -- (blocks, ranks, counts, arity)
private abbrev BlockRankState := Physical.Scan.State BlockRankFrame BlockRankAcc

private def blockRankStep (p : BlockRankFrame) (acc : BlockRankAcc) (j : ℕ) : BlockRankAcc :=
  let J := p.1.1
  let pos5 := p.1.2.2.1
  let b := p.2.getD (pos5 + 2 + 2 * j) 0
  let r := acc.2.2.1.getD b 0
  let r' := min J (r + 1)
  (acc.1.set j b, acc.2.1.set j r, acc.2.2.1.set b r', max acc.2.2.2 r')

private def blockRankTick : BlockRankState → BlockRankState :=
  Physical.Scan.forwardTick (fun p => p.1.1) blockRankStep

private noncomputable def blockRankTickRegion : VerifiedRegion blockRankTick :=
  verified_action(blockRankTick)

private def brAlloc1Work (p : BlockRankFrame) : ℕ := p.1.1 + 2
private instance : Growth brAlloc1Work := by unfold brAlloc1Work; infer_instance
private theorem brAlloc1_cost (p : BlockRankFrame) :
    (Algorithm.appendRowsDefault ℕ (fun q : BlockRankFrame => q.1.1)).cost p ≤ brAlloc1Work p := by
  change p.1.1 + 1 ≤ p.1.1 + 2; omega

private noncomputable def brAlloc1 :
    VerifiedRegion (fun p : BlockRankFrame => (p, List.replicate p.1.1 0)) :=
  verified_bounded(Algorithm.appendRowsDefault ℕ (fun q : BlockRankFrame => q.1.1),
    brAlloc1Work, brAlloc1_cost)

private def brAlloc2Work (p : BlockRankFrame × List ℕ) : ℕ := p.1.1.1 + 2
private instance : Growth brAlloc2Work := by unfold brAlloc2Work; infer_instance
private theorem brAlloc2_cost (p : BlockRankFrame × List ℕ) :
    (Algorithm.appendRowsDefault ℕ (fun q : BlockRankFrame × List ℕ => q.1.1.1)).cost p ≤
      brAlloc2Work p := by
  change p.1.1.1 + 1 ≤ p.1.1.1 + 2; omega

private noncomputable def brAlloc2 :
    VerifiedRegion (fun p : BlockRankFrame × List ℕ => (p, List.replicate p.1.1.1 0)) :=
  verified_bounded(Algorithm.appendRowsDefault ℕ (fun q : BlockRankFrame × List ℕ => q.1.1.1),
    brAlloc2Work, brAlloc2_cost)

private def brAlloc3Work (p : (BlockRankFrame × List ℕ) × List ℕ) : ℕ := p.1.1.1.2.1 + 2
private instance : Growth brAlloc3Work := by unfold brAlloc3Work; infer_instance
private theorem brAlloc3_cost (p : (BlockRankFrame × List ℕ) × List ℕ) :
    (Algorithm.appendRowsDefault ℕ (fun q : (BlockRankFrame × List ℕ) × List ℕ => q.1.1.1.2.1)).cost p ≤
      brAlloc3Work p := by
  change p.1.1.1.2.1 + 1 ≤ p.1.1.1.2.1 + 2; omega

private noncomputable def brAlloc3 :
    VerifiedRegion (fun p : (BlockRankFrame × List ℕ) × List ℕ =>
      (p, List.replicate p.1.1.1.2.1 0)) :=
  verified_bounded(
    Algorithm.appendRowsDefault ℕ (fun q : (BlockRankFrame × List ℕ) × List ℕ => q.1.1.1.2.1),
    brAlloc3Work, brAlloc3_cost)

private noncomputable def blockRankStartRegion :
    VerifiedRegion (fun p : BlockRankFrame =>
      (p, (List.replicate p.1.1 0, List.replicate p.1.1 0, List.replicate p.1.2.1 0, p.1.2.2.2), p.1.1)) :=
  (((brAlloc1.thenDo brAlloc2).thenDo brAlloc3).thenDo
    (verified_action(fun z : ((BlockRankFrame × List ℕ) × List ℕ) × List ℕ =>
      (z.1.1.1, (z.1.1.2, z.1.2, z.2, z.1.1.1.1.2.2.2), z.1.1.1.1.1)))).congr (fun _ => rfl)

private noncomputable def blockRankLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag blockRankTick) :=
  Physical.Scan.region blockRankTick blockRankTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := BlockRankFrame) (A := BlockRankAcc)) Physical.Scan.flag))
    (fun _ => rfl)
    (fun M s h => by
      obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
      obtain ⟨hHdr, hraw⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hJ, _⟩ := SizeOK.pair_iff.mp hHdr
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hbl, hacc2⟩ := SizeOK.pair_iff.mp hacc
      obtain ⟨hrk, hacc3⟩ := SizeOK.pair_iff.mp hacc2
      obtain ⟨hct, har⟩ := SizeOK.pair_iff.mp hacc3
      have hMpos : 0 < M := sizeOK_pos_of_nat hJ
      have hJlt : s.1.1.1 < M := SizeOK.nat_iff.mp hJ
      have hb_lt : s.1.2.getD (s.1.1.2.2.1 + 2 + 2 * (s.1.1.1 - s.2.2)) 0 < M :=
        getD_nat_lt hraw hMpos _
      have hr_lt : s.2.1.2.2.1.getD (s.1.2.getD (s.1.1.2.2.1 + 2 + 2 * (s.1.1.1 - s.2.2)) 0) 0 < M :=
        getD_nat_lt hct hMpos _
      have hr'_lt : min s.1.1.1 (s.2.1.2.2.1.getD (s.1.2.getD (s.1.1.2.2.1 + 2 + 2 * (s.1.1.1 - s.2.2)) 0) 0 + 1) < M :=
        (min_le_left _ _).trans_lt hJlt
      refine SizeOK.pair_iff.mpr ⟨hP, SizeOK.pair_iff.mpr ⟨?_, ?_⟩⟩
      · refine SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hbl (SizeOK.nat_iff.mpr hb_lt),
          SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hrk (SizeOK.nat_iff.mpr hr_lt),
            SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hct (SizeOK.nat_iff.mpr hr'_lt),
              SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp har) hr'_lt)⟩⟩⟩
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private def parseBlockRankFn (p : BlockRankFrame) : List ℕ × BlockRankAcc :=
  (p.2, (List.range p.1.1).foldl (blockRankStep p)
    (List.replicate p.1.1 0, List.replicate p.1.1 0, List.replicate p.1.2.1 0, p.1.2.2.2))

private noncomputable def parseBlockRankRegion : VerifiedRegion parseBlockRankFn :=
  ((blockRankStartRegion.thenDo blockRankLoop).thenDo
    (verified_action(fun s : BlockRankState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [parseBlockRankFn, Countdown.output, Physical.Scan.remaining, blockRankTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range'])

private theorem parseBlockRankRegion_cost_le (p : BlockRankFrame) :
    parseBlockRankRegion.plan.cost p ≤ 5 * p.1.1 + p.1.2.1 + 15 := by
  simp only [parseBlockRankRegion, blockRankStartRegion, brAlloc1, brAlloc2, brAlloc3,
    blockRankLoop, Physical.Scan.region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, brAlloc1Work, brAlloc2Work,
    brAlloc3Work]
  set st : BlockRankState :=
    (p, (List.replicate p.1.1 0, List.replicate p.1.1 0, List.replicate p.1.2.1 0, p.1.2.2.2), p.1.1)
  change ((p.1.1 + 2) + (p.1.1 + 2) + (p.1.2.1 + 2) + 1) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag blockRankTick
        blockRankTickRegion.plan.cost st + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only [st]
  have hch := scan_charge_le (f := blockRankTick) (p := blockRankTickRegion.plan.cost)
    (B := 1) p.1.1 st (fun _ _ => le_rfl)
  dsimp only [st] at hch
  omega

/-! ## 5. Pass 4 (Pass D1): Circuit header scan (`K` steps) -/

private abbrev CircHdrFrame := (ℕ × ℕ × ℕ) × List ℕ  -- ((K, pos6, cap), raw) where cap = raw.length + 1
private abbrev CircHdrAcc := List (ℕ × ℕ × ℕ) × List ℕ × (ℕ × ℕ × ℕ) -- (dir, rawPos, (pos, totalGates, sMax))
private abbrev CircHdrState := Physical.Scan.State CircHdrFrame CircHdrAcc

private def circHdrStep (p : CircHdrFrame) (acc : CircHdrAcc) (B : ℕ) : CircHdrAcc :=
  let cap := p.1.2.2
  let pos := acc.2.2.1
  let total := acc.2.2.2.1
  let sMax := acc.2.2.2.2
  let sz := min cap (p.2.getD pos 0 - 1)
  let outG := p.2.getD (pos + 2) 0
  let pos' := min cap (pos + 3 + 4 * sz)
  let total' := min cap (total + sz)
  (acc.1.set B (total, sz, outG), acc.2.1.set B pos, (pos', total', max sMax sz))

private def circHdrTick : CircHdrState → CircHdrState :=
  Physical.Scan.forwardTick (fun p => p.1.1) circHdrStep

private noncomputable def circHdrTickRegion : VerifiedRegion circHdrTick :=
  verified_action(circHdrTick)

private def chAlloc1Work (p : CircHdrFrame) : ℕ := p.1.1 + 2
private instance : Growth chAlloc1Work := by unfold chAlloc1Work; infer_instance
private theorem chAlloc1_cost (p : CircHdrFrame) :
    (Algorithm.appendRowsDefault (ℕ × ℕ × ℕ) (fun q : CircHdrFrame => q.1.1)).cost p ≤
      chAlloc1Work p := by
  change p.1.1 + 1 ≤ p.1.1 + 2; omega

private noncomputable def chAlloc1 :
    VerifiedRegion (fun p : CircHdrFrame => (p, List.replicate p.1.1 (0, 0, 0))) :=
  verified_bounded(Algorithm.appendRowsDefault (ℕ × ℕ × ℕ) (fun q : CircHdrFrame => q.1.1),
    chAlloc1Work, chAlloc1_cost)

private def chAlloc2Work (p : CircHdrFrame × List (ℕ × ℕ × ℕ)) : ℕ := p.1.1.1 + 2
private instance : Growth chAlloc2Work := by unfold chAlloc2Work; infer_instance
private theorem chAlloc2_cost (p : CircHdrFrame × List (ℕ × ℕ × ℕ)) :
    (Algorithm.appendRowsDefault ℕ (fun q : CircHdrFrame × List (ℕ × ℕ × ℕ) => q.1.1.1)).cost p ≤
      chAlloc2Work p := by
  change p.1.1.1 + 1 ≤ p.1.1.1 + 2; omega

private noncomputable def chAlloc2 :
    VerifiedRegion (fun p : CircHdrFrame × List (ℕ × ℕ × ℕ) => (p, List.replicate p.1.1.1 0)) :=
  verified_bounded(
    Algorithm.appendRowsDefault ℕ (fun q : CircHdrFrame × List (ℕ × ℕ × ℕ) => q.1.1.1),
    chAlloc2Work, chAlloc2_cost)

private noncomputable def circHdrStartRegion :
    VerifiedRegion (fun p : CircHdrFrame =>
      (p, (List.replicate p.1.1 (0, 0, 0), List.replicate p.1.1 0, (p.1.2.1, 0, 0)), p.1.1)) :=
  ((chAlloc1.thenDo chAlloc2).thenDo
    (verified_action(fun z : (CircHdrFrame × List (ℕ × ℕ × ℕ)) × List ℕ =>
      (z.1.1, (z.1.2, z.2, (z.1.1.1.2.1, 0, 0)), z.1.1.1.1)))).congr (fun _ => rfl)

private noncomputable def circHdrLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag circHdrTick) :=
  Physical.Scan.region circHdrTick circHdrTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := CircHdrFrame) (A := CircHdrAcc)) Physical.Scan.flag))
    (fun _ => rfl)
    (fun M s h => by
      obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
      obtain ⟨hP1, hraw⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hK, hP2⟩ := SizeOK.pair_iff.mp hP1
      obtain ⟨_, hcap⟩ := SizeOK.pair_iff.mp hP2
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hdir, hacc2⟩ := SizeOK.pair_iff.mp hacc
      obtain ⟨hrpos, hacc3⟩ := SizeOK.pair_iff.mp hacc2
      obtain ⟨hpos, hacc4⟩ := SizeOK.pair_iff.mp hacc3
      obtain ⟨htot, hsmax⟩ := SizeOK.pair_iff.mp hacc4
      have hMpos : 0 < M := sizeOK_pos_of_nat hK
      have hcap_lt : s.1.1.2.2 < M := SizeOK.nat_iff.mp hcap
      have hsz_lt : min s.1.1.2.2 (s.1.2.getD s.2.1.2.2.1 0 - 1) < M :=
        (min_le_left _ _).trans_lt hcap_lt
      have hout_lt : s.1.2.getD (s.2.1.2.2.1 + 2) 0 < M := getD_nat_lt hraw hMpos _
      refine SizeOK.pair_iff.mpr ⟨hP, SizeOK.pair_iff.mpr ⟨?_, ?_⟩⟩
      · refine SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hdir
          (SizeOK.pair_iff.mpr ⟨htot, SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hsz_lt, SizeOK.nat_iff.mpr hout_lt⟩⟩),
          SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hrpos hpos,
            SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hcap_lt),
              SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hcap_lt),
                SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hsmax) hsz_lt)⟩⟩⟩⟩
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private def parseCircHdrFn (p : CircHdrFrame) : List ℕ × CircHdrAcc :=
  (p.2, (List.range p.1.1).foldl (circHdrStep p)
    (List.replicate p.1.1 (0, 0, 0), List.replicate p.1.1 0, (p.1.2.1, 0, 0)))

private noncomputable def parseCircHdrRegion : VerifiedRegion parseCircHdrFn :=
  ((circHdrStartRegion.thenDo circHdrLoop).thenDo
    (verified_action(fun s : CircHdrState => (s.1.2, s.2.1)))).congr (fun p => by
      dsimp only [parseCircHdrFn, Countdown.output, Physical.Scan.remaining, circHdrTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range'])

private theorem parseCircHdrRegion_cost_le (p : CircHdrFrame) :
    parseCircHdrRegion.plan.cost p ≤ 5 * p.1.1 + 12 := by
  simp only [parseCircHdrRegion, circHdrStartRegion, chAlloc1, chAlloc2, circHdrLoop,
    Physical.Scan.region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, chAlloc1Work, chAlloc2Work]
  set st : CircHdrState :=
    (p, (List.replicate p.1.1 (0, 0, 0), List.replicate p.1.1 0, (p.1.2.1, 0, 0)), p.1.1)
  change ((p.1.1 + 2) + (p.1.1 + 2) + 1) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag circHdrTick
        circHdrTickRegion.plan.cost st + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only [st]
  have hch := scan_charge_le (f := circHdrTick) (p := circHdrTickRegion.plan.cost)
    (B := 1) p.1.1 st (fun _ _ => le_rfl)
  dsimp only [st] at hch
  omega

/-! ## 6. Pass 5 (Pass D2): Gate localization & capped degree (`K + totalGates` steps) -/

private abbrev GatePassFrame :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×  -- (K, U, degCap, 5, totalGates)
  List ℕ ×                -- raw
  List ℕ ×                -- ranks
  List (ℕ × ℕ × ℕ) ×      -- dir
  List ℕ                  -- rawPos

private abbrev GatePassAcc :=
  (ℕ × ℕ × ℕ) ×           -- (bIdx, lIdx, degMax)
  List RatRow ×           -- rows
  List ℕ                  -- degs

private abbrev GatePassState := Physical.Scan.State GatePassFrame GatePassAcc

private def mkParsedRatRow (U : ℕ) (ranks : List ℕ) (tag a b : ℕ) : RatRow :=
  let one := min U 1
  if tag = 0 then (0, ranks.getD a 0, 0, ((0, 0), one))
  else if tag = 1 then (1, 0, 0, ((a, 0), U))
  else if tag = 2 then (2, a, b, ((0, 0), one))
  else if tag = 3 then (3, a, b, ((0, 0), one))
  else if tag = 4 then (4, a, b, ((0, 0), one))
  else (0, 0, 0, ((0, 0), one))

private def mkParsedGateDeg (degCap : ℕ) (degs : List ℕ) (off tag a b : ℕ) : ℕ :=
  if tag = 0 ∨ tag = 1 then min degCap 1
  else if tag = 2 then min degCap (max (degs.getD (off + a) 0) (degs.getD (off + b) 0))
  else if tag = 3 ∨ tag = 4 then min degCap (degs.getD (off + a) 0 + degs.getD (off + b) 0)
  else 0

private def gatePassStep (p : GatePassFrame) (acc : GatePassAcc) (_ : ℕ) : GatePassAcc :=
  let K := p.1.1
  let U := p.1.2.1
  let degCap := p.1.2.2.1
  let raw := p.2.1
  let ranks := p.2.2.1
  let dir := p.2.2.2.1
  let rawPos := p.2.2.2.2
  let bIdx := acc.1.1
  let lIdx := acc.1.2.1
  let degMax := acc.1.2.2
  if bIdx < K then
    let entry := dir.getD bIdx (0, 0, 0)
    let off := entry.1
    let sz := entry.2.1
    let outG := entry.2.2
    if lIdx < sz then
      let gpos := rawPos.getD bIdx 0 + 3 + 4 * lIdx
      let tag := raw.getD (gpos + 1) 0
      let a := raw.getD (gpos + 2) 0
      let b := raw.getD (gpos + 3) 0
      let row := mkParsedRatRow U ranks tag a b
      let dg := mkParsedGateDeg degCap acc.2.2 off tag a b
      ((bIdx, min sz (lIdx + 1), degMax),
       acc.2.1.set (off + lIdx) row,
       acc.2.2.set (off + lIdx) dg)
    else
      let outDeg := acc.2.2.getD (off + outG) 0
      ((min K (bIdx + 1), 0, max degMax outDeg), acc.2.1, acc.2.2)
  else
    acc

private def gatePassTick : GatePassState → GatePassState :=
  Physical.Scan.forwardTick (fun p => p.1.1 + p.1.2.2.2.2) gatePassStep

private def gpAlloc1Work (p : GatePassFrame) : ℕ := p.1.2.2.2.2 + 2
private instance : Growth gpAlloc1Work := by unfold gpAlloc1Work; infer_instance
private theorem gpAlloc1_cost (p : GatePassFrame) :
    (Algorithm.appendRowsDefault RatRow (fun q : GatePassFrame => q.1.2.2.2.2)).cost p ≤
      gpAlloc1Work p := by
  change p.1.2.2.2.2 + 1 ≤ p.1.2.2.2.2 + 2; omega

private noncomputable def gpAlloc1 :
    VerifiedRegion (fun p : GatePassFrame => (p, List.replicate p.1.2.2.2.2 (default : RatRow))) :=
  verified_bounded(Algorithm.appendRowsDefault RatRow (fun q : GatePassFrame => q.1.2.2.2.2),
    gpAlloc1Work, gpAlloc1_cost)

private def gpAlloc2Work (p : GatePassFrame × List RatRow) : ℕ := p.1.1.2.2.2.2 + 2
private instance : Growth gpAlloc2Work := by unfold gpAlloc2Work; infer_instance
private theorem gpAlloc2_cost (p : GatePassFrame × List RatRow) :
    (Algorithm.appendRowsDefault ℕ (fun q : GatePassFrame × List RatRow => q.1.1.2.2.2.2)).cost p ≤
      gpAlloc2Work p := by
  change p.1.1.2.2.2.2 + 1 ≤ p.1.1.2.2.2.2 + 2; omega

private noncomputable def gpAlloc2 :
    VerifiedRegion (fun p : GatePassFrame × List RatRow => (p, List.replicate p.1.1.2.2.2.2 0)) :=
  verified_bounded(
    Algorithm.appendRowsDefault ℕ (fun q : GatePassFrame × List RatRow => q.1.1.2.2.2.2),
    gpAlloc2Work, gpAlloc2_cost)

private noncomputable def gatePassStartRegion :
    VerifiedRegion (fun p : GatePassFrame =>
      (p, ((0, 0, min p.1.2.2.1 1), List.replicate p.1.2.2.2.2 (default : RatRow),
        List.replicate p.1.2.2.2.2 0), p.1.1 + p.1.2.2.2.2)) :=
  ((gpAlloc1.thenDo gpAlloc2).thenDo
    (verified_action(fun z : (GatePassFrame × List RatRow) × List ℕ =>
      (z.1.1, ((0, 0, min z.1.1.1.2.2.1 1), z.1.2, z.2),
       z.1.1.1.1 + z.1.1.1.2.2.2.2)))).congr (fun _ => rfl)

private abbrev GateTickPrep :=
  (ℕ × ℕ × ℕ × ℕ) × (RatRow × ℕ) × GatePassState  -- ((doGate, off+lIdx, newL, newB), (row, dg), s)

set_option maxHeartbeats 800000 in
private noncomputable def gatePassTickRegion : VerifiedRegion gatePassTick :=
  let s1 := verified_action(fun s : GatePassState =>
    let p := s.1
    let acc := s.2.1
    let K := p.1.1
    let U := p.1.2.1
    let degCap := p.1.2.2.1
    let bIdx := acc.1.1
    let lIdx := acc.1.2.1
    let entry := p.2.2.2.1.getD bIdx (0, 0, 0)
    let off := entry.1
    let sz := entry.2.1
    let outG := entry.2.2
    let gpos := p.2.2.2.2.getD bIdx 0 + 3 + 4 * lIdx
    let tag := p.2.1.getD (gpos + 1) 0
    let a := p.2.1.getD (gpos + 2) 0
    let b := p.2.1.getD (gpos + 3) 0
    let row := mkParsedRatRow U p.2.2.1 tag a b
    let dg := mkParsedGateDeg degCap acc.2.2 off tag a b
    let outDeg := acc.2.2.getD (off + outG) 0
    let kind := if bIdx < K then (if lIdx < sz then 1 else 2) else 0
    (((kind, off + lIdx, min sz (lIdx + 1), min K (bIdx + 1)), (row, dg), (outDeg, s))))
  let s2 := verified_action(fun z : ((ℕ × ℕ × ℕ × ℕ) × (RatRow × ℕ) × (ℕ × GatePassState)) =>
    let kind := z.1.1
    let idx := z.1.2.1
    let newL := z.1.2.2.1
    let newB := z.1.2.2.2
    let row := z.2.1.1
    let dg := z.2.1.2
    let outDeg := z.2.2.1
    let s := z.2.2.2
    let acc := s.2.1
    if kind = 1 then
      (s.1, ((acc.1.1, newL, acc.1.2.2), acc.2.1.set idx row, acc.2.2.set idx dg), s.2.2 - 1)
    else if kind = 2 then
      (s.1, ((newB, 0, max acc.1.2.2 outDeg), acc.2.1, acc.2.2), s.2.2 - 1)
    else
      (s.1, acc, s.2.2 - 1))
  (s1.thenDo s2).congr (fun s => by
    dsimp only [gatePassTick, Physical.Scan.forwardTick, gatePassStep]
    by_cases h1 : s.2.1.1.1 < s.1.1.1
    · by_cases h2 : s.2.1.1.2.1 < (s.1.2.2.2.1.getD s.2.1.1.1 (0, 0, 0)).2.1
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, OfNat.ofNat_ne_one]
    · simp only [h1, ↓reduceIte]
      rfl)

private theorem sizeOK_mkParsedRatRow {M U tag a b : ℕ} {ranks : List ℕ}
    (htag : tag < M) (hU : U < M) (hr : SizeOK M ranks) (ha : a < M) (hb : b < M) :
    SizeOK M (mkParsedRatRow U ranks tag a b) := by
  have hM0 : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hU
  have hone : min U 1 < M := (min_le_left _ _).trans_lt hU
  have hrk : ranks.getD a 0 < M := getD_nat_lt hr hM0 a
  unfold mkParsedRatRow
  dsimp only
  split_ifs with h0 h1 h2 h3 h4 <;> simp only [SizeOK.pair_iff, SizeOK.nat_iff]
  · exact ⟨hM0, hrk, hM0, ⟨hM0, hM0⟩, hone⟩
  · exact ⟨by omega, hM0, hM0, ⟨ha, hM0⟩, hU⟩
  · exact ⟨by omega, ha, hb, ⟨hM0, hM0⟩, hone⟩
  · exact ⟨by omega, ha, hb, ⟨hM0, hM0⟩, hone⟩
  · exact ⟨by omega, ha, hb, ⟨hM0, hM0⟩, hone⟩
  · exact ⟨hM0, hM0, hM0, ⟨hM0, hM0⟩, hone⟩

private theorem sizeOK_mkParsedGateDeg {M degCap off tag a b : ℕ} {degs : List ℕ}
    (hM0 : 0 < M) (hd : degCap < M) :
    SizeOK M (mkParsedGateDeg degCap degs off tag a b) := by
  unfold mkParsedGateDeg
  apply SizeOK.nat_iff.mpr
  split_ifs
  · exact (min_le_left _ _).trans_lt hd
  · exact (min_le_left _ _).trans_lt hd
  · exact (min_le_left _ _).trans_lt hd
  · exact hM0

private noncomputable def gatePassLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag gatePassTick) :=
  Physical.Scan.region gatePassTick gatePassTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := GatePassFrame) (A := GatePassAcc)) Physical.Scan.flag))
    (fun _ => rfl)
    (fun M s h => by
      obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
      obtain ⟨hP1, hP2⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hK, hP12⟩ := SizeOK.pair_iff.mp hP1
      obtain ⟨hU, hP13⟩ := SizeOK.pair_iff.mp hP12
      obtain ⟨hdc, _⟩ := SizeOK.pair_iff.mp hP13
      obtain ⟨hraw, hP22⟩ := SizeOK.pair_iff.mp hP2
      obtain ⟨hrk, hP23⟩ := SizeOK.pair_iff.mp hP22
      obtain ⟨hdir, _⟩ := SizeOK.pair_iff.mp hP23
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      obtain ⟨hacc1, hacc2⟩ := SizeOK.pair_iff.mp hacc
      obtain ⟨hbIdx, hacc12⟩ := SizeOK.pair_iff.mp hacc1
      obtain ⟨_, hdMax⟩ := SizeOK.pair_iff.mp hacc12
      obtain ⟨hrows, hdegs⟩ := SizeOK.pair_iff.mp hacc2
      have hUlt : s.1.1.2.1 < M := SizeOK.nat_iff.mp hU
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hUlt
      have hKlt : s.1.1.1 < M := SizeOK.nat_iff.mp hK
      have hdclt : s.1.1.2.2.1 < M := SizeOK.nat_iff.mp hdc
      have hrem' : SizeOK M (s.2.2 - 1) :=
        SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem))
      refine SizeOK.pair_iff.mpr ⟨hP, SizeOK.pair_iff.mpr ⟨?_, hrem'⟩⟩
      dsimp only [gatePassTick, Physical.Scan.forwardTick, gatePassStep]
      split_ifs with h1 h2
      · have hent := SizeOK.rowGet (i := s.2.1.1.1) hdir (sizeOK_default_dir hMpos)
        have hszlt : (s.1.2.2.2.1.getD s.2.1.1.1 (0, 0, 0)).2.1 < M := by
          have h0 : ((s.1.2.2.2.1[s.2.1.1.1]?).getD (default : ℕ × ℕ × ℕ)).2.1 < M :=
            SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hent).2).1
          simpa [List.getD_eq_getElem?_getD, default] using h0
        have hrowOK := sizeOK_mkParsedRatRow
          (getD_nat_lt hraw hMpos (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 1))
          hUlt hrk
          (getD_nat_lt hraw hMpos (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 2))
          (getD_nat_lt hraw hMpos (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 3))
        have hdgOK := sizeOK_mkParsedGateDeg (degs := s.2.1.2.2) (off := (s.1.2.2.2.1.getD s.2.1.1.1 (0, 0, 0)).1)
          (tag := s.1.2.1.getD (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 1) 0)
          (a := s.1.2.1.getD (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 2) 0)
          (b := s.1.2.1.getD (s.1.2.2.2.2.getD s.2.1.1.1 0 + 3 + 4 * s.2.1.1.2.1 + 3) 0)
          hMpos hdclt
        refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hbIdx, SizeOK.pair_iff.mpr ⟨
          SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hszlt), hdMax⟩⟩,
          SizeOK.pair_iff.mpr ⟨SizeOK.rowSet hrows hrowOK, SizeOK.rowSet hdegs hdgOK⟩⟩
      · have hout := getD_nat_lt hdegs hMpos ((s.1.2.2.2.1.getD s.2.1.1.1 (0, 0, 0)).1 +
          (s.1.2.2.2.1.getD s.2.1.1.1 (0, 0, 0)).2.2)
        refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨
          SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hKlt),
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hMpos,
            SizeOK.nat_iff.mpr (max_lt (SizeOK.nat_iff.mp hdMax) hout)⟩⟩,
          SizeOK.pair_iff.mpr ⟨hrows, hdegs⟩⟩
      · exact hacc)

private def gatePassFn (p : GatePassFrame) :
    List ℕ × List (ℕ × ℕ × ℕ) × ℕ × List RatRow :=
  let acc := (List.range (p.1.1 + p.1.2.2.2.2)).foldl (gatePassStep p)
    ((0, 0, min p.1.2.2.1 1), List.replicate p.1.2.2.2.2 (default : RatRow),
     List.replicate p.1.2.2.2.2 0)
  (p.2.1, p.2.2.2.1, acc.1.2.2, acc.2.1)

private noncomputable def gatePassRegion : VerifiedRegion gatePassFn :=
  ((gatePassStartRegion.thenDo gatePassLoop).thenDo
    (verified_action(fun s : GatePassState =>
      (s.1.2.1, s.1.2.2.2.1, s.2.1.1.2.2, s.2.1.2.1)))).congr (fun p => by
      dsimp only [gatePassFn, Countdown.output, Physical.Scan.remaining, gatePassTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range'])

private theorem gatePassRegion_cost_le (p : GatePassFrame) :
    gatePassRegion.plan.cost p ≤ 4 * p.1.1 + 6 * p.1.2.2.2.2 + 12 := by
  simp only [gatePassRegion, gatePassStartRegion, gpAlloc1, gpAlloc2, gatePassLoop,
    Physical.Scan.region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.ofBound_cost, gpAlloc1Work, gpAlloc2Work]
  set st : GatePassState :=
    (p, ((0, 0, min p.1.2.2.1 1), List.replicate p.1.2.2.2.2 (default : RatRow),
      List.replicate p.1.2.2.2.2 0), p.1.1 + p.1.2.2.2.2)
  change ((p.1.2.2.2.2 + 2) + (p.1.2.2.2.2 + 2) + 1) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag gatePassTick
        gatePassTickRegion.plan.cost st + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining; dsimp only [st]
  have hch := scan_charge_le (f := gatePassTick) (p := gatePassTickRegion.plan.cost) (B := 2)
    (p.1.1 + p.1.2.2.2.2) st (fun _ _ => by
      simp only [gatePassTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.action_cost]; omega)
  dsimp only [st] at hch
  omega

/-! ## 7. Full `parseHigh` and `parseHighRegion` -/

private abbrev ParseHdr :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) × ℕ  -- (((n,m,J,K),(U,eps,delta)), (pos2,pos4,pos5,pos6), degCap)

/-- Flat linear-time parser reading `(Code.encode (HighData.sections d), degCap)` and returning
`(ParsedHigh, CircuitStore)`. Exact whenever `d.degree ≤ degCap`. -/
def parseHigh (inp : List ℕ × ℕ) : ParsedHigh × CircuitStore :=
  let raw := inp.1
  let degCap := inp.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let eps := raw.getD 6 0
  let delta := raw.getD 7 0
  let pos2 := 9 + 9 * m
  let pos3 := pos2 + 1 + 3 * n
  let J := raw.getD (pos3 + 2) 0
  let K := raw.getD (pos3 + 3) 0
  let pos4 := pos3 + 4
  let pos5 := pos4 + 1 + 3 * m
  let pos6 := pos5 + 1 + 2 * J
  let p1 := parseEdgesFn ((m, pos4), raw)
  let p2 := parseDemsFn ((n, pos2), p1.1)
  let p3 := parseBlockRankFn ((J, K, pos5, 1), p2.1)
  let p4 := parseCircHdrFn ((K, pos6, p3.1.length + 1), p3.1)
  let dir := p4.2.1
  let rawPos := p4.2.2.1
  let posEnd := p4.2.2.2.1
  let totalGates := p4.2.2.2.2.1
  let sMax := p4.2.2.2.2.2
  let p5 := gatePassFn ((K, U, degCap, 5, totalGates), p4.1, p3.2.2.1, dir, rawPos)
  let rawFinal := p5.1
  let dirFinal := p5.2.1
  let degMax := max 1 p5.2.2.1
  let rowsFinal := p5.2.2.2
  let pExp := rawFinal.getD (posEnd + 2) 0
  let lo := rawFinal.getD (posEnd + 3) 0
  let hi := rawFinal.getD (posEnd + 4) 0
  let Q := max 1 (max sMax degMax)
  ((((n, m, J, K), (U, eps, delta)),
    (pExp, lo, hi),
    (sMax, degMax, p3.2.2.2.2),
    p1.2, p2.2, p3.2.1),
   (Q, dirFinal, rowsFinal))

private noncomputable def parseHighStep1 :
    VerifiedRegion (fun inp : List ℕ × ℕ =>
      let raw := inp.1
      let degCap := inp.2
      let n := raw.getD 3 0
      let m := raw.getD 4 0
      let U := raw.getD 5 0
      let eps := raw.getD 6 0
      let delta := raw.getD 7 0
      let pos2 := 9 + 9 * m
      let pos3 := pos2 + 1 + 3 * n
      let J := raw.getD (pos3 + 2) 0
      let K := raw.getD (pos3 + 3) 0
      let pos4 := pos3 + 4
      let pos5 := pos4 + 1 + 3 * m
      let pos6 := pos5 + 1 + 2 * J
      let hdr : ParseHdr := (((n, m, J, K), (U, eps, delta)), (pos2, pos4, pos5, pos6), degCap)
      let p1 := parseEdgesFn ((m, pos4), raw)
      let p2 := parseDemsFn ((n, pos2), p1.1)
      ((p2.1, p1.2, p2.2), hdr)) :=
  let s0 := verified_action(fun inp : List ℕ × ℕ =>
    let raw := inp.1
    let degCap := inp.2
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let U := raw.getD 5 0
    let eps := raw.getD 6 0
    let delta := raw.getD 7 0
    let pos2 := 9 + 9 * m
    let pos3 := pos2 + 1 + 3 * n
    let J := raw.getD (pos3 + 2) 0
    let K := raw.getD (pos3 + 3) 0
    let pos4 := pos3 + 4
    let pos5 := pos4 + 1 + 3 * m
    let pos6 := pos5 + 1 + 2 * J
    let hdr : ParseHdr := (((n, m, J, K), (U, eps, delta)), (pos2, pos4, pos5, pos6), degCap)
    (((m, pos4), raw), hdr))
  let s1 := s0.thenDo (parseEdgesRegion.first ParseHdr)
  let s2 := (s1.thenDo (verified_action(fun z : (List ℕ × List ParsedEdge) × ParseHdr =>
    (((z.2.1.1.1, z.2.2.1.1), z.1.1), (z.1.2, z.2))))).thenDo
    (parseDemsRegion.first (List ParsedEdge × ParseHdr))
  (s2.thenDo (verified_action(fun z : (List ℕ × List FixedGrid.Parts) × (List ParsedEdge × ParseHdr) =>
    ((z.1.1, z.2.1, z.1.2), z.2.2)))).congr (fun _ => rfl)

private noncomputable def parseHighStep2 :
    VerifiedRegion (fun z : (List ℕ × List ParsedEdge × List FixedGrid.Parts) × ParseHdr =>
      let hdr := z.2
      let J := hdr.1.1.2.2.1
      let K := hdr.1.1.2.2.2
      let pos5 := hdr.2.1.2.2.1
      let pos6 := hdr.2.1.2.2.2
      let p3 := parseBlockRankFn ((J, K, pos5, 1), z.1.1)
      let p4 := parseCircHdrFn ((K, pos6, p3.1.length + 1), p3.1)
      ((p4.1, p3.2.2.1, p4.2), (z.1.2.1, z.1.2.2, p3.2.1, p3.2.2.2.2, hdr))) :=
  let s1 := (verified_action(fun z : (List ℕ × List ParsedEdge × List FixedGrid.Parts) × ParseHdr =>
    let hdr := z.2
    (((hdr.1.1.2.2.1, hdr.1.1.2.2.2, hdr.2.1.2.2.1, 1), z.1.1), (z.1.2.1, z.1.2.2, hdr)))).thenDo
    (parseBlockRankRegion.first (List ParsedEdge × List FixedGrid.Parts × ParseHdr))
  let s2 := (s1.thenDo (verified_action(fun z : (List ℕ × BlockRankAcc) ×
      (List ParsedEdge × List FixedGrid.Parts × ParseHdr) =>
    let hdr := z.2.2.2
    (((hdr.1.1.2.2.2, hdr.2.1.2.2.2, z.1.1.length + 1), z.1.1),
     (z.1.2.2.1, z.2.1, z.2.2.1, z.1.2.1, z.1.2.2.2.2, hdr))))).thenDo
    (parseCircHdrRegion.first (List ℕ × List ParsedEdge × List FixedGrid.Parts × List ℕ × ℕ × ParseHdr))
  (s2.thenDo (verified_action(fun z : (List ℕ × CircHdrAcc) ×
      (List ℕ × List ParsedEdge × List FixedGrid.Parts × List ℕ × ℕ × ParseHdr) =>
    ((z.1.1, z.2.1, z.1.2), (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))))).congr
    (fun _ => rfl)

/-- Compiled linear-time `VerifiedRegion` for `parseHigh`. -/
noncomputable def parseHighRegion : VerifiedRegion parseHigh :=
  let s3 := ((parseHighStep1.thenDo parseHighStep2).thenDo
    (verified_action(fun z : (List ℕ × List ℕ × CircHdrAcc) ×
        (List ParsedEdge × List FixedGrid.Parts × List ℕ × ℕ × ParseHdr) =>
      let hdr := z.2.2.2.2.2
      let K := hdr.1.1.2.2.2
      let U := hdr.1.2.1
      let degCap := hdr.2.2
      let dir := z.1.2.2.1
      let rawPos := z.1.2.2.2.1
      let posEnd := z.1.2.2.2.2.1
      let totalGates := z.1.2.2.2.2.2.1
      let sMax := z.1.2.2.2.2.2.2
      (((K, U, degCap, 5, totalGates), z.1.1, z.1.2.1, dir, rawPos),
       (posEnd, sMax, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, hdr))))).thenDo
    (gatePassRegion.first (ℕ × ℕ × List ParsedEdge × List FixedGrid.Parts × List ℕ × ℕ × ParseHdr))
  (s3.thenDo (verified_action(fun z : (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × List RatRow) ×
      (ℕ × ℕ × List ParsedEdge × List FixedGrid.Parts × List ℕ × ℕ × ParseHdr) =>
    let rawFinal := z.1.1
    let dirFinal := z.1.2.1
    let degMax := max 1 z.1.2.2.1
    let rowsFinal := z.1.2.2.2
    let posEnd := z.2.1
    let sMax := z.2.2.1
    let edges := z.2.2.2.1
    let dems := z.2.2.2.2.1
    let blocks := z.2.2.2.2.2.1
    let arity := z.2.2.2.2.2.2.1
    let hdr := z.2.2.2.2.2.2.2
    let pExp := rawFinal.getD (posEnd + 2) 0
    let lo := rawFinal.getD (posEnd + 3) 0
    let hi := rawFinal.getD (posEnd + 4) 0
    let Q := max 1 (max sMax degMax)
    ((hdr.1, (pExp, lo, hi), (sMax, degMax, arity), edges, dems, blocks),
     (Q, dirFinal, rowsFinal))))).congr (fun _ => rfl)

/-! ## 8. Exactness & linear cost of `parseHigh` on valid `HighInput`s -/

private theorem circHdr_totalGates_le (p : CircHdrFrame) :
    (parseCircHdrFn p).2.2.2.2.1 ≤ p.1.2.2 := by
  unfold parseCircHdrFn
  dsimp only
  have aux : ∀ (l : List ℕ) (acc : CircHdrAcc),
      acc.2.2.2.1 ≤ p.1.2.2 → (l.foldl (circHdrStep p) acc).2.2.2.1 ≤ p.1.2.2 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc _
      exact ih _ (min_le_left _ _)
  exact aux _ _ (Nat.zero_le _)

/-- Unconditional cost bound for `parseHighRegion` on ANY `(raw, degCap)`: linear in
`raw.length + n + m + J + K + 1`. -/
theorem parseHighRegion_cost_raw (raw : List ℕ) (degCap : ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let pos3 := 9 + 9 * m + 1 + 3 * n
    let J := raw.getD (pos3 + 2) 0
    let K := raw.getD (pos3 + 3) 0
    parseHighRegion.plan.cost (raw, degCap) ≤
      4 * n + 5 * m + 5 * J + 10 * K + 6 * raw.length + 70 := by
  simp only [parseHighRegion, parseHighStep1, parseHighStep2,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := raw.getD 3 0
  set m := raw.getD 4 0
  set U := raw.getD 5 0
  set pos2 := 9 + 9 * m
  set pos3 := pos2 + 1 + 3 * n
  set J := raw.getD (pos3 + 2) 0
  set K := raw.getD (pos3 + 3) 0
  set pos4 := pos3 + 4
  set pos5 := pos4 + 1 + 3 * m
  set pos6 := pos5 + 1 + 2 * J
  have h1 := parseEdgesRegion_cost_le ((m, pos4), raw)
  have h2 := parseDemsRegion_cost_le ((n, pos2), raw)
  have h3 := parseBlockRankRegion_cost_le ((J, K, pos5, 1), raw)
  have h4 := parseCircHdrRegion_cost_le ((K, pos6, raw.length + 1), raw)
  have htot := circHdr_totalGates_le ((K, pos6, raw.length + 1), raw)
  have h5 := gatePassRegion_cost_le
    ((K, U, degCap, 5, (parseCircHdrFn ((K, pos6, raw.length + 1), raw)).2.2.2.2.1),
     (parseCircHdrFn ((K, pos6, raw.length + 1), raw)).1,
     (parseBlockRankFn ((J, K, pos5, 1), raw)).2.2.1,
     (parseCircHdrFn ((K, pos6, raw.length + 1), raw)).2.1,
     (parseCircHdrFn ((K, pos6, raw.length + 1), raw)).2.2.1)
  dsimp only [parseEdgesFn, parseDemsFn, parseBlockRankFn, parseCircHdrFn] at h1 h2 h3 h4 h5 htot ⊢
  omega

/-! ### Exact wire-decoding lemmas for `Code.encode (HighData.sections d)` -/

private theorem encode_nat_eq (a : ℕ) : Formalgo.Code.encode (Value := ℕ) a = [a] := rfl

private theorem encode_list_nat (xs : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change [xs.length] ++ xs.flatMap (fun a => [a]) = xs.length :: xs
  simp [List.flatMap_singleton']

private theorem encode_table (t : List (List ℕ)) :
    Formalgo.Code.encode (Value := ℕ) t = t.length :: t.flatMap (fun r => r.length :: r) := by
  change [t.length] ++ t.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  rw [List.singleton_append]
  congr 1
  exact List.flatMap_congr fun r _ => encode_list_nat r

private theorem gateRows_row_len (U : ℕ) {J n : ℕ} (dag : DAG J n) :
    ∀ r ∈ gateRows U dag, r.length = 3 := by
  induction dag with
  | empty => intro r hr; simp [gateRows] at hr
  | snoc d g ih =>
    intro r hr
    simp only [gateRows, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ih r hr
    · cases g <;> rfl

private theorem flatMap_drop_take_local {α β : Type} (l : List α) (f : α → List β) (i : ℕ)
    (hi : i < l.length) :
    ((l.flatMap f).drop ((l.take i).foldl (fun acc a => acc + (f a).length) 0)).take
      (f l[i]).length = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, List.drop_zero, List.flatMap_cons,
        List.getElem_cons_zero, List.take_left]
    | succ i =>
      simp only [List.take_succ_cons, List.foldl_cons, List.flatMap_cons,
        List.getElem_cons_succ, Nat.zero_add]
      have hfold : ∀ (ys : List α) (a : ℕ),
          ys.foldl (fun acc y => acc + (f y).length) a =
            a + ys.foldl (fun acc y => acc + (f y).length) 0 := by
        intro ys
        induction ys with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihy (a + (f y).length), ihy ((f y).length), Nat.add_assoc]
      rw [hfold, ← List.drop_drop, List.drop_left]
      exact ih i (by simpa using hi)

private theorem encode_tables (ss : List (List (List ℕ))) :
    Formalgo.Code.encode (Value := ℕ) ss = ss.length :: ss.flatMap (Formalgo.Code.encode (Value := ℕ)) :=
  rfl

private theorem getD_append_left {α : Type} (xs ys : List α) (d : α) (i : ℕ) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (xs ys : List α) (d : α) (i : ℕ) :
    (xs ++ ys).getD (xs.length + i) d = ys.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right xs.length i)]

private theorem flatMap_uniform_length {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hc x (by simp), ih (fun a ha => hc a (by simp [ha])), Nat.add_comm]

private theorem flatMap_uniform_getD {α β : Type} (l : List α) (f : α → List β) (c : ℕ) (d : β)
    (hc : ∀ a ∈ l, (f a).length = c) (i j : ℕ) (hi : i < l.length) (hj : j < c) :
    (l.flatMap f).getD (i * c + j) d = (f l[i]).getD j d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact getD_append_left _ _ d j (by rw [hc x (by simp)]; exact hj)
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul]
      have hlen : (f x).length = c := hc x (by simp)
      have hidx : i * c + c + j = (f x).length + (i * c + j) := by omega
      rw [hidx, getD_append_right]
      exact ih (fun a ha => hc a (by simp [ha])) i (by simpa using hi)

/-- Explicit prefix decomposition of `Code.encode (HighData.sections d)`. -/
private def rawEdges (d : HighData) : List ℕ :=
  d.m :: (List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)
private def rawDems (d : HighData) : List ℕ :=
  d.n :: (List.ofFn fun v => NetData.signed (d.demand v)).flatMap (fun r => r.length :: r)
private def rawGroups (d : HighData) : List ℕ :=
  d.m :: (List.ofFn fun e => [(d.group e).val, d.coeff e]).flatMap (fun r => r.length :: r)
private def rawBlocks (d : HighData) : List ℕ :=
  d.J :: (List.ofFn fun j => [(d.block j).val]).flatMap (fun r => r.length :: r)
private noncomputable def rawCircs (d : HighData) : List ℕ :=
  (List.finRange d.K).flatMap fun B => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit)
private def rawTail (d : HighData) : List ℕ :=
  [1, 3, d.p, d.lo, d.hi]

private theorem rawEdges_len (d : HighData) : (rawEdges d).length = 1 + 9 * d.m := by
  unfold rawEdges
  rw [List.length_cons, flatMap_uniform_length _ _ 9]
  · simp; ring
  · intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
    simp [NetData.edgeRow, NetData.signed]

private theorem rawDems_len (d : HighData) : (rawDems d).length = 1 + 3 * d.n := by
  unfold rawDems
  rw [List.length_cons, flatMap_uniform_length _ _ 3]
  · simp; ring
  · intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨v, rfl⟩ := hr
    simp [NetData.signed]

private theorem rawGroups_len (d : HighData) : (rawGroups d).length = 1 + 3 * d.m := by
  unfold rawGroups
  rw [List.length_cons, flatMap_uniform_length _ _ 3]
  · simp; ring
  · intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr; rfl

private theorem rawBlocks_len (d : HighData) : (rawBlocks d).length = 1 + 2 * d.J := by
  unfold rawBlocks
  rw [List.length_cons, flatMap_uniform_length _ _ 2]
  · simp; ring
  · intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j, rfl⟩ := hr; rfl

private theorem encode_highData_eq (d : HighData) :
    Formalgo.Code.encode (Value := ℕ) d.sections =
      [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
      rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++
      rawGroups d ++ rawBlocks d ++ rawCircs d ++ rawTail d := by
  rw [encode_tables]
  unfold HighData.sections CircData.sections NetData.sections
  have hlen : ([[[d.n, d.m, d.U, d.eps, d.delta]], List.ofFn d.edgeRow,
      List.ofFn fun v => NetData.signed (d.demand v)] ++
      [[[d.J, d.K]], List.ofFn fun e => [(d.group e).val, d.coeff e],
        List.ofFn fun j => [(d.block j).val]] ++
      (List.ofFn fun B => circuitRows d.U (d.cost B).circuit) ++
      [[[d.p, d.lo, d.hi]]]).length = 7 + d.K := by
    simp; omega
  rw [hlen]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encode_table, rawEdges, rawDems, rawGroups, rawBlocks, rawCircs, rawTail]
  have hof : (List.ofFn fun B : Fin d.K => circuitRows d.U (d.cost B).circuit).flatMap
      (Formalgo.Code.encode (Value := ℕ)) =
      (List.finRange d.K).flatMap (fun B => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit)) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
  have hc : (List.finRange d.K).flatMap
      (fun B => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit)) =
      (List.finRange d.K).flatMap
        (fun B => (circuitRows d.U (d.cost B).circuit).length ::
          (circuitRows d.U (d.cost B).circuit).flatMap (fun r => r.length :: r)) :=
    List.flatMap_congr fun B _ => encode_table _
  rw [hof, hc]
  simp [List.append_assoc, List.length_ofFn]

/-! ### Exactness of Passes 1–5 on `Code.encode d.sections` -/

private theorem blockRank_exact {J K : ℕ} (block : Fin J → Fin K) (raw : List ℕ) (pos5 : ℕ)
    (hraw : ∀ j : Fin J, raw.getD (pos5 + 2 + 2 * j.val) 0 = (block j).val) :
    let acc := (List.range J).foldl (blockRankStep ((J, K, pos5, 1), raw))
      (List.replicate J 0, List.replicate J 0, List.replicate K 0, 1)
    acc.1 = List.ofFn (fun j : Fin J => (block j).val) ∧
    acc.2.1 = List.ofFn (fun j : Fin J => ascRankVal block j) ∧
    acc.2.2.2 = blockArity block := by
  have hinv : ∀ k (hk : k ≤ J),
      let acc := (List.range k).foldl (blockRankStep ((J, K, pos5, 1), raw))
        (List.replicate J 0, List.replicate J 0, List.replicate K 0, 1)
      acc.1.length = J ∧ acc.2.1.length = J ∧ acc.2.2.1.length = K ∧
      (∀ i (hi : i < k), acc.1.getD i 0 = (block ⟨i, hi.trans_le hk⟩).val) ∧
      (∀ i (hi : i < k), acc.2.1.getD i 0 = ascRankVal block ⟨i, hi.trans_le hk⟩) ∧
      (∀ B : Fin K, acc.2.2.1.getD B.val 0 =
        (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B).card) ∧
      acc.2.2.2 = max 1 (Finset.univ.sup fun B : Fin K =>
        (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B).card) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, by simp, by simp, fun i hi => by omega, fun i hi => by omega,
        fun B => ?_, ?_⟩
      · simp [List.getD_eq_getElem?_getD, B.isLt]
      · simp
    | succ k ih =>
      obtain ⟨h1, h2, h3, hbl, hrk, hct, har⟩ := ih (by omega)
      set prev := (List.range k).foldl (blockRankStep ((J, K, pos5, 1), raw))
        (List.replicate J 0, List.replicate J 0, List.replicate K 0, 1)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change let acc := blockRankStep ((J, K, pos5, 1), raw) prev k;
        acc.1.length = J ∧ acc.2.1.length = J ∧ acc.2.2.1.length = K ∧
        (∀ i (hi : i < k + 1), acc.1.getD i 0 = (block ⟨i, hi.trans_le hk⟩).val) ∧
        (∀ i (hi : i < k + 1), acc.2.1.getD i 0 = ascRankVal block ⟨i, hi.trans_le hk⟩) ∧
        (∀ B : Fin K, acc.2.2.1.getD B.val 0 =
          (Finset.univ.filter fun j : Fin J => j.val < k + 1 ∧ block j = B).card) ∧
        acc.2.2.2 = max 1 (Finset.univ.sup fun B : Fin K =>
          (Finset.univ.filter fun j : Fin J => j.val < k + 1 ∧ block j = B).card)
      dsimp only [blockRankStep]
      set j0 : Fin J := ⟨k, hk⟩
      have hb0 : raw.getD (pos5 + 2 + 2 * k) 0 = (block j0).val := hraw j0
      rw [hb0]
      set r := prev.2.2.1.getD (block j0).val 0
      have hr_eq : r = ascRankVal block j0 := by
        dsimp only [r]; rw [hct (block j0)]; rfl
      have hr_lt : r < J := by
        rw [hr_eq]
        calc ascRankVal block j0 < (members block (block j0)).card := ascRankVal_lt block j0
          _ ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = J := by simp
      have hmin : min J (r + 1) = r + 1 := Nat.min_eq_right (by omega)
      rw [hmin]
      have hcard_succ : ∀ B : Fin K,
          (Finset.univ.filter fun j : Fin J => j.val < k + 1 ∧ block j = B).card =
            (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B).card +
              if block j0 = B then 1 else 0 := by
        intro B
        have hset : (Finset.univ.filter fun j : Fin J => j.val < k + 1 ∧ block j = B) =
            (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B) ∪
            (if block j0 = B then {j0} else ∅) := by
          ext j; split_ifs with hB <;> simp only [Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty, or_false]
          · constructor
            · rintro ⟨hlt, hbj⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inl ⟨hlt', hbj⟩
              · exact Or.inr (Fin.ext heq)
            · rintro (⟨hlt, hbj⟩ | rfl)
              · exact ⟨Nat.lt_succ_of_lt hlt, hbj⟩
              · exact ⟨Nat.lt_succ_self k, hB⟩
          · constructor
            · rintro ⟨hlt, hbj⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact ⟨hlt', hbj⟩
              · exfalso
                have hj : j = j0 := Fin.ext heq
                exact hB (hj ▸ hbj)
            · rintro ⟨hlt, hbj⟩; exact ⟨Nat.lt_succ_of_lt hlt, hbj⟩
        rw [hset]
        split_ifs with hB
        · rw [Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_singleton_right]
            simp [j0]
        · simp
      refine ⟨by simp [h1], by simp [h2], by simp [h3], ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hbl i hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hrk i hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact hr_eq
      · intro B
        rw [hcard_succ B]
        by_cases hB : block j0 = B
        · subst hB
          rw [if_pos rfl, List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [h3]; exact (block j0).isLt)]
          simp only [Option.getD_some, r, hct]
        · have hne : (block j0).val ≠ B.val := fun h => hB (Fin.ext h)
          rw [if_neg hB, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
            ← List.getD_eq_getElem?_getD]
          exact hct B
      · rw [har]
        apply le_antisymm
        · refine max_le (max_le (le_max_left 1 _) ?_) ?_
          · refine le_trans ?_ (le_max_right 1 _)
            refine Finset.sup_mono_fun fun B _ => ?_
            rw [hcard_succ B]; omega
          · refine le_trans ?_ (le_max_right 1 _)
            have hle := Finset.le_sup (f := fun B : Fin K =>
              (Finset.univ.filter fun j : Fin J => j.val < k + 1 ∧ block j = B).card)
              (Finset.mem_univ (block j0))
            rw [hcard_succ (block j0), if_pos rfl] at hle
            have hr' : r = (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = block j0).card :=
              hct (block j0)
            omega
        · refine max_le (le_trans (le_max_left 1 _) (le_max_left _ _)) ?_
          rw [Finset.sup_le_iff]
          intro B _
          rw [hcard_succ B]
          by_cases hB : block j0 = B
          · subst hB
            have hr' : r = (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = block j0).card :=
              hct (block j0)
            rw [if_pos rfl]; omega
          · rw [if_neg hB, Nat.add_zero]
            have hle := Finset.le_sup (f := fun B : Fin K =>
              (Finset.univ.filter fun j : Fin J => j.val < k ∧ block j = B).card)
              (Finset.mem_univ B)
            exact hle.trans ((le_max_right 1 _).trans (le_max_left _ _))
  obtain ⟨h1, h2, _, hbl, hrk, _, har⟩ := hinv J le_rfl
  refine ⟨?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [h1])
    intro i hi hj
    have hiJ : i < J := by omega
    have hget := hbl i hiJ
    simpa [List.getD_eq_getElem?_getD, h1, hiJ] using hget
  · apply List.ext_getElem (by simp [h2])
    intro i hi hj
    have hiJ : i < J := by omega
    have hget := hrk i hiJ
    simpa [List.getD_eq_getElem?_getD, h2, hiJ] using hget
  · rw [har]; unfold blockArity members
    congr 1
    refine Finset.sup_congr rfl fun B _ => ?_
    congr 1; ext j; simp [j.isLt]

private theorem circHdr_exact (d : HighData) (h : d.toCircData.Shape) :
    let raw := Formalgo.Code.encode (Value := ℕ) d.sections
    let pos6 := 9 + 9 * d.m + 1 + 3 * d.n + 4 + 1 + 3 * d.m + 1 + 2 * d.J
    let acc := (List.range d.K).foldl (circHdrStep ((d.K, pos6, raw.length + 1), raw))
      (List.replicate d.K (0, 0, 0), List.replicate d.K 0, (pos6, 0, 0))
    acc.1 = List.ofFn (fun B : Fin d.K =>
      (circuitOffset d.toCircData B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val)) ∧
    acc.2.1.length = d.K ∧
    (∀ B : Fin d.K, acc.2.1.getD B.val 0 =
      pos6 + 3 * B.val + 4 * circuitOffset d.toCircData B.val) ∧
    acc.2.2.1 = pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K ∧
    acc.2.2.2.1 = circuitOffset d.toCircData d.K ∧
    acc.2.2.2.2 = d.size := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set pos6 := 9 + 9 * d.m + 1 + 3 * d.n + 4 + 1 + 3 * d.m + 1 + 2 * d.J
  set pref := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
      rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d
  have hpref_len : pref.length = pos6 := by
    simp only [pref, List.length_append, List.length_cons, List.length_nil,
      rawEdges_len, rawDems_len, rawGroups_len, rawBlocks_len, pos6]
    omega
  have hraw_eq : raw = pref ++ rawCircs d ++ rawTail d := by
    simpa only [pref, List.append_assoc] using encode_highData_eq d
  have hcirc_off : ∀ k ≤ d.K,
      ((List.finRange d.K).take k |>.flatMap fun B =>
        Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit)).length =
      3 * k + 4 * circuitOffset d.toCircData k := by
    intro k hk
    induction k with
    | zero => simp [circuitOffset]
    | succ k ih =>
      have htake : (List.finRange d.K).take (k + 1) =
          (List.finRange d.K).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        circuitRows_encode_length]
      have hoff : circuitOffset d.toCircData (k + 1) =
          circuitOffset d.toCircData k + (d.cost ⟨k, hk⟩).circuit.size := by
        unfold circuitOffset; rw [htake, List.foldl_append]; simp
      rw [hoff]; ring
  have hcirc_len : (rawCircs d).length = 3 * d.K + 4 * circuitOffset d.toCircData d.K := by
    have h1 := hcirc_off d.K le_rfl
    rw [List.take_of_length_le (by simp)] at h1
    exact h1
  have hraw_len : raw.length = pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K + 5 := by
    rw [hraw_eq, List.length_append, List.length_append, hpref_len, hcirc_len]
    simp [rawTail]; omega
  have hcirc_at : ∀ B : Fin d.K,
      let pB := pos6 + 3 * B.val + 4 * circuitOffset d.toCircData B.val
      raw.getD pB 0 = (d.cost B).circuit.size + 1 ∧
      raw.getD (pB + 2) 0 = (d.cost B).circuit.out.val := by
    intro B
    have hsplit : List.finRange d.K =
        (List.finRange d.K).take B.val ++ B :: (List.finRange d.K).drop (B.val + 1) := by
      have h1 := List.take_append_drop B.val (List.finRange d.K)
      have h2 : (List.finRange d.K).drop B.val = B :: (List.finRange d.K).drop (B.val + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp)]
        simp
      rw [← h2]; exact h1.symm
    set preB := pref ++ ((List.finRange d.K).take B.val).flatMap
      (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit))
    have hpreB_len : preB.length = pos6 + 3 * B.val + 4 * circuitOffset d.toCircData B.val := by
      simp only [preB, List.length_append, hpref_len, hcirc_off B.val B.isLt.le]; omega
    have hrawB : raw = preB ++ Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit) ++
        (((List.finRange d.K).drop (B.val + 1)).flatMap
          (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) ++
          rawTail d) := by
      have hrc : rawCircs d =
          ((List.finRange d.K).take B.val).flatMap
            (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) ++
          Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit) ++
          ((List.finRange d.K).drop (B.val + 1)).flatMap
            (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) := by
        unfold rawCircs
        conv_lhs => rw [hsplit]
        simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [hraw_eq, hrc]
      simp [preB, List.append_assoc]
    have hcb : Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit) =
        ((d.cost B).circuit.size + 1) :: 1 :: (d.cost B).circuit.out.val ::
          (gateRows d.U (d.cost B).circuit.dag).flatMap (fun r => r.length :: r) := by
      rw [encode_table]; unfold circuitRows
      simp [gateRows_length]
    constructor
    · rw [hrawB, ← hpreB_len, List.append_assoc]
      simpa using getD_append_right preB _ 0 0 |>.trans (by rw [hcb]; rfl)
    · rw [hrawB, ← hpreB_len, List.append_assoc]
      exact (getD_append_right preB _ 0 2).trans (by rw [hcb]; rfl)
  have hinv : ∀ k (hk : k ≤ d.K),
      let acc := (List.range k).foldl (circHdrStep ((d.K, pos6, raw.length + 1), raw))
        (List.replicate d.K (0, 0, 0), List.replicate d.K 0, (pos6, 0, 0))
      acc.1.length = d.K ∧ acc.2.1.length = d.K ∧
      (∀ i (hi : i < k), acc.1.getD i default =
        (circuitOffset d.toCircData i,
         (d.cost ⟨i, hi.trans_le hk⟩).circuit.size,
         (d.cost ⟨i, hi.trans_le hk⟩).circuit.out.val)) ∧
      (∀ i (hi : i < k), acc.2.1.getD i 0 = pos6 + 3 * i + 4 * circuitOffset d.toCircData i) ∧
      acc.2.2.1 = pos6 + 3 * k + 4 * circuitOffset d.toCircData k ∧
      acc.2.2.2.1 = circuitOffset d.toCircData k ∧
      acc.2.2.2.2 = (Finset.univ.filter fun B : Fin d.K => B.val < k).sup
        (fun B => (d.cost B).circuit.size) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp, by simp, fun i hi => by omega, fun i hi => by omega,
        by simp [circuitOffset], by simp [circuitOffset], by simp⟩
    | succ k ih =>
      obtain ⟨h1, h2, hdir, hrp, hpos, htot, hsm⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [circHdrStep]
      rw [hpos, htot, hsm]
      set B0 : Fin d.K := ⟨k, hk⟩
      have hB := hcirc_at B0
      rw [hB.1, hB.2]
      have htake : (List.finRange d.K).take (k + 1) = (List.finRange d.K).take k ++ [B0] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [B0]
      have hoff_succ : circuitOffset d.toCircData (k + 1) =
          circuitOffset d.toCircData k + (d.cost B0).circuit.size := by
        unfold circuitOffset; rw [htake, List.foldl_append]; simp
      have hoff_le : circuitOffset d.toCircData (k + 1) ≤ circuitOffset d.toCircData d.K := by
        have hdrop := List.take_append_drop (k + 1) (List.finRange d.K)
        have hfold_add : ∀ (l1 l2 : List (Fin d.K)) (a : ℕ),
            a ≤ (l1.foldl (fun acc B => acc + (d.cost B).circuit.size) a) := by
          intro l1 _
          induction l1 with
          | nil => intro a; exact le_rfl
          | cons x xs ihx => intro a; exact le_trans (Nat.le_add_right _ _) (ihx _)
        unfold circuitOffset
        have hfull : (List.finRange d.K).take d.K =
            (List.finRange d.K).take (k + 1) ++ (List.finRange d.K).drop (k + 1) := by
          rw [List.take_of_length_le (by simp)]; exact hdrop.symm
        rw [hfull, List.foldl_append]
        exact hfold_add _ [] _
      have hsz_le : (d.cost B0).circuit.size ≤ raw.length + 1 := by omega
      have hpos_le : pos6 + 3 * k + 4 * circuitOffset d.toCircData k + 3 +
          4 * (d.cost B0).circuit.size ≤ raw.length + 1 := by omega
      have htot_le : circuitOffset d.toCircData k + (d.cost B0).circuit.size ≤ raw.length + 1 := by
        omega
      simp only [Nat.add_sub_cancel, Nat.min_eq_right hsz_le, Nat.min_eq_right hpos_le,
        Nat.min_eq_right htot_le]
      refine ⟨by simp [h1], by simp [h2], ?_, ?_, by omega, by omega, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hdir i hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hrp i hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      · have hset : (Finset.univ.filter fun B : Fin d.K => B.val < k + 1) =
            (Finset.univ.filter fun B : Fin d.K => B.val < k) ∪ {B0} := by
          ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inl hlt'
            · exact Or.inr (Fin.ext heq)
          · rintro (hlt | rfl)
            · exact Nat.lt_succ_of_lt hlt
            · exact Nat.lt_succ_self k
        rw [hset, Finset.sup_union, Finset.sup_singleton]
  obtain ⟨h1, h2, hdir, hrp, hpos, htot, hsm⟩ := hinv d.K le_rfl
  refine ⟨?_, h2, fun B => hrp B.val B.isLt, hpos, htot, ?_⟩
  · apply List.ext_getElem (by simp [h1])
    intro i hi hj
    have hiK : i < d.K := by omega
    have hg := hdir i hiK
    simpa [List.getD_eq_getElem?_getD, h1, hiK] using hg
  · rw [hsm]; unfold CircData.size
    congr 1; ext B; simp

private theorem gateRows_getD {U J n : ℕ} (dag : DAG J n) (hU : 0 < U)
    (hgrid : GridConstants U dag) {K : ℕ} (block : Fin J → Fin K)
    (ranks : List ℕ) (hranks : ∀ j : Fin J, ranks.getD j.val 0 = ascRankVal block j)
    (degCap : ℕ) :
    ∀ (i : Fin n),
      let r := (gateRows U dag).getD i.val []
      let tag := r.getD 0 0
      let a := r.getD 1 0
      let b := r.getD 2 0
      mkParsedRatRow U ranks tag a b = (highRatRows U block dag).getD i.val default ∧
      (∀ (degs : List ℕ) (off : ℕ),
        (∀ j : Fin i.val, degs.getD (off + j.val) 0 =
          min degCap (dag.degrees[j.val]'(j.isLt.trans i.isLt))) →
        mkParsedGateDeg degCap degs off tag a b = min degCap (dag.degrees[i.val])) := by
  induction dag with
  | empty => intro i; exact Fin.elim0 i
  | @snoc m d g ih =>
    intro i
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | heq
    · have hi' : i.val < (gateRows U d).length := by rw [gateRows_length]; exact hlt
      have hi'' : i.val < (highRatRows U block d).length := by rw [highRatRows_length]; exact hlt
      have h1 := ih hgrid.1 ⟨i.val, hlt⟩
      simp only [gateRows, highRatRows, getD_append_left _ _ _ _ hi',
        getD_append_left _ _ _ _ hi'']
      refine ⟨h1.1, fun degs off hdegs => ?_⟩
      have hpr := DAG.degrees_prior d g ⟨i.val, hlt⟩
      change mkParsedGateDeg degCap degs off _ _ _ = min degCap ((d.snoc g).degrees[i.val])
      rw [hpr]
      exact h1.2 degs off (fun j => by
        have := hdegs j
        rw [DAG.degrees_prior d g ⟨j.val, j.isLt.trans hlt⟩] at this
        exact this)
    · have hlen1 : (gateRows U d).length = m := gateRows_length U d
      have hlen2 : (highRatRows U block d).length = m := highRatRows_length U block d
      have hgr : (gateRows U (d.snoc g)).getD i.val [] = gateRow U g := by
        simp only [gateRows, heq]
        have h1 := getD_append_right (gateRows U d) [gateRow U g] [] 0
        rw [hlen1, Nat.add_zero] at h1
        exact h1
      have hhr : (highRatRows U block (d.snoc g)).getD i.val default = highRatRow U block g := by
        simp only [highRatRows, heq]
        have h1 := getD_append_right (highRatRows U block d) [highRatRow U block g] default 0
        rw [hlen2, Nat.add_zero] at h1
        exact h1
      have hdeg_i : (d.snoc g).degrees[i.val] = g.degree d.degrees := by
        simp only [heq, DAG.degrees_last]
      have hone : min U 1 = 1 := Nat.min_eq_right hU
      dsimp only
      rw [hgr, hhr, hdeg_i]
      cases g with
      | input j =>
        refine ⟨by simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, mkParsedRatRow,
          hone, ↓reduceIte, highRatRow, hranks j], fun degs off _ => ?_⟩
        simp only [gateRow, List.getD_cons_zero, mkParsedGateDeg, true_or, ↓reduceIte, Gate.degree]
      | constant a ha =>
        refine ⟨by simp [gateRow, mkParsedRatRow, hone, highRatRow], fun degs off _ => ?_⟩
        simp only [gateRow, List.getD_cons_zero, mkParsedGateDeg, or_true, ↓reduceIte, Gate.degree]
      | add p q =>
        refine ⟨by simp [gateRow, mkParsedRatRow, hone, highRatRow], fun degs off hdegs => ?_⟩
        have hp := hdegs ⟨p.val, by omega⟩
        have hq := hdegs ⟨q.val, by omega⟩
        simp only [DAG.degrees_prior] at hp hq
        simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, mkParsedGateDeg,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, or_self, ↓reduceIte, Gate.degree, hp, hq]
        omega
      | mul p q =>
        refine ⟨by simp [gateRow, mkParsedRatRow, hone, highRatRow], fun degs off hdegs => ?_⟩
        have hp := hdegs ⟨p.val, by omega⟩
        have hq := hdegs ⟨q.val, by omega⟩
        simp only [DAG.degrees_prior] at hp hq
        simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, mkParsedGateDeg,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, true_or, ↓reduceIte,
          Gate.degree, hp, hq]
        omega
      | div p q =>
        refine ⟨by simp [gateRow, mkParsedRatRow, hone, highRatRow], fun degs off hdegs => ?_⟩
        have hp := hdegs ⟨p.val, by omega⟩
        have hq := hdegs ⟨q.val, by omega⟩
        simp only [DAG.degrees_prior] at hp hq
        simp only [gateRow, List.getD_cons_zero, List.getD_cons_succ, mkParsedGateDeg,
          OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, or_true, ↓reduceIte,
          Gate.degree, hp, hq]
        omega

private theorem gatePass_exact (d : HighData) (h : d.toCircData.Shape) (degCap : ℕ) :
    let raw := Formalgo.Code.encode (Value := ℕ) d.sections
    let pos6 := 9 + 9 * d.m + 1 + 3 * d.n + 4 + 1 + 3 * d.m + 1 + 2 * d.J
    let ranks := List.ofFn (fun j : Fin d.J => ascRankVal d.block j)
    let p4 := parseCircHdrFn ((d.K, pos6, raw.length + 1), raw)
    let res := gatePassFn ((d.K, d.U, degCap, 5, p4.2.2.2.2.1), raw, ranks, p4.2.1, p4.2.2.1)
    max 1 res.2.2.1 = max 1 (min degCap d.degree) ∧
    res.2.2.2 = (highCircuitStore d.toCircData).2.2 := by
  have hU : 0 < d.U := le_trans h.net.eps_pos h.net.eps_le
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set pos6 := 9 + 9 * d.m + 1 + 3 * d.n + 4 + 1 + 3 * d.m + 1 + 2 * d.J
  set ranks := List.ofFn (fun j : Fin d.J => ascRankVal d.block j)
  set p4 := parseCircHdrFn ((d.K, pos6, raw.length + 1), raw)
  obtain ⟨hdir, hrplen, hrp, _, htot, _⟩ := circHdr_exact d h
  have hdir' : p4.2.1 = List.ofFn (fun B : Fin d.K =>
      (circuitOffset d.toCircData B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val)) := hdir
  have htot' : p4.2.2.2.2.1 = circuitOffset d.toCircData d.K := htot
  have hrp' : ∀ B : Fin d.K, p4.2.2.1.getD B.val 0 =
      pos6 + 3 * B.val + 4 * circuitOffset d.toCircData B.val := hrp
  have hranks : ∀ j : Fin d.J, ranks.getD j.val 0 = ascRankVal d.block j := by
    intro j; simp [ranks, List.getD_eq_getElem?_getD, j.isLt]
  -- Gate words in `raw` at `rawPos[B] + 3 + 4 * l + (1..3)` match `gateRows d.U (d.cost B).circuit.dag[l]`
  have hgate_raw : ∀ (B : Fin d.K) (l : Fin (d.cost B).circuit.size),
      let gpos := p4.2.2.1.getD B.val 0 + 3 + 4 * l.val
      let r := (gateRows d.U (d.cost B).circuit.dag).getD l.val []
      raw.getD (gpos + 1) 0 = r.getD 0 0 ∧
      raw.getD (gpos + 2) 0 = r.getD 1 0 ∧
      raw.getD (gpos + 3) 0 = r.getD 2 0 := by
    intro B l
    set pref := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
        rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d
    have hpref_len : pref.length = pos6 := by
      simp only [pref, List.length_append, List.length_cons, List.length_nil,
        rawEdges_len, rawDems_len, rawGroups_len, rawBlocks_len, pos6]; omega
    have hraw_eq : raw = pref ++ rawCircs d ++ rawTail d := by
      simpa only [pref, List.append_assoc] using encode_highData_eq d
    have hcirc_off : ∀ k ≤ d.K,
        ((List.finRange d.K).take k |>.flatMap fun B' =>
          Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)).length =
        3 * k + 4 * circuitOffset d.toCircData k := by
      intro k hk
      induction k with
      | zero => simp [circuitOffset]
      | succ k ih =>
        have htake : (List.finRange d.K).take (k + 1) = (List.finRange d.K).take k ++ [⟨k, hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, circuitRows_encode_length]
        have hoff : circuitOffset d.toCircData (k + 1) =
            circuitOffset d.toCircData k + (d.cost ⟨k, hk⟩).circuit.size := by
          unfold circuitOffset; rw [htake, List.foldl_append]; simp
        rw [hoff]; ring
    have hsplit : List.finRange d.K =
        (List.finRange d.K).take B.val ++ B :: (List.finRange d.K).drop (B.val + 1) := by
      have h1 := List.take_append_drop B.val (List.finRange d.K)
      have h2 : (List.finRange d.K).drop B.val = B :: (List.finRange d.K).drop (B.val + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp)]; simp
      rw [← h2]; exact h1.symm
    set preB := pref ++ ((List.finRange d.K).take B.val).flatMap
      (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit))
    have hpreB_len : preB.length = p4.2.2.1.getD B.val 0 := by
      rw [hrp' B]; simp only [preB, List.length_append, hpref_len, hcirc_off B.val B.isLt.le]; omega
    set gateBlob := (gateRows d.U (d.cost B).circuit.dag).flatMap (fun r => r.length :: r)
    have hcb : Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B).circuit) =
        [((d.cost B).circuit.size + 1), 1, (d.cost B).circuit.out.val] ++ gateBlob := by
      rw [encode_table]; unfold circuitRows; simp [gateRows_length, gateBlob]
    have hrawB : raw = (preB ++ [((d.cost B).circuit.size + 1), 1, (d.cost B).circuit.out.val]) ++
        (gateBlob ++ (((List.finRange d.K).drop (B.val + 1)).flatMap
          (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) ++
          rawTail d)) := by
      have hrc : rawCircs d =
          ((List.finRange d.K).take B.val).flatMap
            (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) ++
          ([((d.cost B).circuit.size + 1), 1, (d.cost B).circuit.out.val] ++ gateBlob) ++
          ((List.finRange d.K).drop (B.val + 1)).flatMap
            (fun B' => Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)) := by
        unfold rawCircs
        conv_lhs => rw [hsplit]
        rw [List.flatMap_append, List.flatMap_cons, hcb]
        simp [List.append_assoc]
      rw [hraw_eq, hrc]
      simp [preB, List.append_assoc]
    have hglen : ∀ r ∈ gateRows d.U (d.cost B).circuit.dag, (r.length :: r).length = 4 := by
      intro r hr; rw [List.length_cons, gateRows_row_len d.U _ r hr]
    have hgblob_len : gateBlob.length = (d.cost B).circuit.size * 4 := by
      unfold gateBlob
      rw [flatMap_uniform_length _ _ 4 hglen, gateRows_length]
    have hl_lt : l.val < (gateRows d.U (d.cost B).circuit.dag).length := by
      rw [gateRows_length]; exact l.isLt
    have hget_blob : ∀ t (ht : t < 3),
        raw.getD (p4.2.2.1.getD B.val 0 + 3 + 4 * l.val + (t + 1)) 0 =
          ((gateRows d.U (d.cost B).circuit.dag).getD l.val []).getD t 0 := by
      intro t ht
      have hidx : p4.2.2.1.getD B.val 0 + 3 + 4 * l.val + (t + 1) =
          (preB ++ [((d.cost B).circuit.size + 1), 1, (d.cost B).circuit.out.val]).length +
            (l.val * 4 + (t + 1)) := by
        simp only [List.length_append, List.length_cons, List.length_nil, hpreB_len]; omega
      rw [hrawB, hidx, getD_append_right]
      have hlt_b : l.val * 4 + (t + 1) < gateBlob.length := by
        rw [hgblob_len]; have := l.isLt; omega
      rw [getD_append_left _ _ 0 _ hlt_b]
      have huf := flatMap_uniform_getD (gateRows d.U (d.cost B).circuit.dag)
        (fun r => r.length :: r) 4 0 hglen l.val (t + 1) hl_lt (by omega)
      rw [huf]
      change ((gateRows d.U (d.cost B).circuit.dag)[l.val]'hl_lt).getD t 0 = _
      simp [List.getD_eq_getElem?_getD, hl_lt]
    exact ⟨hget_blob 0 (by omega), hget_blob 1 (by omega), hget_blob 2 (by omega)⟩
  -- Fold invariant by block `B = 0, ..., d.K`
  set frm : GatePassFrame := ((d.K, d.U, degCap, 5, p4.2.2.2.2.1), raw, ranks, p4.2.1, p4.2.2.1)
  have hfold_step : ∀ (n : ℕ) (acc : GatePassAcc),
      (List.range n).foldl (gatePassStep frm) acc = (fun a => gatePassStep frm a 0)^[n] acc := by
    intro n
    induction n with
    | zero => intro acc; rfl
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
      rfl
  -- Inner induction on gates of one block `B`
  have hblock_run : ∀ (B : Fin d.K) (dMax : ℕ) (rows : List RatRow) (degs : List ℕ),
      rows.length = circuitOffset d.toCircData d.K →
      degs.length = circuitOffset d.toCircData d.K →
      (∀ i < circuitOffset d.toCircData B.val,
        rows.getD i default = (highCircuitStore d.toCircData).2.2.getD i default) →
      let out := (fun a => gatePassStep frm a 0)^[(d.cost B).circuit.size + 1]
        ((B.val, 0, dMax), rows, degs)
      out.1 = (B.val + 1, 0, max dMax (min degCap (d.cost B).circuit.formalDegree)) ∧
      out.2.1.length = circuitOffset d.toCircData d.K ∧
      out.2.2.length = circuitOffset d.toCircData d.K ∧
      (∀ i < circuitOffset d.toCircData (B.val + 1),
        out.2.1.getD i default = (highCircuitStore d.toCircData).2.2.getD i default) := by
    intro B dMax rows degs hrl hdl hprev
    have htake : (List.finRange d.K).take (B.val + 1) = (List.finRange d.K).take B.val ++ [B] := by
      rw [List.take_succ_eq_append_getElem (by simp)]; simp
    have hoff_succ : circuitOffset d.toCircData (B.val + 1) =
        circuitOffset d.toCircData B.val + (d.cost B).circuit.size := by
      unfold circuitOffset; rw [htake, List.foldl_append]; simp
    have hoff_le : circuitOffset d.toCircData (B.val + 1) ≤ circuitOffset d.toCircData d.K := by
      have hdrop := List.take_append_drop (B.val + 1) (List.finRange d.K)
      have hfold_add : ∀ (l1 : List (Fin d.K)) (a : ℕ),
          a ≤ l1.foldl (fun acc B' => acc + (d.cost B').circuit.size) a := by
        intro l1; induction l1 with
        | nil => intro a; exact le_rfl
        | cons x xs ihx => intro a; exact le_trans (Nat.le_add_right _ _) (ihx _)
      unfold circuitOffset
      have hfull : (List.finRange d.K).take d.K =
          (List.finRange d.K).take (B.val + 1) ++ (List.finRange d.K).drop (B.val + 1) := by
        rw [List.take_of_length_le (by simp)]; exact hdrop.symm
      rw [hfull, List.foldl_append]
      exact hfold_add _ _
    have hdirB : p4.2.1.getD B.val (0, 0, 0) =
        (circuitOffset d.toCircData B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val) := by
      rw [hdir']; simp [List.getD_eq_getElem?_getD, B.isLt]
    have hstore_at : ∀ l : Fin (d.cost B).circuit.size,
        (highCircuitStore d.toCircData).2.2.getD (circuitOffset d.toCircData B.val + l.val) default =
          (highRatRows d.U d.block (d.cost B).circuit.dag).getD l.val default := by
      intro l
      have hlen : ∀ B' : Fin d.K,
          (highRatRows d.U d.block (d.cost B').circuit.dag).length = (d.cost B').circuit.size :=
        fun B' => highRatRows_length d.U d.block _
      have hlt : B.val < (List.finRange d.K).length := by simp
      have hslice := flatMap_drop_take_local (List.finRange d.K)
        (fun B' => highRatRows d.U d.block (d.cost B').circuit.dag) B.val hlt
      have hidx : (List.finRange d.K)[B.val]'hlt = B := by simp
      rw [hidx] at hslice; simp only [hlen] at hslice
      change ((List.finRange d.K).flatMap fun B' =>
          highRatRows d.U d.block (d.cost B').circuit.dag).getD
        (circuitOffset d.toCircData B.val + l.val) default = _
      rw [← hslice]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, l.isLt, ↓reduceIte,
        List.getElem?_drop, circuitOffset]
    have hinner : ∀ k (hk : k ≤ (d.cost B).circuit.size),
        let st := (fun a => gatePassStep frm a 0)^[k] ((B.val, 0, dMax), rows, degs)
        st.1 = (B.val, k, dMax) ∧
        st.2.1.length = circuitOffset d.toCircData d.K ∧
        st.2.2.length = circuitOffset d.toCircData d.K ∧
        (∀ i < circuitOffset d.toCircData B.val,
          st.2.1.getD i default = (highCircuitStore d.toCircData).2.2.getD i default) ∧
        (∀ l (hl : l < k),
          st.2.1.getD (circuitOffset d.toCircData B.val + l) default =
            (highRatRows d.U d.block (d.cost B).circuit.dag).getD l default) ∧
        (∀ l (hl : l < k),
          st.2.2.getD (circuitOffset d.toCircData B.val + l) 0 =
            min degCap ((d.cost B).circuit.dag.degrees[l]'(hl.trans_le hk))) := by
      intro k hk
      induction k with
      | zero =>
        exact ⟨rfl, hrl, hdl, hprev, fun _ hl => by omega, fun _ hl => by omega⟩
      | succ k ih =>
        obtain ⟨hs1, hsrl, hsdl, hsprev, hsrows, hsdegs⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        set st := (fun a => gatePassStep frm a 0)^[k] ((B.val, 0, dMax), rows, degs)
        dsimp only [gatePassStep, frm]
        have hst1 : st.1.1 = B.val := by rw [hs1]
        have hst2 : st.1.2.1 = k := by rw [hs1]
        have hst3 : st.1.2.2 = dMax := by rw [hs1]
        rw [hst1, hst2, hst3, if_pos B.isLt, hdirB]
        dsimp only
        rw [if_pos (by omega : k < (d.cost B).circuit.size)]
        have hmink : min (d.cost B).circuit.size (k + 1) = k + 1 := Nat.min_eq_right hk
        rw [hmink]
        have hgr := hgate_raw B ⟨k, hk⟩
        have hgok := gateRows_getD (d.cost B).circuit.dag hU (h.constants B) d.block ranks hranks
          degCap ⟨k, hk⟩
        rw [hgr.1, hgr.2.1, hgr.2.2, hgok.1,
          hgok.2 st.2.2 (circuitOffset d.toCircData B.val) (fun j => hsdegs j.val j.isLt)]
        refine ⟨rfl, by simp [hsrl], by simp [hsdl], ?_, ?_, ?_⟩
        · intro i hi
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hsprev i hi
        · intro l hl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
            exact hsrows l hlt
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
        · intro l hl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
            exact hsdegs l hlt
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    obtain ⟨hs1, hsrl, hsdl, hsprev, hsrows, hsdegs⟩ := hinner (d.cost B).circuit.size le_rfl
    rw [Function.iterate_succ_apply']
    set st := (fun a => gatePassStep frm a 0)^[(d.cost B).circuit.size] ((B.val, 0, dMax), rows, degs)
    dsimp only [gatePassStep, frm]
    have hst1 : st.1.1 = B.val := by rw [hs1]
    have hst2 : st.1.2.1 = (d.cost B).circuit.size := by rw [hs1]
    have hst3 : st.1.2.2 = dMax := by rw [hs1]
    rw [hst1, hst2, hst3, if_pos B.isLt, hdirB, if_neg (lt_irrefl _)]
    have hminB : min d.K (B.val + 1) = B.val + 1 := Nat.min_eq_right B.isLt
    have hout_eq : st.2.2.getD (circuitOffset d.toCircData B.val + (d.cost B).circuit.out.val) 0 =
        min degCap (d.cost B).circuit.formalDegree :=
      hsdegs (d.cost B).circuit.out.val (d.cost B).circuit.out.isLt
    rw [hminB, hout_eq]
    refine ⟨rfl, hsrl, hsdl, fun i hi => ?_⟩
    by_cases hlt : i < circuitOffset d.toCircData B.val
    · exact hsprev i hlt
    · have hl : i - circuitOffset d.toCircData B.val < (d.cost B).circuit.size := by omega
      have hi_eq : i = circuitOffset d.toCircData B.val + (i - circuitOffset d.toCircData B.val) := by omega
      rw [hi_eq, hstore_at ⟨i - circuitOffset d.toCircData B.val, hl⟩]
      exact hsrows _ hl
  -- Outer induction on `k = 0, ..., d.K`
  have houter : ∀ k ≤ d.K,
      let st := (fun a => gatePassStep frm a 0)^[k + circuitOffset d.toCircData k]
        ((0, 0, min degCap 1), List.replicate (circuitOffset d.toCircData d.K) default,
         List.replicate (circuitOffset d.toCircData d.K) 0)
      st.1 = (k, 0, max (min degCap 1) ((Finset.univ.filter fun B : Fin d.K => B.val < k).sup
        (fun B => min degCap (d.cost B).circuit.formalDegree))) ∧
      st.2.1.length = circuitOffset d.toCircData d.K ∧
      st.2.2.length = circuitOffset d.toCircData d.K ∧
      (∀ i < circuitOffset d.toCircData k,
        st.2.1.getD i default = (highCircuitStore d.toCircData).2.2.getD i default) := by
    intro k hk
    induction k with
    | zero =>
      simp [circuitOffset]
    | succ k ih =>
      obtain ⟨hs1, hsrl, hsdl, hsprev⟩ := ih (by omega)
      set B0 : Fin d.K := ⟨k, hk⟩
      have htake : (List.finRange d.K).take (k + 1) = (List.finRange d.K).take k ++ [B0] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [B0]
      have hoff_succ : circuitOffset d.toCircData (k + 1) =
          circuitOffset d.toCircData k + (d.cost B0).circuit.size := by
        unfold circuitOffset; rw [htake, List.foldl_append]; simp
      have hsteps : k + 1 + circuitOffset d.toCircData (k + 1) =
          ((d.cost B0).circuit.size + 1) + (k + circuitOffset d.toCircData k) := by omega
      rw [hsteps, Function.iterate_add_apply]
      set st := (fun a => gatePassStep frm a 0)^[k + circuitOffset d.toCircData k]
        ((0, 0, min degCap 1), List.replicate (circuitOffset d.toCircData d.K) default,
         List.replicate (circuitOffset d.toCircData d.K) 0)
      have hst_eq : st = ((B0.val, 0, max (min degCap 1) ((Finset.univ.filter fun B : Fin d.K => B.val < k).sup
          (fun B => min degCap (d.cost B).circuit.formalDegree))), st.2.1, st.2.2) := by
        rcases st with ⟨a, b, c⟩; dsimp only at hs1; rw [hs1]
      rw [hst_eq]
      obtain ⟨hb1, hbrl, hbdl, hbprev⟩ := hblock_run B0 _ st.2.1 st.2.2 hsrl hsdl hsprev
      refine ⟨?_, hbrl, hbdl, hbprev⟩
      rw [hb1]
      have hset : (Finset.univ.filter fun B : Fin d.K => B.val < k + 1) =
          (Finset.univ.filter fun B : Fin d.K => B.val < k) ∪ {B0} := by
        ext B; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl hlt'
          · exact Or.inr (Fin.ext heq)
        · rintro (hlt | rfl)
          · exact Nat.lt_succ_of_lt hlt
          · exact Nat.lt_succ_self k
      rw [hset, Finset.sup_union, Finset.sup_singleton, max_assoc]
  obtain ⟨ho1, horl, _, hoprev⟩ := houter d.K le_rfl
  dsimp only [gatePassFn]
  change max 1 ((List.range (d.K + p4.2.2.2.2.1)).foldl (gatePassStep frm) _).1.2.2 =
      max 1 (min degCap d.degree) ∧
    ((List.range (d.K + p4.2.2.2.2.1)).foldl (gatePassStep frm) _).2.1 = _
  rw [hfold_step, htot']
  have hsup_min : (Finset.univ.filter fun B : Fin d.K => B.val < d.K).sup
      (fun B => min degCap (d.cost B).circuit.formalDegree) =
      min degCap (Finset.univ.sup fun B : Fin d.K => (d.cost B).circuit.formalDegree) := by
    have hfilt : (Finset.univ.filter fun B : Fin d.K => B.val < d.K) = Finset.univ := by
      ext B; simp
    rw [hfilt]
    apply le_antisymm
    · exact Finset.sup_le fun B _ => le_min (min_le_left _ _)
        ((min_le_right _ _).trans
          (Finset.le_sup (f := fun B : Fin d.K => (d.cost B).circuit.formalDegree)
            (Finset.mem_univ B)))
    · by_cases hK : Nonempty (Fin d.K)
      · obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr hK)
          (fun B : Fin d.K => (d.cost B).circuit.formalDegree)
        rw [hB]
        exact Finset.le_sup (f := fun B : Fin d.K => min degCap (d.cost B).circuit.formalDegree)
          (Finset.mem_univ B)
      · have hemp : (Finset.univ : Finset (Fin d.K)) = ∅ :=
          Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hK)
        simp [hemp]
  have hstore_len : (highCircuitStore d.toCircData).2.2.length = circuitOffset d.toCircData d.K := by
    simp only [highCircuitStore, List.length_flatMap]
    have haux : ∀ (l : List (Fin d.K)) (a : ℕ),
        a + (l.map fun B => (highRatRows d.U d.block (d.cost B).circuit.dag).length).sum =
          l.foldl (fun acc B => acc + (d.cost B).circuit.size) a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        rw [highRatRows_length, ← ih (a + (d.cost x).circuit.size), Nat.add_assoc]
    have h0 := haux (List.finRange d.K) 0
    unfold circuitOffset
    rw [List.take_of_length_le (by simp)]
    simpa using h0
  constructor
  · have h3 : ((fun a => gatePassStep frm a 0)^[d.K + circuitOffset d.toCircData d.K]
        ((0, 0, min degCap 1), List.replicate (circuitOffset d.toCircData d.K) default,
         List.replicate (circuitOffset d.toCircData d.K) 0)).1.2.2 =
        max (min degCap 1) (min degCap (Finset.univ.sup fun B : Fin d.K => (d.cost B).circuit.formalDegree)) := by
      rw [ho1, hsup_min]
    rw [h3]
    unfold CircData.degree
    omega
  · apply List.ext_getElem (by rw [horl, hstore_len])
    intro i hi hj
    have hi' : i < circuitOffset d.toCircData d.K := by omega
    have hg := hoprev i hi'
    simpa [List.getD_eq_getElem?_getD, horl, hstore_len, hi'] using hg

/-- **Exactness of `parseHigh`:** on any valid `HighInput` with `x.1.degree ≤ degCap`,
`parseHigh` recovers `(ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)` verbatim. -/
theorem parseHigh_eq (x : HighInput) (degCap : ℕ) (hcap : x.1.degree ≤ degCap) :
    parseHigh (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), degCap) =
      (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData) := by
  set d := x.1
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hraw_eq := encode_highData_eq d
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.eps ∧ raw.getD 7 0 = d.delta := by
    dsimp only [raw]; rw [hraw_eq]; simp [List.append_assoc]
  set pos2 := 9 + 9 * d.m
  set pos3 := pos2 + 1 + 3 * d.n
  set pos4 := pos3 + 4
  set pos5 := pos4 + 1 + 3 * d.m
  set pos6 := pos5 + 1 + 2 * d.J
  have hJK : raw.getD (pos3 + 2) 0 = d.J ∧ raw.getD (pos3 + 3) 0 = d.K := by
    set pre3 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ rawEdges d ++ rawDems d
    have hpre : pre3.length = pos3 := by
      simp only [pre3, List.length_append, List.length_cons, List.length_nil, rawEdges_len,
        rawDems_len, pos3, pos2]; omega
    have hsp : raw = pre3 ++ ([1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d ++ rawCircs d ++ rawTail d) := by
      dsimp only [raw]; rw [hraw_eq]; simp [pre3, List.append_assoc]
    constructor
    · rw [hsp, ← hpre, getD_append_right]; rfl
    · rw [hsp, ← hpre, getD_append_right]; rfl
  -- Pass 1: edges
  have hedges : (parseEdgesFn ((d.m, pos4), raw)).2 = (ParsedHigh.ofHighData d).edges := by
    dsimp only [parseEdgesFn, ParsedHigh.ofHighData, ParsedHigh.edges]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, parseEdgeAt]
    have hre_get : ∀ t (ht : t < 8), raw.getD (9 + 9 * i + (t + 1)) 0 = (d.edgeRow ⟨i, hi⟩).getD t 0 := by
      intro t ht
      dsimp only [raw]; rw [hraw_eq]; simp only [List.append_assoc]
      have hlen1 : ([7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ [d.m]).length = 9 := rfl
      have hidx : 9 + 9 * i + (t + 1) =
          ([7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ [d.m]).length + (i * 9 + (t + 1)) := by
        rw [hlen1]; omega
      rw [hidx]
      have hre_split : ([7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
          (rawEdges d ++ (rawDems d ++ ([1, 2, d.J, d.K] ++ (rawGroups d ++ (rawBlocks d ++ (rawCircs d ++ rawTail d))))))) =
          ([7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ [d.m]) ++
          (((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)) ++
            (rawDems d ++ ([1, 2, d.J, d.K] ++ (rawGroups d ++ (rawBlocks d ++ (rawCircs d ++ rawTail d)))))) := by
        simp [rawEdges]
      rw [hre_split, getD_append_right]
      have huc : ∀ r ∈ List.ofFn d.edgeRow, (r.length :: r).length = 9 := by
        intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
        simp [NetData.edgeRow, NetData.signed]
      have hlt : i * 9 + (t + 1) < ((List.ofFn d.edgeRow).flatMap (fun r => r.length :: r)).length := by
        rw [flatMap_uniform_length _ _ 9 huc, List.length_ofFn]; omega
      rw [getD_append_left _ _ 0 _ hlt,
        flatMap_uniform_getD _ _ 9 0 huc i (t + 1) (by simpa using hi) (by omega)]
      simp [List.getD_eq_getElem?_getD]
    have hrg_get : ∀ t (ht : t < 2),
        raw.getD (pos4 + 1 + 3 * i + (t + 1)) 0 = ([(d.group ⟨i, hi⟩).val, d.coeff ⟨i, hi⟩]).getD t 0 := by
      intro t ht
      set pre4 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
          rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ [d.m]
      have hpre4 : pre4.length = pos4 + 1 := by
        simp only [pre4, List.length_append, List.length_cons, List.length_nil,
          rawEdges_len, rawDems_len, pos4, pos3, pos2]; omega
      have hsplit : raw = pre4 ++
          (((List.ofFn fun e => [(d.group e).val, d.coeff e]).flatMap (fun r => r.length :: r)) ++
            (rawBlocks d ++ rawCircs d ++ rawTail d)) := by
        dsimp only [raw]; rw [hraw_eq]; simp [pre4, rawGroups, List.append_assoc]
      have hidx : pos4 + 1 + 3 * i + (t + 1) = pre4.length + (i * 3 + (t + 1)) := by omega
      rw [hsplit, hidx, getD_append_right]
      have huc : ∀ r ∈ List.ofFn (fun e => [(d.group e).val, d.coeff e]), (r.length :: r).length = 3 := by
        intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr; rfl
      have hlt : i * 3 + (t + 1) < ((List.ofFn fun e => [(d.group e).val, d.coeff e]).flatMap
          (fun r => r.length :: r)).length := by
        rw [flatMap_uniform_length _ _ 3 huc, List.length_ofFn]; omega
      rw [getD_append_left _ _ 0 _ hlt,
        flatMap_uniform_getD _ _ 3 0 huc i (t + 1) (by simpa using hi) (by omega)]
      simp [List.getD_eq_getElem?_getD]
    rw [hre_get 0 (by omega), hre_get 1 (by omega), hre_get 2 (by omega), hre_get 3 (by omega),
      hre_get 4 (by omega), hre_get 5 (by omega), hre_get 6 (by omega), hre_get 7 (by omega),
      hrg_get 0 (by omega), hrg_get 1 (by omega)]
    rfl
  -- Pass 2: demands
  have hdems : (parseDemsFn ((d.n, pos2), raw)).2 = (ParsedHigh.ofHighData d).demands := by
    dsimp only [parseDemsFn, ParsedHigh.ofHighData, ParsedHigh.demands]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, parseDemAt]
    have hrd_get : ∀ t (ht : t < 2),
        raw.getD (pos2 + 1 + 3 * i + (t + 1)) 0 = (NetData.signed (d.demand ⟨i, hi⟩)).getD t 0 := by
      intro t ht
      set pre2 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ rawEdges d ++ [d.n]
      have hpre2 : pre2.length = pos2 + 1 := by
        simp only [pre2, List.length_append, List.length_cons, List.length_nil,
          rawEdges_len, pos2]; omega
      have hsplit : raw = pre2 ++
          (((List.ofFn fun v => NetData.signed (d.demand v)).flatMap (fun r => r.length :: r)) ++
            ([1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d ++ rawCircs d ++ rawTail d)) := by
        dsimp only [raw]; rw [hraw_eq]; simp [pre2, rawDems, List.append_assoc]
      have hidx : pos2 + 1 + 3 * i + (t + 1) = pre2.length + (i * 3 + (t + 1)) := by omega
      rw [hsplit, hidx, getD_append_right]
      have huc : ∀ r ∈ List.ofFn (fun v => NetData.signed (d.demand v)), (r.length :: r).length = 3 := by
        intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨v, rfl⟩ := hr; simp [NetData.signed]
      have hlt : i * 3 + (t + 1) < ((List.ofFn fun v => NetData.signed (d.demand v)).flatMap
          (fun r => r.length :: r)).length := by
        rw [flatMap_uniform_length _ _ 3 huc, List.length_ofFn]; omega
      rw [getD_append_left _ _ 0 _ hlt,
        flatMap_uniform_getD _ _ 3 0 huc i (t + 1) (by simpa using hi) (by omega)]
      simp [List.getD_eq_getElem?_getD]
    rw [hrd_get 0 (by omega), hrd_get 1 (by omega)]; rfl
  -- Pass 3: blocks, ranks, arity
  have hbl_raw : ∀ j : Fin d.J, raw.getD (pos5 + 2 + 2 * j.val) 0 = (d.block j).val := by
    intro j
    set pre5 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
        rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ rawGroups d ++ [d.J]
    have hpre5 : pre5.length = pos5 + 1 := by
      simp only [pre5, List.length_append, List.length_cons, List.length_nil,
        rawEdges_len, rawDems_len, rawGroups_len, pos5, pos4, pos3, pos2]; omega
    have hsplit : raw = pre5 ++
        (((List.ofFn fun j' => [(d.block j').val]).flatMap (fun r => r.length :: r)) ++
          (rawCircs d ++ rawTail d)) := by
      dsimp only [raw]; rw [hraw_eq]; simp [pre5, rawBlocks, List.append_assoc]
    have hidx : pos5 + 2 + 2 * j.val = pre5.length + (j.val * 2 + 1) := by rw [hpre5]; omega
    rw [hsplit, hidx, getD_append_right]
    have huc : ∀ r ∈ List.ofFn (fun j' => [(d.block j').val]), (r.length :: r).length = 2 := by
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j', rfl⟩ := hr; rfl
    have hlt : j.val * 2 + 1 < ((List.ofFn fun j' => [(d.block j').val]).flatMap
        (fun r => r.length :: r)).length := by
      rw [flatMap_uniform_length _ _ 2 huc, List.length_ofFn]; have := j.isLt; omega
    rw [getD_append_left _ _ 0 _ hlt,
      flatMap_uniform_getD _ _ 2 0 huc j.val 1 (by simp [j.isLt]) (by omega)]
    simp [List.getD_eq_getElem?_getD]
  obtain ⟨hblocks, hranks_eq, harity⟩ := blockRank_exact d.block raw pos5 hbl_raw
  -- Pass 4: circuit headers + tail (p, lo, hi)
  obtain ⟨hdir, _, _, hposEnd, htot, hsMax⟩ := circHdr_exact d x.2.shape
  -- Tail readout
  have htail : raw.getD (pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K + 2) 0 = d.p ∧
      raw.getD (pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K + 3) 0 = d.lo ∧
      raw.getD (pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K + 4) 0 = d.hi := by
    set preEnd := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
        rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d ++ rawCircs d
    have hcirc_off : ∀ k ≤ d.K,
        ((List.finRange d.K).take k |>.flatMap fun B' =>
          Formalgo.Code.encode (Value := ℕ) (circuitRows d.U (d.cost B').circuit)).length =
        3 * k + 4 * circuitOffset d.toCircData k := by
      intro k hk
      induction k with
      | zero => simp [circuitOffset]
      | succ k ih =>
        have htake : (List.finRange d.K).take (k + 1) = (List.finRange d.K).take k ++ [⟨k, hk⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
        rw [htake, List.flatMap_append, List.length_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, circuitRows_encode_length]
        have hoff : circuitOffset d.toCircData (k + 1) =
            circuitOffset d.toCircData k + (d.cost ⟨k, hk⟩).circuit.size := by
          unfold circuitOffset; rw [htake, List.foldl_append]; simp
        rw [hoff]; ring
    have hpreEnd : preEnd.length = pos6 + 3 * d.K + 4 * circuitOffset d.toCircData d.K := by
      have hc : (rawCircs d).length = 3 * d.K + 4 * circuitOffset d.toCircData d.K := by
        have h1 := hcirc_off d.K le_rfl
        rw [List.take_of_length_le (by simp)] at h1
        exact h1
      simp only [preEnd, List.length_append, List.length_cons, List.length_nil,
        rawEdges_len, rawDems_len, rawGroups_len, rawBlocks_len, hc, pos6, pos5, pos4, pos3, pos2]
      omega
    have hraw_end : raw = preEnd ++ rawTail d := by
      dsimp only [raw]; simpa only [preEnd, List.append_assoc] using hraw_eq
    rw [hraw_end, ← hpreEnd]
    exact ⟨(getD_append_right preEnd (rawTail d) 0 2),
      (getD_append_right preEnd (rawTail d) 0 3),
      (getD_append_right preEnd (rawTail d) 0 4)⟩
  -- Pass 5: gates & degree
  obtain ⟨hdeg0, hrows⟩ := gatePass_exact d x.2.shape degCap
  have hdeg : max 1 (gatePassFn ((d.K, d.U, degCap, 5, (parseCircHdrFn ((d.K, pos6, raw.length + 1), raw)).2.2.2.2.1),
      raw, List.ofFn (fun j : Fin d.J => ascRankVal d.block j),
      (parseCircHdrFn ((d.K, pos6, raw.length + 1), raw)).2.1,
      (parseCircHdrFn ((d.K, pos6, raw.length + 1), raw)).2.2.1)).2.2.1 = d.degree := by
    rw [hdeg0, Nat.min_eq_right hcap]
    exact Nat.max_eq_right (le_max_left 1 _)
  -- Assemble!
  unfold parseHigh
  dsimp only [PublicInput.encode]
  change let raw0 := raw; _
  dsimp only [parseEdgesFn, parseDemsFn, parseBlockRankFn, parseCircHdrFn] at hedges hdems hblocks hranks_eq harity hdir hposEnd htot hsMax hdeg hrows ⊢
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2, hJK.1, hJK.2]
  dsimp only [parseEdgesFn, parseDemsFn, parseBlockRankFn, parseCircHdrFn, gatePassFn] at *
  rw [hedges, hdems, hblocks, hranks_eq, harity, hposEnd, hsMax, htail.1, htail.2.1, htail.2.2,
    hdeg, hrows, hdir]
  rfl

private lemma parseHigh_deg_raw (raw : List ℕ) (degCap : ℕ) :
    (parseHigh (raw, degCap)).1.deg =
      let n := raw.getD 3 0
      let m := raw.getD 4 0
      let U := raw.getD 5 0
      let pos2 := 9 + 9 * m
      let pos3 := pos2 + 1 + 3 * n
      let J := raw.getD (pos3 + 2) 0
      let K := raw.getD (pos3 + 3) 0
      let pos4 := pos3 + 4
      let pos5 := pos4 + 1 + 3 * m
      let pos6 := pos5 + 1 + 2 * J
      let p3 := parseBlockRankFn ((J, K, pos5, 1), raw)
      let p4 := parseCircHdrFn ((K, pos6, raw.length + 1), raw)
      max 1 (gatePassFn ((K, U, degCap, 5, p4.2.2.2.2.1), raw, p3.2.2.1, p4.2.1, p4.2.2.1)).2.2.1 :=
  rfl

/-- Unconditional parsed degree formula for any `degCap : ℕ`: `parseHigh` always sets
`.1.deg = max 1 (min degCap x.1.degree)`. -/
theorem parseHigh_deg_eq (x : HighInput) (degCap : ℕ) :
    (parseHigh (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), degCap)).1.deg =
      max 1 (min degCap x.1.degree) := by
  set d := x.1
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hraw_eq := encode_highData_eq d
  have hhdr : raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.U ∧
      raw.getD 6 0 = d.eps ∧ raw.getD 7 0 = d.delta := by
    dsimp only [raw]; rw [hraw_eq]; simp [List.append_assoc]
  set pos2 := 9 + 9 * d.m
  set pos3 := pos2 + 1 + 3 * d.n
  set pos4 := pos3 + 4
  set pos5 := pos4 + 1 + 3 * d.m
  set pos6 := pos5 + 1 + 2 * d.J
  have hJK : raw.getD (pos3 + 2) 0 = d.J ∧ raw.getD (pos3 + 3) 0 = d.K := by
    set pre3 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++ rawEdges d ++ rawDems d
    have hpre3 : pre3.length = pos3 := by
      simp only [pre3, List.length_append, List.length_cons, List.length_nil, rawEdges_len,
        rawDems_len, pos3, pos2]; omega
    have hsplit : raw = pre3 ++ ([1, 2, d.J, d.K] ++ rawGroups d ++ rawBlocks d ++
        rawCircs d ++ rawTail d) := by
      dsimp only [raw]; rw [hraw_eq]; simp [pre3, List.append_assoc]
    constructor
    · rw [hsplit, ← hpre3, getD_append_right]; rfl
    · rw [hsplit, ← hpre3, getD_append_right]; rfl
  have hbl_raw : ∀ j : Fin d.J, raw.getD (pos5 + 2 + 2 * j.val) 0 = (d.block j).val := by
    intro j
    set pre5 := [7 + d.K, 1, 5, d.n, d.m, d.U, d.eps, d.delta] ++
        rawEdges d ++ rawDems d ++ [1, 2, d.J, d.K] ++ rawGroups d ++ [d.J]
    have hpre5 : pre5.length = pos5 + 1 := by
      simp only [pre5, List.length_append, List.length_cons, List.length_nil,
        rawEdges_len, rawDems_len, rawGroups_len, pos5, pos4, pos3, pos2]; omega
    have hsplit : raw = pre5 ++
        (((List.ofFn fun j' => [(d.block j').val]).flatMap (fun r => r.length :: r)) ++
          (rawCircs d ++ rawTail d)) := by
      dsimp only [raw]; rw [hraw_eq]; simp [pre5, rawBlocks, List.append_assoc]
    have hidx : pos5 + 2 + 2 * j.val = pre5.length + (j.val * 2 + 1) := by rw [hpre5]; omega
    rw [hsplit, hidx, getD_append_right]
    have huc : ∀ r ∈ List.ofFn (fun j' => [(d.block j').val]), (r.length :: r).length = 2 := by
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j', rfl⟩ := hr; rfl
    have hlt : j.val * 2 + 1 < ((List.ofFn fun j' => [(d.block j').val]).flatMap
        (fun r => r.length :: r)).length := by
      rw [flatMap_uniform_length _ _ 2 huc, List.length_ofFn]; have := j.isLt; omega
    rw [getD_append_left _ _ 0 _ hlt,
      flatMap_uniform_getD _ _ 2 0 huc j.val 1 (by simp [j.isLt]) (by omega)]
    simp [List.getD_eq_getElem?_getD]
  obtain ⟨_, hranks_eq, _⟩ := blockRank_exact d.block raw pos5 hbl_raw
  obtain ⟨hdeg, _⟩ := gatePass_exact d x.2.shape degCap
  change (parseHigh (raw, degCap)).1.deg = max 1 (min degCap d.degree)
  rw [parseHigh_deg_raw]
  dsimp only
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1]
  change max 1 (gatePassFn ((raw.getD (pos3 + 3) 0, d.U, degCap, 5,
      (parseCircHdrFn ((raw.getD (pos3 + 3) 0, pos5 + 1 + 2 * raw.getD (pos3 + 2) 0,
        raw.length + 1), raw)).2.2.2.2.1),
    raw,
    (parseBlockRankFn ((raw.getD (pos3 + 2) 0, raw.getD (pos3 + 3) 0, pos5, 1), raw)).2.2.1,
    (parseCircHdrFn ((raw.getD (pos3 + 3) 0, pos5 + 1 + 2 * raw.getD (pos3 + 2) 0,
      raw.length + 1), raw)).2.1,
    (parseCircHdrFn ((raw.getD (pos3 + 3) 0, pos5 + 1 + 2 * raw.getD (pos3 + 2) 0,
      raw.length + 1), raw)).2.2.1)).2.2.1 = max 1 (min degCap d.degree)
  rw [hJK.1, hJK.2]
  dsimp only [parseBlockRankFn]
  rw [hranks_eq]
  exact hdeg

/-- If `2 ≤ degCap` and the parsed capped degree is strictly below `degCap`, then
`x.1.degree < degCap` unconditionally and `parseHigh` recovers the exact `ParsedHigh` and
`CircuitStore`. -/
theorem parseHigh_eq_of_deg_lt (x : HighInput) (degCap : ℕ) (h2 : 2 ≤ degCap)
    (hlt : (parseHigh (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), degCap)).1.deg < degCap) :
    parseHigh (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), degCap) =
      (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData) := by
  rw [parseHigh_deg_eq] at hlt
  exact parseHigh_eq x degCap (by omega)

/-- Linear cost bound of `parseHighRegion` in terms of `PublicInput.size x`. -/
theorem parseHighRegion_cost_le (x : HighInput) (degCap : ℕ) :
    parseHighRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), degCap) ≤
      600 * PublicInput.size x := by
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  have hraw := parseHighRegion_cost_raw raw degCap
  have hraw_eq := encode_highData_eq x.1
  have hhdr : raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m := by
    have h : raw = Formalgo.Code.encode (Value := ℕ) x.1.sections := rfl
    rw [h, hraw_eq]; simp [List.append_assoc]
  have hJK : raw.getD (9 + 9 * x.1.m + 1 + 3 * x.1.n + 2) 0 = x.1.J ∧
      raw.getD (9 + 9 * x.1.m + 1 + 3 * x.1.n + 3) 0 = x.1.K := by
    set pre3 := [7 + x.1.K, 1, 5, x.1.n, x.1.m, x.1.U, x.1.eps, x.1.delta] ++
        rawEdges x.1 ++ rawDems x.1
    have hpre : pre3.length = 9 + 9 * x.1.m + 1 + 3 * x.1.n := by
      simp only [pre3, List.length_append, List.length_cons, List.length_nil, rawEdges_len,
        rawDems_len]; omega
    have hsp : raw = pre3 ++ ([1, 2, x.1.J, x.1.K] ++ rawGroups x.1 ++ rawBlocks x.1 ++
        rawCircs x.1 ++ rawTail x.1) := by
      have h : raw = Formalgo.Code.encode (Value := ℕ) x.1.sections := rfl
      rw [h, hraw_eq]; simp [pre3, List.append_assoc]
    constructor
    · rw [hsp, ← hpre, getD_append_right]; rfl
    · rw [hsp, ← hpre, getD_append_right]; rfl
  dsimp only at hraw
  rw [hhdr.1, hhdr.2, hJK.1, hJK.2] at hraw
  have hlen : raw.length ≤ 80 * PublicInput.size x := highInput_encode_length_le_size x
  have hdims := highInput_size_ge_dims x
  have hpos := highInput_size_pos x
  have hK : x.1.K ≤ x.1.K * (x.1.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end BlockFlow.Word.Applications.High
