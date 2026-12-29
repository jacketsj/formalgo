import BlockFlow.Word.Applications.High.Curvature
import BlockFlow.Word.Applications.High.ClipEval
import BlockFlow.Word.Program.Types
import BlockFlow.Applications.Circuit.Precision.Physical.Scan
import Engine.PlanAllocation
import MachineKit.VerifiedRegionWork
import MachineKit.RowChanges

/-!
# `ParsedHigh`, ascending circuit localization, and subproblem `CoreInstance ClipStore`

Provides the shared flat representation `ParsedHigh` used by `THigh`, `TKCommodity`,
and `TKMultiflow`, together with:
1. `ParsedHigh.toSubCore` and compiled `toSubCoreRegion` (`O(n + m + 1)`).
2. Ascending-order circuit localization (`ascLocalCircuit`, `highCircuitBlocks`,
   `highCircuitStore`) matching `WordSpec.member`.
3. `highSubCore : Program.CoreInstance ClipStore` for any valid `(x : HighInput, r_num, r_den)`
   with `r ≥ lo / (2 * U)`, proving `toParsed` agreement, `Implements`, `R_dims`, `R_curv`,
   and `AcceptsDual → ApproxGood` (via `interiorize_good`).
4. Polynomial scale, size, and `inputMetric` domination bounds for `HighInput`.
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
open BlockFlow BlockFlow.BlockInstance BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Scaling BlockFlow.Applications.Scaling.SmoothClip
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Flat `ParsedHigh` representation & `toSubCoreRegion` -/

/-- Flat parsed high-power flow instance shared by `THigh`, `TKCommodity`, and `TKMultiflow`:
- `((n, m, J, K), (U, eps, delta))`
- `(p, lo, hi)`
- `(sMax, deg, arity)`
- `edges`, `demands`, `blocks`. -/
abbrev ParsedHigh :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
  (ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ) ×
  List ParsedEdge ×
  List FixedGrid.Parts ×
  List ℕ

namespace ParsedHigh
variable (h : ParsedHigh)

def n : ℕ := h.1.1.1
def m : ℕ := h.1.1.2.1
def J : ℕ := h.1.1.2.2.1
def K : ℕ := h.1.1.2.2.2
def U : ℕ := h.1.2.1
def eps : ℕ := h.1.2.2.1
def delta : ℕ := h.1.2.2.2
def p : ℕ := h.2.1.1
def lo : ℕ := h.2.1.2.1
def hi : ℕ := h.2.1.2.2
def sMax : ℕ := h.2.2.1.1
def deg : ℕ := h.2.2.1.2.1
def arity : ℕ := h.2.2.1.2.2
def edges : List ParsedEdge := h.2.2.2.1
def demands : List FixedGrid.Parts := h.2.2.2.2.1
def blocks : List ℕ := h.2.2.2.2.2

/-- Polynomial scale multiplier matching `highScaleMult`. -/
def scaleMult : ℕ :=
  h.K * (1 + h.p * (2 * h.U * h.U) + h.p * h.p * (2 * h.U * h.U) * (2 * h.U * h.U)) + 1

def subMult : ℕ := 64 * h.scaleMult
def subU : ℕ := h.subMult * h.U
def subEps : ℕ := 32 * h.scaleMult * h.eps
def subDelta : ℕ := h.scaleMult * h.eps
def subLnum : ℕ := 2 * h.p * h.deg
def subR : ℕ := 4 + 2 * h.n + 2 * h.m + 2 * h.K + 2 * h.subU + h.subLnum + 2 * h.sMax
def highR : ℕ := 2 * max (2 + h.n + h.m + h.K + h.U + h.sMax) (h.p * h.deg)
def baseWork : ℕ := h.sMax + h.arity + Nat.clog 2 (h.p + 1) + 1
def interiorDen : ℕ := 64 * h.subU * h.U

/-- Exact `ParsedHigh` encoding of a `HighData`. -/
def ofHighData (d : HighData) : ParsedHigh :=
  (((d.n, d.m, d.J, d.K), (d.U, d.eps, d.delta)),
   (d.p, d.lo, d.hi),
   (d.size, d.degree, blockArity d.block),
   List.ofFn fun e =>
     (((d.tail e).val, (d.head e).val),
      (((d.lower e).toNat, (-d.lower e).toNat),
       ((d.upper e).toNat, (-d.upper e).toNat),
       ((d.start e).toNat, (-d.start e).toNat)),
      (d.group e).val, d.coeff e),
   List.ofFn fun v => ((d.demand v).toNat, (-d.demand v).toNat),
   List.ofFn fun j => (d.block j).val)

def scaleParts (M : ℕ) (q : FixedGrid.Parts) : FixedGrid.Parts :=
  (M * q.1, M * q.2)

def scaleEdge (M : ℕ) (e : ParsedEdge) : ParsedEdge :=
  (e.1, (scaleParts M e.2.1.1, scaleParts M e.2.1.2.1, scaleParts M e.2.1.2.2),
    (e.2.2.1, M * e.2.2.2))

/-- Rescaled `ParsedCore` for every clipped subproblem of `h` (independent of `r`). -/
def toSubCore : ParsedCore :=
  let M := h.subMult
  (((h.n, h.m, h.J, h.K), (h.subU, h.subEps, h.subDelta)),
   (h.subLnum, 1),
   (h.subR, h.arity, h.baseWork),
   (List.range h.edges.length).map (fun i => scaleEdge M (h.edges.getD i default)),
   (List.range h.demands.length).map (fun i => scaleParts M (h.demands.getD i default)),
   h.blocks)

theorem scaleMult_ofHighData (d : HighData) :
    (ofHighData d).scaleMult = highScaleMult d := by
  unfold scaleMult highScaleMult ofHighData K p U
  ring

theorem subU_ofHighData (d : HighData) :
    (ofHighData d).subU = highSubU d := by
  unfold subU subMult highSubU
  rw [scaleMult_ofHighData]
  rfl

theorem subEps_ofHighData (d : HighData) :
    (ofHighData d).subEps = highSubEps d := by
  unfold subEps highSubEps
  rw [scaleMult_ofHighData]
  rfl

theorem subDelta_ofHighData (d : HighData) :
    (ofHighData d).subDelta = highSubDelta d := by
  unfold subDelta highSubDelta
  rw [scaleMult_ofHighData]
  rfl

theorem interiorDen_ofHighData (d : HighData) :
    (ofHighData d).interiorDen = interiorDenom d := by
  unfold interiorDen interiorDenom
  rw [subU_ofHighData]
  rfl

theorem highR_ofHighData (d : HighData) :
    (ofHighData d).highR = d.R := by
  unfold highR HighData.R HighData.powerDegree CircData.N ofHighData n m K U sMax p deg
  rfl

end ParsedHigh

/-! ### Reusable `Scan`-based quadratic-envelope loop & compiled `toSubCoreRegion` -/

/-- A `Scan.region` variant whose accumulator `A` may grow up to `M * M + M` while
the read-only frame `P` stays `SizeOK M`. Reusable across `Codec`, `EvalTotal`, and `Multi`. -/
def squareScanBound {P A : Type} [Layout P] [Layout A] [Code P Nat] [Code A Nat]
    (f : Physical.Scan.State P A → Physical.Scan.State P A)
    (fee : Physical.Scan.State P A → Nat)
    (h1 : ∀ s, (f s).1 = s.1)
    (hf : ∀ M s, SizeOK M s.1 → SizeOK (M * M + M) s.2 → SizeOK (M * M + M) (f s).2) :
    IterationBound (Kernel.call f fee) where
  cap := Envelope.square
  inv M _ s := SizeOK M s.1 ∧ SizeOK (M * M + M) s.2
  start h := by
    obtain ⟨hP, hA⟩ := SizeOK.pair_iff.mp h
    exact ⟨hP, SizeOK.widen hA (Envelope.square.covers _ 0)⟩
  step := by
    intro M k x y j h hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨by rw [h1]; exact h.1, hf M x h.1 h.2⟩
  fits _ h := SizeOK.pair_iff.mpr ⟨SizeOK.widen h.1 (Envelope.square.covers _ 0), h.2⟩

/-- Compiled `Scan` countdown loop with quadratic accumulator envelope `Envelope.square`. -/
def squareScanRegion {P A : Type} [Layout P] [Layout A] [Code P Nat] [Code A Nat]
    [Loader (Physical.Scan.State P A)] [Layout.MetricBound (Physical.Scan.State P A)]
    (f : Physical.Scan.State P A → Physical.Scan.State P A) (b : VerifiedRegion f)
    (test : CheckedProbe (Countdown.more (Physical.Scan.remaining (P := P) (A := A)) Physical.Scan.flag))
    (hr : ∀ s, Physical.Scan.remaining (f s) = Physical.Scan.remaining s - 1)
    (h1 : ∀ s, (f s).1 = s.1)
    (hf : ∀ M s, SizeOK M s.1 → SizeOK (M * M + M) s.2 → SizeOK (M * M + M) (f s).2) :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag f) :=
  VerifiedRegion.countdown Physical.Scan.remaining Physical.Scan.flag f b test (fun s _ => hr s)
    (squareScanBound f b.plan.cost h1 hf)

theorem scan_charge_le {P A : Type}
    {f : Physical.Scan.State P A → Physical.Scan.State P A}
    {p : Physical.Scan.State P A → ℕ} {B : ℕ}
    (n : ℕ) (st : Physical.Scan.State P A) (h : ∀ j < n, p (f^[j] st) ≤ B) :
    Countdown.charge Physical.Scan.flag f p n st ≤ n * (B + 2) + 1 := by
  induction n generalizing st with
  | zero => simp [Countdown.charge]
  | succ n ih =>
    simp only [Countdown.charge, Physical.Scan.flag, ↓reduceIte]
    have h0 : p st ≤ B := h 0 (Nat.zero_lt_succ n)
    have hrest : Countdown.charge Physical.Scan.flag f p n (f st) ≤ n * (B + 2) + 1 :=
      ih (f st) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        simpa [Function.iterate_succ_apply] using this)
    rw [Nat.succ_mul]
    omega

theorem foldl_range_set_eq {α : Type} [Inhabited α] (n : ℕ) (g : ℕ → α) :
    (List.range n).foldl (fun acc i => acc.set i (g i)) (List.replicate n default) =
      (List.range n).map g := by
  have hgen : ∀ k ≤ n,
      (List.range k).foldl (fun acc i => acc.set i (g i)) (List.replicate n default) =
        (List.range k).map g ++ List.replicate (n - k) default := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, List.replicate_succ, List.set_append_right _ _ (by simp)]
      simp [List.append_assoc]
  simpa using hgen n le_rfl

private theorem sizeOK_scaleParts {M_b M : ℕ} {q : FixedGrid.Parts}
    (hM : M < M_b) (hq : SizeOK M_b q) :
    SizeOK (M_b * M_b + M_b) (ParsedHigh.scaleParts M q) := by
  rcases q with ⟨a, b⟩
  simp only [ParsedHigh.scaleParts, SizeOK.pair_iff, SizeOK.nat_iff] at hq ⊢
  exact ⟨by nlinarith only [hM, hq.1], by nlinarith only [hM, hq.2]⟩

private theorem sizeOK_scaleEdge {M_b M : ℕ} {e : ParsedEdge}
    (hM : M < M_b) (he : SizeOK M_b e) :
    SizeOK (M_b * M_b + M_b) (ParsedHigh.scaleEdge M e) := by
  rcases e with ⟨⟨t, h⟩, ⟨⟨l1, l2⟩, ⟨u1, u2⟩, ⟨s1, s2⟩⟩, ⟨g, c⟩⟩
  simp only [SizeOK.pair_iff, SizeOK.nat_iff] at he
  obtain ⟨⟨ht, hh⟩, ⟨⟨hl1, hl2⟩, ⟨hu1, hu2⟩, ⟨hs1, hs2⟩⟩, ⟨hg, hc⟩⟩ := he
  simp only [ParsedHigh.scaleEdge, ParsedHigh.scaleParts, SizeOK.pair_iff, SizeOK.nat_iff]
  refine ⟨⟨by nlinarith only [ht], by nlinarith only [hh]⟩,
    ⟨⟨by nlinarith only [hM, hl1], by nlinarith only [hM, hl2]⟩,
     ⟨by nlinarith only [hM, hu1], by nlinarith only [hM, hu2]⟩,
     ⟨by nlinarith only [hM, hs1], by nlinarith only [hM, hs2]⟩⟩,
    ⟨by nlinarith only [hg], by nlinarith only [hM, hc]⟩⟩

private theorem sizeOK_default_parts {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : FixedGrid.Parts) :=
  SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hM, SizeOK.nat_iff.mpr hM⟩

private theorem sizeOK_default_edge {M : ℕ} (hM : 0 < M) :
    SizeOK M (default : ParsedEdge) := by
  simp only [default, SizeOK.pair_iff, SizeOK.nat_iff]
  exact ⟨⟨hM, hM⟩, ⟨⟨hM, hM⟩, ⟨hM, hM⟩, ⟨hM, hM⟩⟩, ⟨hM, hM⟩⟩

private abbrev ScaleEdgeFrame := ℕ × List ParsedEdge
private abbrev ScaleEdgeState := Physical.Scan.State ScaleEdgeFrame (List ParsedEdge)

private def scaleEdgeTick : ScaleEdgeState → ScaleEdgeState :=
  Physical.Scan.forwardTick (fun p => p.2.length)
    (fun p acc i => acc.set i (ParsedHigh.scaleEdge p.1 (p.2.getD i default)))

set_option maxHeartbeats 600000 in
private noncomputable def scaleEdgeTickRegion : VerifiedRegion scaleEdgeTick :=
  ((verified_action(fun s : ScaleEdgeState =>
      (ParsedHigh.scaleEdge s.1.1 (s.1.2.getD (s.1.2.length - s.2.2) default), s))).thenDo
    (verified_action(fun z : ParsedEdge × ScaleEdgeState =>
      (z.2.1, z.2.2.1.set (z.2.1.2.length - z.2.2.2) z.1, z.2.2.2 - 1)))).congr (fun _ => rfl)

private def scaleEdgeAllocWork (p : ScaleEdgeFrame) : ℕ := p.2.length + 2
private instance : Growth scaleEdgeAllocWork := by unfold scaleEdgeAllocWork; infer_instance

private theorem scaleEdgeAlloc_cost (p : ScaleEdgeFrame) :
    (((Algorithm.appendRowsDefault ParsedEdge (fun q : ScaleEdgeFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl)).cost p ≤
      scaleEdgeAllocWork p := by
  change p.2.length + 1 + 1 ≤ p.2.length + 2
  omega

private noncomputable def scaleEdgeAlloc :
    VerifiedRegion (fun p : ScaleEdgeFrame =>
      (p, List.replicate p.2.length (default : ParsedEdge), p.2.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault ParsedEdge (fun q : ScaleEdgeFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl),
    scaleEdgeAllocWork,
    scaleEdgeAlloc_cost)

private noncomputable def scaleEdgeLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag scaleEdgeTick) :=
  squareScanRegion scaleEdgeTick scaleEdgeTickRegion
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := ScaleEdgeFrame) (A := List ParsedEdge)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hM, hxs⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hM)
      refine SizeOK.pair_iff.mpr ⟨?_, ?_⟩
      · apply SizeOK.rowSet hacc
        exact sizeOK_scaleEdge (SizeOK.nat_iff.mp hM)
          (SizeOK.rowGet hxs (sizeOK_default_edge hMpos))
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private noncomputable def scaleEdgesRegion :
    VerifiedRegion (fun p : ScaleEdgeFrame =>
      (List.range p.2.length).map (fun i => ParsedHigh.scaleEdge p.1 (p.2.getD i default))) :=
  ((scaleEdgeAlloc.thenDo scaleEdgeLoop).thenDo
    (verified_action(fun s : ScaleEdgeState => s.2.1))).congr (fun p => by
      dsimp only [Countdown.output, Physical.Scan.remaining, scaleEdgeTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

private theorem scaleEdgesRegion_cost_le (p : ScaleEdgeFrame) :
    scaleEdgesRegion.plan.cost p ≤ 5 * p.2.length + 8 := by
  simp only [scaleEdgesRegion, scaleEdgeAlloc, scaleEdgeLoop, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, scaleEdgeAllocWork]
  change (p.2.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag scaleEdgeTick
        scaleEdgeTickRegion.plan.cost
        (p, List.replicate p.2.length (default : ParsedEdge), p.2.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  have htick : ∀ s, scaleEdgeTickRegion.plan.cost s ≤ 2 := fun _ => by
    simp only [scaleEdgeTickRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost]
    omega
  have hch := scan_charge_le (f := scaleEdgeTick) (p := scaleEdgeTickRegion.plan.cost) (B := 2)
    p.2.length (p, List.replicate p.2.length (default : ParsedEdge), p.2.length)
    (fun j _ => htick _)
  omega

private abbrev ScaleDemFrame := ℕ × List FixedGrid.Parts
private abbrev ScaleDemState := Physical.Scan.State ScaleDemFrame (List FixedGrid.Parts)

private def scaleDemTick : ScaleDemState → ScaleDemState :=
  Physical.Scan.forwardTick (fun p => p.2.length)
    (fun p acc i => acc.set i (ParsedHigh.scaleParts p.1 (p.2.getD i default)))

private def scaleDemAllocWork (p : ScaleDemFrame) : ℕ := p.2.length + 2
private instance : Growth scaleDemAllocWork := by unfold scaleDemAllocWork; infer_instance

private theorem scaleDemAlloc_cost (p : ScaleDemFrame) :
    (((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : ScaleDemFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl)).cost p ≤
      scaleDemAllocWork p := by
  change p.2.length + 1 + 1 ≤ p.2.length + 2
  omega

private noncomputable def scaleDemAlloc :
    VerifiedRegion (fun p : ScaleDemFrame =>
      (p, List.replicate p.2.length (default : FixedGrid.Parts), p.2.length)) :=
  verified_bounded(
    ((Algorithm.appendRowsDefault FixedGrid.Parts (fun q : ScaleDemFrame => q.2.length)).map
      (fun z => (z.1, z.2, z.1.2.length))).congr (fun _ => rfl),
    scaleDemAllocWork,
    scaleDemAlloc_cost)

private noncomputable def scaleDemLoop :
    VerifiedRegion (Countdown.output Physical.Scan.remaining Physical.Scan.flag scaleDemTick) :=
  squareScanRegion scaleDemTick (verified_action(scaleDemTick))
    (compile_checked_probe(Countdown.more (Physical.Scan.remaining (P := ScaleDemFrame) (A := List FixedGrid.Parts)) Physical.Scan.flag))
    (fun _ => rfl) (fun _ => rfl)
    (fun M s hP hA => by
      obtain ⟨hM, hxs⟩ := SizeOK.pair_iff.mp hP
      obtain ⟨hacc, hrem⟩ := SizeOK.pair_iff.mp hA
      have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (SizeOK.nat_iff.mp hM)
      refine SizeOK.pair_iff.mpr ⟨?_, ?_⟩
      · exact SizeOK.rowSet hacc (sizeOK_scaleParts (SizeOK.nat_iff.mp hM)
          (SizeOK.rowGet hxs (sizeOK_default_parts hMpos)))
      · exact SizeOK.nat_iff.mpr ((Nat.sub_le _ _).trans_lt (SizeOK.nat_iff.mp hrem)))

private noncomputable def scaleDemsRegion :
    VerifiedRegion (fun p : ScaleDemFrame =>
      (List.range p.2.length).map (fun i => ParsedHigh.scaleParts p.1 (p.2.getD i default))) :=
  ((scaleDemAlloc.thenDo scaleDemLoop).thenDo
    (verified_action(fun s : ScaleDemState => s.2.1))).congr (fun p => by
      dsimp only [Countdown.output, Physical.Scan.remaining, scaleDemTick]
      rw [Physical.Scan.forward_run _ _ _ _ _ le_rfl]
      simp only [Nat.sub_self, ← List.range_eq_range', foldl_range_set_eq])

private theorem scaleDemsRegion_cost_le (p : ScaleDemFrame) :
    scaleDemsRegion.plan.cost p ≤ 4 * p.2.length + 8 := by
  simp only [scaleDemsRegion, scaleDemAlloc, scaleDemLoop, squareScanRegion,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
    VerifiedRegion.ofBound_cost, scaleDemAllocWork]
  change (p.2.length + 2) +
      Countdown.metered Physical.Scan.remaining Physical.Scan.flag scaleDemTick
        (verified_action(scaleDemTick)).plan.cost
        (p, List.replicate p.2.length (default : FixedGrid.Parts), p.2.length) + 1 ≤ _
  unfold Countdown.metered Physical.Scan.remaining
  dsimp only
  have hch := scan_charge_le (f := scaleDemTick)
    (p := (verified_action(scaleDemTick)).plan.cost) (B := 1)
    p.2.length (p, List.replicate p.2.length (default : FixedGrid.Parts), p.2.length)
    (fun _ _ => le_rfl)
  omega

private abbrev SubCoreMeta :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ

/-- Compiled `VerifiedRegion` for `ParsedHigh.toSubCore` (zero array aliasing, linear cost). -/
noncomputable def toSubCoreRegion : VerifiedRegion ParsedHigh.toSubCore :=
  let s0 := (verified_action(fun h : ParsedHigh => (h.p + 1, h))).thenDo
    (ceilLogRegion.first ParsedHigh)
  let s1 := (s0.thenDo (verified_action(fun z : ℕ × ParsedHigh =>
      let h := z.2
      let M := h.subMult
      let hdr : SubCoreMeta :=
        (((h.n, h.m, h.J, h.K), (h.subU, h.subEps, h.subDelta)),
         (h.subLnum, 1),
         (h.subR, h.arity, h.sMax + h.arity + z.1 + 1), M)
      ((M, h.edges), (hdr, h.demands, h.blocks))))).thenDo
    (scaleEdgesRegion.first (SubCoreMeta × List FixedGrid.Parts × List ℕ))
  let s2 := (s1.thenDo (verified_action(fun z : List ParsedEdge × (SubCoreMeta × List FixedGrid.Parts × List ℕ) =>
      ((z.2.1.2.2.2, z.2.2.1), (z.2.1, z.1, z.2.2.2))))).thenDo
    (scaleDemsRegion.first (SubCoreMeta × List ParsedEdge × List ℕ))
  (s2.thenDo (verified_action(fun z : List FixedGrid.Parts × (SubCoreMeta × List ParsedEdge × List ℕ) =>
      (z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.2.1, z.1, z.2.2.2)))).congr (fun _ => rfl)

theorem toSubCoreRegion_cost_le (h : ParsedHigh) :
    toSubCoreRegion.plan.cost h ≤
      5 * h.edges.length + 4 * h.demands.length + 2 * (h.p + 1).log2 + 30 := by
  simp only [toSubCoreRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have hcl : ceilLogRegion.plan.cost (h.p + 1) = 2 * (h.p + 1).log2 + 6 := rfl
  have he := scaleEdgesRegion_cost_le (h.subMult, h.edges)
  have hd := scaleDemsRegion_cost_le (h.subMult, h.demands)
  rw [hcl]
  dsimp only at he hd ⊢
  omega

/-! ## 2. Ascending-order circuit localization & `CircuitStore` -/

section AscLocal

variable {J K : ℕ} (block : Fin J → Fin K)

/-- Local rank of `j : Fin J` inside block `block j` in strictly ascending group order. -/
def ascRankVal (j : Fin J) : ℕ :=
  (Finset.univ.filter fun j' : Fin J => j'.val < j.val ∧ block j' = block j).card

theorem ascRankVal_lt (j : Fin J) : ascRankVal block j < (members block (block j)).card := by
  unfold ascRankVal members
  refine Finset.card_lt_card ⟨fun j' hj' => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    exact hj'.2
  · have hj : j ∈ Finset.univ.filter (fun j' : Fin J => block j' = block j) := by simp
    have hlt := hsub hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlt
    exact lt_irrefl _ hlt.1

/-- Local coordinate `Fin (members block B).card` for any `j : Fin J` with `block j = B`. -/
def ascRank (B : Fin K) (j : Fin J) (hj : block j = B) : Fin (members block B).card :=
  ⟨ascRankVal block j, by subst hj; exact ascRankVal_lt block j⟩

theorem member_ascRank (B : Fin K) (j : Fin J) (hj : block j = B) :
    member block B (ascRank block B j hj) = j := by
  have hjmem : j ∈ members block B := by simp [members, hj]
  have hrange : Set.range (member block B) = (members block B : Set (Fin J)) := by
    unfold member
    exact Finset.range_orderEmbOfFin (members block B) rfl
  have hmemR : j ∈ Set.range (member block B) := by rw [hrange]; exact hjmem
  obtain ⟨t, ht⟩ := hmemR
  suffices hteq : t = ascRank block B j hj by rw [← hteq]; exact ht
  apply Fin.ext
  have hbi : (Finset.univ.filter fun s : Fin (members block B).card => s.val < t.val).card =
      ascRankVal block j := by
    unfold ascRankVal
    refine Finset.card_bij (fun s _ => member block B s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hlt : member block B s < member block B t :=
        ((members block B).orderEmbOfFin rfl).strictMono (by exact hs)
      rw [ht] at hlt
      have hmemB : member block B s ∈ members block B :=
        Finset.orderEmbOfFin_mem (members block B) rfl s
      simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hmemB
      exact ⟨hlt, hmemB.trans hj.symm⟩
    · intro s1 _ s2 _ h
      exact ((members block B).orderEmbOfFin rfl).injective h
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hj'mem : j' ∈ Set.range (member block B) := by
        rw [hrange]; simp [members, hj'.2, hj]
      obtain ⟨s, hs⟩ := hj'mem
      refine ⟨s, ?_, hs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : member block B s < member block B t := by rw [hs, ht]; exact hj'.1
      exact ((members block B).orderEmbOfFin rfl).lt_iff_lt.mp hlt
  have hcard : (Finset.univ.filter fun s : Fin (members block B).card => s.val < t.val).card = t.val := by
    have hbij : (Finset.univ.filter fun s : Fin (members block B).card => s.val < t.val).card =
        (Finset.range t.val).card := by
      refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp [Finset.mem_range, hs]
      · intro s1 _ s2 _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨⟨k, hk.trans t.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    rw [hbij, Finset.card_range]
  rw [← hcard, hbi]
  rfl

theorem ascRank_member (B : Fin K) (t : Fin (members block B).card) :
    ascRank block B (member block B t) (by
      have h := Finset.orderEmbOfFin_mem (members block B) rfl t
      simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h) = t := by
  have h1 := member_ascRank block B (member block B t) (by
    have h := Finset.orderEmbOfFin_mem (members block B) rfl t
    simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h)
  exact ((members block B).orderEmbOfFin rfl).injective h1

/-- Localize one gate supported on block `B` to ascending local coordinates. -/
def ascLocalGate (B : Fin K) {n : ℕ} (g : Gate J n) (hs : g.Supported {j | block j = B}) :
    Gate (members block B).card n :=
  match g with
  | .input j => .input (ascRank block B j hs)
  | .constant a ha => .constant a ha
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .div i j => .div i j

/-- Localize a DAG supported on block `B` to ascending local coordinates. -/
def ascLocalDAG (B : Fin K) : {n : ℕ} → (dag : DAG J n) → dag.Supported {j | block j = B} →
    DAG (members block B).card n
  | _, .empty, _ => .empty
  | _, .snoc d g, hs => .snoc (ascLocalDAG B d hs.1) (ascLocalGate block B g hs.2)

theorem ascLocalGate_degree (B : Fin K) {n : ℕ} (g : Gate J n)
    (hs : g.Supported {j | block j = B}) (v : Vector ℕ n) :
    (ascLocalGate block B g hs).degree v = g.degree v := by
  cases g <;> rfl

theorem ascLocalDAG_degrees (B : Fin K) {n : ℕ} (dag : DAG J n)
    (hs : dag.Supported {j | block j = B}) :
    (ascLocalDAG block B dag hs).degrees = dag.degrees := by
  induction dag with
  | empty => rfl
  | snoc d g ih =>
    simp only [ascLocalDAG, DAG.degrees, ih hs.1, ascLocalGate_degree]

theorem ascLocalDAG_values (B : Fin K) {n : ℕ} (dag : DAG J n)
    (hs : dag.Supported {j | block j = B}) (z : Fin J → ℝ) :
    (ascLocalDAG block B dag hs).values (fun t => z (member block B t)) = dag.values z := by
  induction dag with
  | empty => rfl
  | snoc d g ih =>
    simp only [ascLocalDAG, DAG.values, ih hs.1]
    congr 1
    cases g with
    | input j =>
      change z (member block B (ascRank block B j hs.2)) = z j
      rw [member_ascRank]
    | constant _ _ => rfl
    | add _ _ => rfl
    | mul _ _ => rfl
    | div _ _ => rfl

theorem ascLocalDAG_defined (B : Fin K) {n : ℕ} (dag : DAG J n)
    (hs : dag.Supported {j | block j = B}) (z : Fin J → ℝ) :
    (ascLocalDAG block B dag hs).Defined (fun t => z (member block B t)) ↔ dag.Defined z := by
  induction dag with
  | empty => rfl
  | snoc d g ih =>
    simp only [ascLocalDAG, DAG.Defined, ih hs.1, ascLocalDAG_values]
    cases g <;> rfl

/-- Localized circuit of block `B` in ascending `WordSpec.member` order. -/
def ascLocalCircuit (B : Fin K) (bc : Circuit.BlockCost block B) :
    Circuit (members block B).card :=
  ⟨bc.circuit.size, ascLocalDAG block B bc.circuit.dag bc.support, bc.circuit.out⟩

theorem ascLocalCircuit_cost (B : Fin K) (bc : Circuit.BlockCost block B) (z : Fin J → ℝ) :
    (ascLocalCircuit block B bc).cost (fun t => z (member block B t)) = bc.circuit.cost z := by
  unfold ascLocalCircuit Circuit.cost
  dsimp only
  rw [ascLocalDAG_values]

theorem ascLocalCircuit_safe (B : Fin K) (bc : Circuit.BlockCost block B) :
    (ascLocalCircuit block B bc).SafeAtZero := by
  unfold ascLocalCircuit Circuit.SafeAtZero
  dsimp only
  exact (ascLocalDAG_defined block B bc.circuit.dag bc.support (fun _ => 0)).mpr bc.safe

end AscLocal

/-- `Eval.CircuitBlocks` for any `CircData` with `Shape`. -/
def highCircuitBlocks (d : CircData) (h : d.Shape) : CircuitBlocks where
  K := d.K
  width B := (members d.block B).card
  circuit B := ascLocalCircuit d.block B (d.cost B)
  safe B := ascLocalCircuit_safe d.block B (d.cost B)
  Q := max 1 (max d.size d.degree)
  one_le := le_max_left 1 _
  size_le B := by
    change (d.cost B).circuit.size ≤ max 1 (max d.size d.degree)
    exact (Finset.le_sup (f := fun B => (d.cost B).circuit.size) (Finset.mem_univ B)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  degree_le B i := by
    change (ascLocalDAG d.block B (d.cost B).circuit.dag (d.cost B).support).degrees[i.val] ≤ _
    rw [ascLocalDAG_degrees]
    exact (h.gates B i).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Localized `RatRow` for one gate of a circuit over denominator `U`. -/
noncomputable def highRatRow (U : ℕ) {J K n : ℕ} (block : Fin J → Fin K)
    (g : Gate J n) : Rational.RatRow :=
  match g with
  | .input j => (0, ascRankVal block j, 0, ((0, 0), 1))
  | .constant a _ => (1, 0, 0, ((⌊a * U⌋₊, 0), U))
  | .add i j => (2, i.val, j.val, ((0, 0), 1))
  | .mul i j => (3, i.val, j.val, ((0, 0), 1))
  | .div i j => (4, i.val, j.val, ((0, 0), 1))

/-- Localized `RatRow` list for a DAG. -/
noncomputable def highRatRows (U : ℕ) {J K : ℕ} (block : Fin J → Fin K) :
    {n : ℕ} → DAG J n → List Rational.RatRow
  | _, .empty => []
  | _, .snoc d g => highRatRows U block d ++ [highRatRow U block g]

theorem highRatRows_length (U : ℕ) {J K : ℕ} (block : Fin J → Fin K) {n : ℕ} (dag : DAG J n) :
    (highRatRows U block dag).length = n := by
  induction dag with
  | empty => rfl
  | snoc d g ih => simp [highRatRows, ih]

theorem highRatRow_rep (U : ℕ) (hU : 0 < U) {J K n : ℕ} (block : Fin J → Fin K) (B : Fin K)
    (g : Gate J n) (hs : g.Supported {j | block j = B})
    (hg : ∀ a ha, g = .constant a ha → ∃ j ≤ U ^ 2, a = (j : ℝ) / U) :
    Rational.GateRep (2 * Nat.clog 2 (U + 1) + 1) (ascLocalGate block B g hs)
      (highRatRow U block g) := by
  have h1pow : 1 ≤ 2 ^ (2 * Nat.clog 2 (U + 1) + 1) := Nat.one_le_two_pow
  cases g with
  | input j =>
    refine ⟨⟨by simp [highRatRow, FixedGrid.magnitude], by simpa [highRatRow] using h1pow⟩,
      rfl, rfl, rfl⟩
  | constant a ha =>
    obtain ⟨num, hnum, rfl⟩ := hg a ha rfl
    have hU' : (U : ℝ) ≠ 0 := by positivity
    have hfl : ⌊((num : ℝ) / U) * U⌋₊ = num := by
      rw [div_mul_cancel₀ _ hU', Nat.floor_natCast]
    have hUle : U ≤ 2 ^ Nat.clog 2 (U + 1) :=
      (Nat.le_succ U).trans (Nat.le_pow_clog (by decide) (U + 1))
    have hpow2 : (2 ^ Nat.clog 2 (U + 1)) ^ 2 = 2 ^ (2 * Nat.clog 2 (U + 1)) := by
      rw [← pow_mul, Nat.mul_comm]
    have hnum_pow : num ≤ 2 ^ (2 * Nat.clog 2 (U + 1) + 1) := by
      calc num ≤ U ^ 2 := hnum
        _ ≤ (2 ^ Nat.clog 2 (U + 1)) ^ 2 := Nat.pow_le_pow_left hUle 2
        _ = 2 ^ (2 * Nat.clog 2 (U + 1)) := hpow2
        _ ≤ 2 ^ (2 * Nat.clog 2 (U + 1) + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have hU_pow : U ≤ 2 ^ (2 * Nat.clog 2 (U + 1) + 1) :=
      hUle.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨⟨by simpa [highRatRow, FixedGrid.magnitude, hfl] using hnum_pow,
      by simpa [highRatRow] using hU_pow⟩, rfl, rfl, rfl, ?_⟩
    simp [highRatRow, hfl, SignedRatio.model, FixedGrid.raw]
  | add i j =>
    refine ⟨⟨by simp [highRatRow, FixedGrid.magnitude], by simpa [highRatRow] using h1pow⟩,
      rfl, rfl, rfl⟩
  | mul i j =>
    refine ⟨⟨by simp [highRatRow, FixedGrid.magnitude], by simpa [highRatRow] using h1pow⟩,
      rfl, rfl, rfl⟩
  | div i j =>
    refine ⟨⟨by simp [highRatRow, FixedGrid.magnitude], by simpa [highRatRow] using h1pow⟩,
      rfl, rfl, rfl⟩

theorem highRatRows_rep (U : ℕ) (hU : 0 < U) {J K : ℕ} (block : Fin J → Fin K) (B : Fin K)
    {n : ℕ} (dag : DAG J n) (hs : dag.Supported {j | block j = B})
    (hg : GridConstants U dag) :
    Rational.RowsRep (2 * Nat.clog 2 (U + 1) + 1) (ascLocalDAG block B dag hs)
      (highRatRows U block dag) := by
  induction dag with
  | empty => exact .nil
  | snoc d g ih =>
    exact .snoc (ih hs.1 hg.1)
      (highRatRow_rep U hU block B g hs.2 (by rintro a ha rfl; exact hg.2))

/-- Prefix sum of circuit gate counts before block `i`. -/
def circuitOffset (d : CircData) (i : ℕ) : ℕ :=
  ((List.finRange d.K).take i).foldl (fun acc B => acc + (d.cost B).circuit.size) 0

/-- Flat `CircuitStore` for any `CircData`. -/
noncomputable def highCircuitStore (d : CircData) : CircuitStore :=
  (max 1 (max d.size d.degree),
   List.ofFn fun B : Fin d.K => (circuitOffset d B.val, (d.cost B).circuit.size, (d.cost B).circuit.out.val),
   (List.finRange d.K).flatMap fun B => highRatRows d.U d.block (d.cost B).circuit.dag)

private theorem flatMap_drop_take {α β : Type} (l : List α) (f : α → List β) (i : ℕ)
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

theorem highCircuitStore_encodes (d : CircData) (h : d.Shape) :
    (highCircuitStore d).Encodes (highCircuitBlocks d h) (2 * Nat.clog 2 (d.U + 1) + 1) := by
  have hU : 0 < d.U := le_trans h.net.eps_pos h.net.eps_le
  refine ⟨rfl, by simp [highCircuitStore, highCircuitBlocks], fun B => ?_⟩
  let B' : Fin d.K := B
  refine ⟨circuitOffset d B'.val, ?_, ?_⟩
  · have hlt : B.val < d.K := B.isLt
    simp only [highCircuitStore, highCircuitBlocks, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hlt, dite_true, Option.getD_some]
    rfl
  · have hlen : ∀ B0 : Fin d.K,
        (highRatRows d.U d.block (d.cost B0).circuit.dag).length = (d.cost B0).circuit.size :=
      fun B0 => highRatRows_length d.U d.block _
    have hlt : B'.val < (List.finRange d.K).length := by simp
    have hslice := flatMap_drop_take (List.finRange d.K)
      (fun B0 => highRatRows d.U d.block (d.cost B0).circuit.dag) B'.val hlt
    have hidx : (List.finRange d.K)[B'.val]'hlt = B' := by simp
    rw [hidx] at hslice
    simp only [hlen] at hslice
    change Rational.RowsRep (2 * Nat.clog 2 (d.U + 1) + 1)
      (ascLocalDAG d.block B' (d.cost B').circuit.dag (d.cost B').support)
      (((List.finRange d.K).flatMap fun B0 =>
        highRatRows d.U d.block (d.cost B0).circuit.dag).drop (circuitOffset d B'.val) |>.take
          (d.cost B').circuit.size)
    unfold circuitOffset
    rw [hslice]
    exact highRatRows_rep d.U hU d.block B' _ (d.cost B').support (h.constants B')

theorem highCircuitStore_dir_length (d : CircData) :
    (highCircuitStore d).2.1.length = d.K := by
  simp [highCircuitStore]

theorem highCircuitStore_rows_length (d : CircData) :
    (highCircuitStore d).2.2.length ≤ d.K * d.size := by
  simp only [highCircuitStore, List.length_flatMap]
  calc ((List.finRange d.K).map fun B => (highRatRows d.U d.block (d.cost B).circuit.dag).length).sum
      ≤ ((List.finRange d.K).map fun _ : Fin d.K => d.size).sum := by
        apply List.sum_le_sum
        intro B _
        rw [highRatRows_length]
        exact Finset.le_sup (f := fun B => (d.cost B).circuit.size) (Finset.mem_univ B)
    _ = d.K * d.size := by simp [List.map_const']

/-! ## 3. Rescaled `highSubNet` and `highSubCore : CoreInstance ClipStore` -/

/-- Rescaled `NetData` for clipped subproblems of `d : HighData`: multiplies `U` and all integer
numerators (`lower, upper, start, demand`) by `M = 64 * highScaleMult d`, keeping every real
number unchanged while setting `ε_sub = ε / 2` and `δ_sub = ε / 64`. -/
def highSubNet (d : HighData) : NetData where
  n := d.n
  m := d.m
  U := highSubU d
  eps := highSubEps d
  delta := highSubDelta d
  tail := d.tail
  head := d.head
  lower e := (64 * highScaleMult d : ℤ) * d.lower e
  upper e := (64 * highScaleMult d : ℤ) * d.upper e
  start e := (64 * highScaleMult d : ℤ) * d.start e
  demand v := (64 * highScaleMult d : ℤ) * d.demand v

theorem highSubNet_val_mul (d : HighData) (hU : 0 < d.U) (j : ℤ) :
    (highSubNet d).val ((64 * highScaleMult d : ℤ) * j) = d.toNetData.val j := by
  unfold NetData.val highSubNet highSubU
  have hM : (highScaleMult d : ℝ) ≠ 0 := by
    have := highScaleMult_pos d; positivity
  have hU' : (d.U : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hM, hU']

theorem highSubNet_valid (x : HighInput) : (highSubNet x.1).Valid := by
  have hn := x.2.shape.net
  have hM : 1 ≤ highScaleMult x.1 := highScaleMult_pos x.1
  have hM64 : 1 ≤ 64 * highScaleMult x.1 := by omega
  have hM64Z : (0 : ℤ) < (64 * highScaleMult x.1 : ℤ) := by omega
  have hsmall : ∀ j : ℤ, x.1.toNetData.Small j →
      (highSubNet x.1).Small ((64 * highScaleMult x.1 : ℤ) * j) := by
    intro j hj
    unfold NetData.Small at hj ⊢
    dsimp only [highSubNet]
    unfold highSubU
    rw [Int.natAbs_mul]
    have hnat : (64 * highScaleMult x.1 : ℤ).natAbs = 64 * highScaleMult x.1 := by omega
    rw [hnat]
    calc (64 * highScaleMult x.1) * j.natAbs
        ≤ (64 * highScaleMult x.1) * x.1.U ^ 2 := Nat.mul_le_mul_left _ hj
      _ ≤ (64 * highScaleMult x.1) * ((64 * highScaleMult x.1) * x.1.U ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hM64)
      _ = (64 * highScaleMult x.1 * x.1.U) ^ 2 := by ring
  refine
    { eps_pos := by dsimp only [highSubNet]; unfold highSubEps; have := hn.eps_pos; nlinarith
      eps_le := by dsimp only [highSubNet]; unfold highSubEps highSubU; have := hn.eps_le; nlinarith
      delta_pos := by dsimp only [highSubNet]; unfold highSubDelta; have := hn.eps_pos; nlinarith
      delta_le := by dsimp only [highSubNet]; unfold highSubDelta highSubU; have := hn.eps_le; nlinarith
      lower_small := fun e => hsmall _ (hn.lower_small e)
      upper_small := fun e => hsmall _ (hn.upper_small e)
      start_small := fun e => hsmall _ (hn.start_small e)
      demand_small := fun v => hsmall _ (hn.demand_small v)
      interior := fun e => by
        have hi := hn.interior e
        exact ⟨mul_lt_mul_of_pos_left hi.1 hM64Z, mul_lt_mul_of_pos_left hi.2 hM64Z⟩
      balance := fun v => by
        change (highSubNet x.1).graph.inflow (fun e => (64 * highScaleMult x.1 : ℤ) * x.1.start e) v =
          (64 * highScaleMult x.1 : ℤ) * x.1.demand v
        have hbal := hn.balance v
        unfold Digraph.inflow NetData.graph at hbal ⊢
        dsimp only [highSubNet]
        rw [← hbal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring }

theorem highSubNet_startFlow (d : HighData) (hU : 0 < d.U) :
    (highSubNet d).startFlow = d.toNetData.startFlow := by
  funext e
  exact highSubNet_val_mul d hU (d.start e)

theorem highSubNet_feasible_iff (d : HighData) (hU : 0 < d.U) (f : Fin d.m → ℝ) :
    (highSubNet d).Feasible f ↔ d.toNetData.Feasible f := by
  unfold NetData.Feasible
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun e => ?_, fun v => ?_⟩
    · have he := h1 e
      change (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.lower e) ≤ f e ∧
        f e ≤ (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.upper e) at he
      rwa [highSubNet_val_mul d hU, highSubNet_val_mul d hU] at he
    · have hv := h2 v
      change d.toNetData.graph.inflow f v = (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.demand v) at hv
      rwa [highSubNet_val_mul d hU] at hv
  · refine ⟨fun e => ?_, fun v => ?_⟩
    · have he := h1 e
      change (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.lower e) ≤ f e ∧
        f e ≤ (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.upper e)
      rwa [highSubNet_val_mul d hU, highSubNet_val_mul d hU]
    · have hv := h2 v
      change d.toNetData.graph.inflow f v = (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.demand v)
      rwa [highSubNet_val_mul d hU]

/-- The clipped subproblem `CoreInstance ClipStore` at rational scale `r = r_num / r_den`. -/
noncomputable def highSubCore (x : HighInput) (r_num r_den : ℕ)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (W_ext : ℕ) (A_clip : ℕ) : CoreInstance ClipStore :=
  let d := x.1
  let hS := x.2.shape
  let M := 64 * highScaleMult d
  let P := highCircuitBlocks d.toCircData hS
  let sC := highCircuitStore d.toCircData
  let r : ℝ := (r_num : ℝ) / r_den
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hrn) (by exact_mod_cast hrd)
  have hM_pos : 1 ≤ M := by have := highScaleMult_pos d; omega
  have hU_pos : 0 < d.U := le_trans hS.net.eps_pos hS.net.eps_le
  have hM_coeff : ∀ e : Fin d.m, ((M * d.coeff e : ℕ) : ℝ) / (highSubU d : ℝ) =
      (d.coeff e : ℝ) / (d.U : ℝ) := by
    intro e
    unfold highSubU
    have hM' : (M : ℝ) ≠ 0 := by positivity
    change ((M * d.coeff e : ℕ) : ℝ) / ((M * d.U : ℕ) : ℝ) = (d.coeff e : ℝ) / (d.U : ℝ)
    push_cast
    field_simp [hM']
  have hload_eq : ∀ f : Fin d.m → ℝ,
      (fun j : Fin d.J => ∑ e with d.group e = j,
        ((M * d.coeff e : ℕ) : ℝ) / (highSubU d : ℝ) *
          (f e - (highSubNet d).val ((highSubNet d).lower e))) = d.load f := by
    intro f; funext j
    unfold CircData.load
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hM_coeff e]
    congr 1
    change f e - (highSubNet d).val ((64 * highScaleMult d : ℤ) * d.lower e) = _
    rw [highSubNet_val_mul d hU_pos]
  { net := highSubNet d
    valid := highSubNet_valid x
    J := d.J
    K := d.K
    group := d.group
    onto := hS.onto
    coeff e := M * d.coeff e
    coeff_pos e := Nat.mul_pos hM_pos (hS.coeff_pos e)
    coeff_le e := by
      change M * d.coeff e ≤ (M * d.U) ^ 2
      calc M * d.coeff e ≤ M * d.U ^ 2 := Nat.mul_le_mul_left _ (hS.coeff_le e)
        _ ≤ M * (M * d.U ^ 2) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hM_pos)
        _ = (M * d.U) ^ 2 := by ring
    block := d.block
    cost B := SmoothClip.cost (d.cost B).circuit.cost d.p r
    cost_local B u v huv := by
      unfold SmoothClip.cost SmoothClip.normalized
      rw [(d.cost B).local_cost huv]
    cost_nonneg B u hu :=
      SmoothClip.nonneg d.p (div_nonneg ((d.cost B).nonneg hu) hr_pos.le)
    cost_convex B :=
      SmoothClip.cost_convex d.p hr_pos (fun _ hx => (d.cost B).nonneg hx) (d.cost B).convex
    cost_continuous B := by
      unfold SmoothClip.cost SmoothClip.normalized
      have h1 : ContinuousOn (SmoothClip.clip d.p) (Set.Ici 0) :=
        (SmoothClip.contDiff_clip d.p).continuous.continuousOn
      have h2 : ContinuousOn (fun u => (d.cost B).circuit.cost u / r) (Nonneg d.J) :=
        (d.cost B).continuous.div_const r
      exact h1.comp h2 (fun u hu => div_nonneg ((d.cost B).nonneg hu) hr_pos.le)
    Lnum := 2 * d.p * d.degree
    Lden := 1
    Lden_pos := Nat.one_pos
    Lden_le := by
      change 1 ≤ (highSubU d) ^ 2
      have hU1 : 1 ≤ highSubU d := by
        unfold highSubU; have := highScaleMult_pos d; nlinarith
      nlinarith
    L_one_le := by
      have hp1 := x.2.exponent
      have hd1 : 1 ≤ d.degree := le_max_left 1 _
      nlinarith
    smooth := by
      have hL : ((2 * d.p * d.degree : ℕ) : ℝ) / ((1 : ℕ) : ℝ) =
          2 * ((d.p * d.degree : ℕ) : ℝ) := by
        push_cast; ring
      refine ⟨?_, fun B => ?_⟩
      · rw [hL]
        have hp1 : (1 : ℝ) ≤ d.p := by exact_mod_cast x.2.exponent
        have hd1 : (1 : ℝ) ≤ d.degree := by exact_mod_cast (le_max_left 1 _ : 1 ≤ d.degree)
        push_cast; nlinarith
      · have hcurv := circuit_smoothClip_curvature (d.cost B).circuit (d.cost B).safe
          (d.cost B).convex x.2.exponent hr_pos
          (Finset.le_sup (f := fun B => (d.cost B).circuit.formalDegree) (Finset.mem_univ B) |>.trans
            (le_max_right 1 _))
          (le_max_left 1 _)
        rw [hL]
        exact hcurv
    start_cost := by
      have hobj : BlockInstance.objective
          ((highSubNet d).problem (highSubNet_valid x)
            ⟨d.group, hS.onto, fun e => ((M * d.coeff e : ℕ) : ℝ) / ((highSubNet d).U : ℝ),
             fun e => div_pos (by exact_mod_cast Nat.mul_pos hM_pos (hS.coeff_pos e))
               (highSubNet_valid x).U_pos, d.block⟩
            (fun B => SmoothClip.cost (d.cost B).circuit.cost d.p r)
            (fun B u v huv => by unfold SmoothClip.cost SmoothClip.normalized; rw [(d.cost B).local_cost huv])
            (fun B u hu => SmoothClip.nonneg d.p (div_nonneg ((d.cost B).nonneg hu) hr_pos.le))
            (fun B => SmoothClip.cost_convex d.p hr_pos (fun _ hx => (d.cost B).nonneg hx) (d.cost B).convex)
            (fun B => by
              unfold SmoothClip.cost SmoothClip.normalized
              exact ((SmoothClip.contDiff_clip d.p).continuous.continuousOn).comp
                ((d.cost B).continuous.div_const r)
                (fun u hu => div_nonneg ((d.cost B).nonneg hu) hr_pos.le)))
          (highSubNet d).startFlow =
          SmoothClip.total d.p r (d.values d.startFlow) := by
        unfold BlockInstance.objective SmoothClip.total BlockInstance.load
        refine Finset.sum_congr rfl fun B _ => ?_
        have hfl : (highSubNet d).startFlow = d.startFlow := highSubNet_startFlow d hU_pos
        have hl : (fun j : Fin d.J => ∑ e with d.group e = j,
            ((M * d.coeff e : ℕ) : ℝ) / (highSubU d : ℝ) *
              ((highSubNet d).startFlow e - (highSubNet d).val ((highSubNet d).lower e))) =
            d.load d.startFlow := by
          rw [hfl]; exact hload_eq d.startFlow
        change SmoothClip.cost (d.cost B).circuit.cost d.p r
            (fun j : Fin d.J => ∑ e with d.group e = j,
              ((M * d.coeff e : ℕ) : ℝ) / (highSubU d : ℝ) *
                ((highSubNet d).startFlow e - (highSubNet d).val ((highSubNet d).lower e))) =
          SmoothClip.clip d.p (d.values d.startFlow B / r)
        rw [hl]
        rfl
      rw [hobj]
      exact high_start_total_le x hr
    family := clippedFamily P d.p r
    view :=
      { count := rfl
        member B := member d.block B
        injective B := ((members d.block B).orderEmbOfFin rfl).injective
        covers B j := by
          change d.block j = B ↔ ∃ k, member d.block B k = j
          have hrange : Set.range (member d.block B) = (members d.block B : Set (Fin d.J)) := by
            unfold member; exact Finset.range_orderEmbOfFin (members d.block B) rfl
          constructor
          · intro hj
            have hmem : j ∈ (members d.block B : Set (Fin d.J)) :=
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
            rwa [← hrange] at hmem
          · rintro ⟨k, rfl⟩
            have hmem := Finset.orderEmbOfFin_mem (members d.block B) rfl k
            simp only [members, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem
        cost B z := by
          let B' : Fin d.K := B
          let z' : Fin d.J → ℝ := z
          change SmoothClip.clip d.p ((d.cost B').circuit.cost z' / r) =
            SmoothClip.clip d.p ((ascLocalCircuit d.block B' (d.cost B')).cost (fun k => z' (member d.block B' k)) / r)
          rw [ascLocalCircuit_cost] }
    view_asc B := rfl
    store := (sC, (d.p, r_num, r_den))
    κ := 65536 * (P.Q : ℝ) ^ 5 * (d.p : ℝ) ^ 2
    W₀ := max (2 * Nat.clog 2 (d.U + 1) + 1) W_ext
    Tbase := d.size + blockArity d.block + Nat.clog 2 (d.p + 1) + 1
    queryWork := clipWork A_clip d.size (blockArity d.block) P.Q d.p
    queryExp := clipExponent P.Q d.p }

theorem highSubCore_toParsed (x : HighInput) (r_num r_den : ℕ)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (W_ext A_clip : ℕ) :
    (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).toParsed (ParsedHigh.ofHighData x.1).subR =
      (ParsedHigh.ofHighData x.1).toSubCore := by
  have hM : 1 ≤ 64 * highScaleMult x.1 := by have := highScaleMult_pos x.1; omega
  have hmul_toNat : ∀ (k : ℕ) (z : ℤ), ((k : ℤ) * z).toNat = k * z.toNat := by
    intro k z
    cases z with
    | ofNat n =>
      change ((k : ℤ) * (n : ℤ)).toNat = k * n
      rw [← Int.natCast_mul, Int.toNat_natCast]
    | negSucc n =>
      have hle : (k : ℤ) * Int.negSucc n ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (Int.negSucc_le_zero n)
      rw [Int.toNat_of_nonpos hle]
      simp
  have hmul_neg_toNat : ∀ (k : ℕ) (z : ℤ), (-((k : ℤ) * z)).toNat = k * (-z).toNat := by
    intro k z
    rw [← mul_neg]
    exact hmul_toNat k (-z)
  have h64cast : (64 : ℤ) * (highScaleMult x.1 : ℤ) = ((64 * highScaleMult x.1 : ℕ) : ℤ) := by
    push_cast; rfl
  unfold CoreInstance.toParsed ParsedHigh.toSubCore highSubCore
  dsimp only [CoreInstance.arity]
  have hsubU : (ParsedHigh.ofHighData x.1).subU = highSubU x.1 := ParsedHigh.subU_ofHighData x.1
  have hsubEps : (ParsedHigh.ofHighData x.1).subEps = highSubEps x.1 := ParsedHigh.subEps_ofHighData x.1
  have hsubDelta : (ParsedHigh.ofHighData x.1).subDelta = highSubDelta x.1 := ParsedHigh.subDelta_ofHighData x.1
  have hsubMult : (ParsedHigh.ofHighData x.1).subMult = 64 * highScaleMult x.1 := by
    unfold ParsedHigh.subMult; rw [ParsedHigh.scaleMult_ofHighData]
  have hed : (List.range (ParsedHigh.ofHighData x.1).edges.length).map
      (fun i => ParsedHigh.scaleEdge (ParsedHigh.ofHighData x.1).subMult
        ((ParsedHigh.ofHighData x.1).edges.getD i default)) =
      List.ofFn fun e : Fin x.1.m =>
        (((x.1.tail e).val, (x.1.head e).val),
         ((((64 * highScaleMult x.1 : ℤ) * x.1.lower e).toNat,
           (-((64 * highScaleMult x.1 : ℤ) * x.1.lower e)).toNat),
          (((64 * highScaleMult x.1 : ℤ) * x.1.upper e).toNat,
           (-((64 * highScaleMult x.1 : ℤ) * x.1.upper e)).toNat),
          (((64 * highScaleMult x.1 : ℤ) * x.1.start e).toNat,
           (-((64 * highScaleMult x.1 : ℤ) * x.1.start e)).toNat)),
         (x.1.group e).val, 64 * highScaleMult x.1 * x.1.coeff e) := by
    apply List.ext_getElem
    · simp [ParsedHigh.ofHighData, ParsedHigh.edges]
    · intro i hi hj
      simp only [List.length_map, List.length_range, ParsedHigh.ofHighData, ParsedHigh.edges,
        List.length_ofFn] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        ParsedHigh.scaleEdge, ParsedHigh.scaleParts, hsubMult]
      have hget : (ParsedHigh.ofHighData x.1).edges.getD i default =
          (((x.1.tail ⟨i, hi⟩).val, (x.1.head ⟨i, hi⟩).val),
           (((x.1.lower ⟨i, hi⟩).toNat, (-x.1.lower ⟨i, hi⟩).toNat),
            ((x.1.upper ⟨i, hi⟩).toNat, (-x.1.upper ⟨i, hi⟩).toNat),
            ((x.1.start ⟨i, hi⟩).toNat, (-x.1.start ⟨i, hi⟩).toNat)),
           (x.1.group ⟨i, hi⟩).val, x.1.coeff ⟨i, hi⟩) := by
        simp [ParsedHigh.ofHighData, ParsedHigh.edges, List.getD_eq_getElem?_getD, hi]
      rw [hget]
      simp only [h64cast, hmul_toNat, hmul_neg_toNat]
  have hdem : (List.range (ParsedHigh.ofHighData x.1).demands.length).map
      (fun i => ParsedHigh.scaleParts (ParsedHigh.ofHighData x.1).subMult
        ((ParsedHigh.ofHighData x.1).demands.getD i default)) =
      List.ofFn fun v : Fin x.1.n =>
        (((64 * highScaleMult x.1 : ℤ) * x.1.demand v).toNat,
         (-((64 * highScaleMult x.1 : ℤ) * x.1.demand v)).toNat) := by
    apply List.ext_getElem
    · simp [ParsedHigh.ofHighData, ParsedHigh.demands]
    · intro i hi hj
      simp only [List.length_map, List.length_range, ParsedHigh.ofHighData, ParsedHigh.demands,
        List.length_ofFn] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        ParsedHigh.scaleParts, hsubMult]
      have hget : (ParsedHigh.ofHighData x.1).demands.getD i default =
          ((x.1.demand ⟨i, hi⟩).toNat, (-x.1.demand ⟨i, hi⟩).toNat) := by
        simp [ParsedHigh.ofHighData, ParsedHigh.demands, List.getD_eq_getElem?_getD, hi]
      rw [hget]
      simp only [h64cast, hmul_toNat, hmul_neg_toNat]
  rw [hed, hdem, hsubU, hsubEps, hsubDelta]
  rfl

theorem highSubCore_dims (x : HighInput) (r_num r_den : ℕ)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (W_ext A_clip : ℕ) :
    let ci := highSubCore x r_num r_den hrn hrd hr W_ext A_clip
    let Rsub := (ParsedHigh.ofHighData x.1).subR
    2 ≤ Rsub ∧
    ci.net.n + ci.net.m + ci.K + 2 * ci.net.U ≤ Rsub ∧
    ci.L ≤ (Rsub : ℝ) := by
  dsimp only [highSubCore, CoreInstance.L, ParsedHigh.subR, ParsedHigh.subLnum, highSubNet]
  rw [ParsedHigh.subU_ofHighData]
  dsimp only [ParsedHigh.ofHighData, ParsedHigh.n, ParsedHigh.m, ParsedHigh.K, ParsedHigh.p,
    ParsedHigh.deg, ParsedHigh.sMax]
  refine ⟨by omega, by omega, ?_⟩
  simp only [Nat.cast_one, div_one]
  exact_mod_cast (show 2 * x.1.p * x.1.degree ≤
    4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 + 2 * x.1.p * x.1.degree + 2 * x.1.size by omega)

theorem highSubCore_objective_eq (x : HighInput) (r_num r_den : ℕ)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (W_ext A_clip : ℕ) (f : Fin x.1.m → ℝ) :
    (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).inst.objective f =
      SmoothClip.total x.1.p ((r_num : ℝ) / r_den) (x.1.values f) := by
  have hM : (highScaleMult x.1 : ℝ) ≠ 0 := by
    have := highScaleMult_pos x.1; positivity
  unfold CoreInstance.inst BlockInstance.objective SmoothClip.total BlockInstance.load
  refine Finset.sum_congr rfl fun B _ => ?_
  change SmoothClip.cost (x.1.cost B).circuit.cost x.1.p ((r_num : ℝ) / r_den)
    (fun j => ∑ e with x.1.group e = j,
      ((64 * highScaleMult x.1 * x.1.coeff e : ℕ) : ℝ) / (highSubU x.1 : ℝ) *
        (f e - (highSubNet x.1).val ((highSubNet x.1).lower e))) = _
  have hload : (fun j => ∑ e with x.1.group e = j,
      ((64 * highScaleMult x.1 * x.1.coeff e : ℕ) : ℝ) / (highSubU x.1 : ℝ) *
        (f e - (highSubNet x.1).val ((highSubNet x.1).lower e))) = x.1.load f := by
    funext j; unfold CircData.load
    refine Finset.sum_congr rfl fun e _ => ?_
    have hUpos : 0 < x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
    change ((64 * highScaleMult x.1 * x.1.coeff e : ℕ) : ℝ) / (highSubU x.1 : ℝ) *
        (f e - (highSubNet x.1).val ((64 * highScaleMult x.1 : ℤ) * x.1.lower e)) = _
    rw [highSubNet_val_mul x.1 hUpos]
    unfold highSubU
    push_cast
    field_simp [hM]
  rw [hload]; rfl

theorem highSubCore_acceptsDual_to_approxGood (x : HighInput) (r_num r_den : ℕ)
    (hrn : 0 < r_num) (hrd : 0 < r_den)
    (hr : (x.1.lo : ℝ) / (2 * (x.1.U : ℝ)) ≤ (r_num : ℝ) / r_den)
    (W_ext A_clip : ℕ) (y : Output)
    (hacc : AcceptsDual (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).inst
      (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).net.ε
      (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).net.δ y) :
    ApproxGood x ((r_num : ℝ) / r_den) (interiorFlow x.1 (y.flow (m := x.1.m))) := by
  have hUpos : 0 < x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hcmp := acceptsCompare_of_acceptsDual _ y hacc
  obtain ⟨_, _, hfeas_sub, hopt⟩ := hcmp
  have hfeas : x.1.toNetData.Feasible (y.flow (m := x.1.m)) :=
    (highSubNet_feasible_iff x.1 hUpos _).mp hfeas_sub
  have hint := interiorize_good x hr hfeas
  have heps : (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).net.ε = x.1.ε / 2 := by
    unfold highSubCore NetData.ε highSubNet
    exact highSubEps_div x.1 hUpos
  have hdel : (highSubCore x r_num r_den hrn hrd hr W_ext A_clip).net.δ = x.1.ε / 64 := by
    unfold highSubCore NetData.δ highSubNet
    exact highSubDelta_div x.1 hUpos
  refine ⟨hint.1, fun g hg => ?_⟩
  have hopt_g := hopt g ((highSubNet_feasible_iff x.1 hUpos g).mpr hg)
  dsimp only at hopt_g
  rw [highSubCore_objective_eq, highSubCore_objective_eq, heps, hdel] at hopt_g
  have hint_le : SmoothClip.total x.1.p ((r_num : ℝ) / r_den) (x.1.values (interiorFlow x.1 (y.flow (m := x.1.m)))) ≤
      SmoothClip.total x.1.p ((r_num : ℝ) / r_den) (x.1.values (y.flow (m := x.1.m))) + x.1.ε / 64 := hint.2.2
  have hopt_g' : SmoothClip.total x.1.p ((r_num : ℝ) / r_den) (x.1.values (y.flow (m := x.1.m))) ≤
      (1 + x.1.ε / 2) * SmoothClip.total x.1.p ((r_num : ℝ) / r_den) (x.1.values g) + x.1.ε / 64 := hopt_g
  linarith only [hint_le, hopt_g']

/-! ## 4. Polynomial scale, size, and `inputMetric` domination for `HighInput` -/

theorem highData_R_bounds (x : HighInput) :
    2 ≤ x.1.R ∧
    x.1.n + x.1.m + x.1.K + x.1.U + x.1.size ≤ x.1.R ∧
    x.1.p ≤ x.1.R ∧ x.1.degree ≤ x.1.R ∧
    x.1.p * x.1.degree ≤ x.1.R ∧
    x.1.J ≤ x.1.m := by
  have hR : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hd1 : 1 ≤ x.1.degree := le_max_left 1 _
  have hJm : x.1.J ≤ x.1.m := by
    have hcard := Fintype.card_le_of_surjective x.1.group x.2.shape.onto
    simpa using hcard
  have hp_le : x.1.p ≤ x.1.p * x.1.degree := Nat.le_mul_of_pos_right _ hd1
  have hd_le : x.1.degree ≤ x.1.p * x.1.degree := Nat.le_mul_of_pos_left _ hp1
  omega

theorem highSubR_le (x : HighInput) :
    (ParsedHigh.ofHighData x.1).subR ≤ (x.1.R + 2) ^ 12 := by
  obtain ⟨_, hdims, hpR, _, hpdR, _⟩ := highData_R_bounds x
  have hR4 : 4 ≤ x.1.R := by
    have : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
    omega
  set B := x.1.R + 2 with hBdef
  have hB6 : 6 ≤ B := by omega
  have hK : x.1.K ≤ B := by omega
  have hp : x.1.p ≤ B := by omega
  have hU : x.1.U ≤ B := by omega
  have hU2 : x.1.U ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hU 2
  have hp2 : x.1.p ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hp 2
  have hM : highScaleMult x.1 ≤ 8 * B ^ 7 := by
    unfold highScaleMult
    have ht1 : x.1.p * (2 * x.1.U ^ 2) ≤ 2 * B ^ 3 := by
      calc x.1.p * (2 * x.1.U ^ 2) ≤ B * (2 * B ^ 2) :=
            Nat.mul_le_mul hp (Nat.mul_le_mul_left 2 hU2)
        _ = 2 * B ^ 3 := by ring
    have ht2 : x.1.p ^ 2 * (2 * x.1.U ^ 2) ^ 2 ≤ 4 * B ^ 6 := by
      calc x.1.p ^ 2 * (2 * x.1.U ^ 2) ^ 2
          = 4 * x.1.p ^ 2 * (x.1.U ^ 2) ^ 2 := by ring
        _ ≤ 4 * B ^ 2 * (B ^ 2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hp2) (Nat.pow_le_pow_left hU2 2)
        _ = 4 * B ^ 6 := by ring
    have hB1 : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hB3 : B ^ 3 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hsum : 1 + x.1.p * (2 * x.1.U ^ 2) + x.1.p ^ 2 * (2 * x.1.U ^ 2) ^ 2 ≤ 7 * B ^ 6 := by
      omega
    have hmul : x.1.K * (1 + x.1.p * (2 * x.1.U ^ 2) + x.1.p ^ 2 * (2 * x.1.U ^ 2) ^ 2) ≤ 7 * B ^ 7 := by
      calc x.1.K * _ ≤ B * (7 * B ^ 6) := Nat.mul_le_mul hK hsum
        _ = 7 * B ^ 7 := by ring
    have hB7 : 1 ≤ B ^ 7 := Nat.one_le_pow _ _ (by omega)
    omega
  have hsubU : highSubU x.1 ≤ 512 * B ^ 8 := by
    unfold highSubU
    calc 64 * highScaleMult x.1 * x.1.U
        ≤ 64 * (8 * B ^ 7) * B := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hM) hU
      _ = 512 * B ^ 8 := by ring
  change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * (ParsedHigh.ofHighData x.1).subU +
    2 * x.1.p * x.1.degree + 2 * x.1.size ≤ B ^ 12
  rw [ParsedHigh.subU_ofHighData]
  have hB2_ge : 36 ≤ B ^ 2 := by nlinarith only [hB6]
  have hB4_ge : 1296 ≤ B ^ 4 := by
    have : B ^ 4 = B ^ 2 * B ^ 2 := by ring
    rw [this]; nlinarith only [hB2_ge]
  have hpd2 : 2 * x.1.p * x.1.degree = 2 * (x.1.p * x.1.degree) := by ring
  have hrest : 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * x.1.p * x.1.degree + 2 * x.1.size ≤ 6 * B := by omega
  have hB_le8 : B ≤ B ^ 8 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ B) (by decide : 1 ≤ 8)
  have htot : 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size ≤ 1030 * B ^ 8 := by
    omega
  calc 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size
      ≤ 1030 * B ^ 8 := htot
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ 12 := by ring

theorem highInput_size_pos (x : HighInput) : 1 ≤ PublicInput.size x := by
  change 1 ≤ solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
    (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1) x.1.powerDegree x.1.U x.1.eps
  unfold solverSize HighData.powerDegree
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hd1 : 1 ≤ x.1.degree := le_max_left 1 _
  have hpd1 : 1 ≤ x.1.p * x.1.degree := Nat.mul_pos hp1 hd1
  exact Nat.mul_pos (Nat.mul_pos (by omega) hpd1) (by omega)

theorem highInput_size_ge_dims (x : HighInput) :
    x.1.n + x.1.m + x.1.J + x.1.K * (x.1.size + 1) + x.1.p * x.1.degree ≤ 4 * PublicInput.size x := by
  change _ ≤ 4 * solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
    (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1) x.1.powerDegree x.1.U x.1.eps
  unfold solverSize HighData.powerDegree
  have hp1 : 1 ≤ x.1.p := x.2.exponent
  have hd1 : 1 ≤ x.1.degree := le_max_left 1 _
  have hpd1 : 1 ≤ x.1.p * x.1.degree := Nat.mul_pos hp1 hd1
  have hk1 : 1 ≤ blockArity x.1.block := le_max_left 1 _
  have hJm : x.1.J ≤ x.1.m := (highData_R_bounds x).2.2.2.2.2
  set S1 := x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
    ((blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
    x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1
  have hS1_ge : x.1.n + x.1.m + x.1.K * (x.1.size + 1) + 1 ≤ S1 := by
    have hm1 : x.1.m ≤ x.1.m * (blockArity x.1.block) ^ 2 *
        ((blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) := by
      have hk2 : 1 ≤ (blockArity x.1.block) ^ 2 := by nlinarith
      have hpos : 1 ≤ (blockArity x.1.block) ^ 2 *
          ((blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) := by
        nlinarith
      calc x.1.m = x.1.m * 1 := (Nat.mul_one _).symm
        _ ≤ x.1.m * _ := Nat.mul_le_mul_left _ hpos
        _ = _ := by ring
    have hK1 : x.1.K * (x.1.size + 1) ≤
        x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [S1]; omega
  have hS1_le : S1 * (x.1.p * x.1.degree) ≤ S1 * (x.1.p * x.1.degree) * (Nat.sqrt (x.1.U / x.1.eps) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpd_le : x.1.p * x.1.degree ≤ S1 * (x.1.p * x.1.degree) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hS1_le2 : S1 ≤ S1 * (x.1.p * x.1.degree) :=
    Nat.le_mul_of_pos_right _ hpd1
  omega

theorem highInput_size_le_R (x : HighInput) :
    PublicInput.size x ≤ (PublicInput.R x + 2) ^ 8 := by
  obtain ⟨_, hdims, hpR, _, hpdR, hJm⟩ := highData_R_bounds x
  have hReq : PublicInput.R x = x.1.R := rfl
  have hR4 : 4 ≤ x.1.R := by
    have : x.1.R = 2 * max (2 + x.1.n + x.1.m + x.1.K + x.1.U + x.1.size) (x.1.p * x.1.degree) := rfl
    omega
  rw [hReq]
  set B := x.1.R + 2
  have hB6 : 6 ≤ B := by omega
  have hk_le : blockArity x.1.block ≤ B := by
    unfold blockArity
    refine max_le (by omega) ?_
    rw [Finset.sup_le_iff]
    intro blk _
    calc (members x.1.block blk).card ≤ (Finset.univ : Finset (Fin x.1.J)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = x.1.J := by simp
      _ ≤ B := by omega
  have hlogp : Nat.clog 2 x.1.p ≤ B := by
    have h1 : Nat.clog 2 x.1.p ≤ x.1.p :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self.le)
    omega
  have hT_le : x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1 ≤ 4 * B := by omega
  have hk2_le : (blockArity x.1.block) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hk_le 2
  have hsq : Nat.sqrt (x.1.U / x.1.eps) + 1 ≤ B := by
    have h1 : Nat.sqrt (x.1.U / x.1.eps) ≤ x.1.U / x.1.eps := Nat.sqrt_le_self _
    have h2 : x.1.U / x.1.eps ≤ x.1.U := Nat.div_le_self _ _
    omega
  change solverSize x.1.n x.1.m x.1.K (blockArity x.1.block)
    (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1) x.1.powerDegree x.1.U x.1.eps ≤ B ^ 8
  unfold solverSize HighData.powerDegree
  have hpdB : x.1.p * x.1.degree ≤ B := by omega
  have hB3_ge : 216 ≤ B ^ 3 := by
    have : B ^ 3 = B * B * B := by ring
    rw [this]; nlinarith only [hB6]
  have hS1_tight : x.1.n + x.1.m * (blockArity x.1.block) ^ 2 *
      ((blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) +
      x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) + 1 ≤ B ^ 6 := by
    have hB2_ge : 36 ≤ B ^ 2 := by nlinarith only [hB6]
    have hB1 : 1 ≤ B := by omega
    have hB2 : B ≤ B ^ 2 := by nlinarith
    have h1 : x.1.m * (blockArity x.1.block) ^ 2 *
        ((blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) ≤
        5 * B ^ 5 := by
      have hm : x.1.m ≤ B := by omega
      have hsum : (blockArity x.1.block) ^ 2 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1) ≤
          5 * B ^ 2 := by omega
      calc x.1.m * (blockArity x.1.block) ^ 2 * _
          ≤ B * B ^ 2 * (5 * B ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul hm hk2_le) hsum
        _ = 5 * B ^ 5 := by ring
    have h2 : x.1.K * (1 + (x.1.size + blockArity x.1.block + Nat.clog 2 x.1.p + 1)) ≤ 5 * B ^ 2 := by
      have hK : x.1.K ≤ B := by omega
      calc x.1.K * _ ≤ B * (5 * B) := Nat.mul_le_mul hK (by omega)
        _ = 5 * B ^ 2 := by ring
    have h3 : 5 * B ^ 2 + x.1.n + 1 ≤ B ^ 5 := by
      have hB5 : B ^ 5 = B ^ 2 * B ^ 3 := by ring
      have hnB : x.1.n + 1 ≤ B ^ 2 := by omega
      rw [hB5]; nlinarith only [hB3_ge, hnB]
    have h6 : 6 * B ^ 5 ≤ B ^ 6 := by
      have : B ^ 6 = B * B ^ 5 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ hB6
    omega
  calc _ ≤ B ^ 6 * B * B := Nat.mul_le_mul (Nat.mul_le_mul hS1_tight hpdB) hsq
    _ = B ^ 8 := by ring

private theorem encode_list_nat_length (xs : List ℕ) :
    (Formalgo.Code.encode (Value := ℕ) xs).length = xs.length + 1 := by
  change (Formalgo.Code.encode (Value := ℕ) xs.length ++
    xs.flatMap (Formalgo.Code.encode (Value := ℕ))).length = xs.length + 1
  simp only [List.length_append, List.length_flatMap]
  have h1 : (Formalgo.Code.encode (Value := ℕ) xs.length).length = 1 := rfl
  have h2 : (xs.map fun a => (Formalgo.Code.encode (Value := ℕ) a).length).sum = xs.length := by
    have : (xs.map fun a => (Formalgo.Code.encode (Value := ℕ) a).length) =
        List.replicate xs.length 1 := by
      apply List.ext_getElem <;> simp [Formalgo.Code.encode]
    rw [this, List.sum_replicate, smul_eq_mul, mul_one]
  omega

private theorem encode_table_length (t : List (List ℕ)) :
    (Formalgo.Code.encode (Value := ℕ) t).length =
      1 + (t.map fun r => r.length + 1).sum := by
  change (Formalgo.Code.encode (Value := ℕ) t.length ++
    t.flatMap (Formalgo.Code.encode (Value := ℕ))).length = _
  simp only [List.length_append, List.length_flatMap, encode_list_nat_length]
  rfl

private theorem encode_tables_length (ss : List (List (List ℕ))) :
    (Formalgo.Code.encode (Value := ℕ) ss).length =
      1 + (ss.map fun t => 1 + (t.map fun r => r.length + 1).sum).sum := by
  change (Formalgo.Code.encode (Value := ℕ) ss.length ++
    ss.flatMap (Formalgo.Code.encode (Value := ℕ))).length = _
  simp only [List.length_append, List.length_flatMap, encode_table_length]
  rfl

private theorem gateRows_row_length (U : ℕ) {J n : ℕ} (dag : DAG J n) :
    ∀ r ∈ gateRows U dag, r.length = 3 := by
  induction dag with
  | empty => intro r hr; simp [gateRows] at hr
  | snoc d g ih =>
    intro r hr
    simp only [gateRows, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact ih r hr
    · cases g <;> rfl

theorem circuitRows_encode_length (U : ℕ) {J : ℕ} (c : Circuit J) :
    (Formalgo.Code.encode (Value := ℕ) (circuitRows U c)).length = 3 + 4 * c.size := by
  rw [encode_table_length]
  unfold circuitRows
  simp only [List.map_cons, List.sum_cons, List.length_singleton]
  have hsum : ((gateRows U c.dag).map fun r => r.length + 1).sum = 4 * c.size := by
    have hmap : ((gateRows U c.dag).map fun r => r.length + 1) =
        List.replicate c.size 4 := by
      apply List.ext_getElem
      · simp [gateRows_length]
      · intro i hi hj
        simp only [List.getElem_map, List.getElem_replicate]
        have hmem : (gateRows U c.dag)[i]'(by simpa using hi) ∈ gateRows U c.dag :=
          List.getElem_mem _
        rw [gateRows_row_length U c.dag _ hmem]
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  omega

theorem highInput_encode_length (x : HighInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      24 + 3 * x.1.n + 12 * x.1.m + 2 * x.1.J + 3 * x.1.K + 4 * x.1.K * x.1.size := by
  change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
  rw [encode_tables_length]
  unfold HighData.sections CircData.sections NetData.sections
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append]
  have h1 : (List.map (fun r : List ℕ => r.length + 1) (List.ofFn x.1.edgeRow)).sum = 9 * x.1.m := by
    have hm : List.map (fun r : List ℕ => r.length + 1) (List.ofFn x.1.edgeRow) =
        List.replicate x.1.m 9 := by
      apply List.ext_getElem <;> simp [NetData.edgeRow, NetData.signed]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have h2 : (List.map (fun r : List ℕ => r.length + 1)
      (List.ofFn fun v : Fin x.1.n => NetData.signed (x.1.demand v))).sum = 3 * x.1.n := by
    have hm : List.map (fun r : List ℕ => r.length + 1)
        (List.ofFn fun v : Fin x.1.n => NetData.signed (x.1.demand v)) =
        List.replicate x.1.n 3 := by
      apply List.ext_getElem <;> simp [NetData.signed]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have h3 : (List.map (fun r : List ℕ => r.length + 1)
      (List.ofFn fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e])).sum = 3 * x.1.m := by
    have hm : List.map (fun r : List ℕ => r.length + 1)
        (List.ofFn fun e : Fin x.1.m => [(x.1.group e).val, x.1.coeff e]) =
        List.replicate x.1.m 3 := by
      apply List.ext_getElem <;> simp
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have h4 : (List.map (fun r : List ℕ => r.length + 1)
      (List.ofFn fun j : Fin x.1.J => [(x.1.block j).val])).sum = 2 * x.1.J := by
    have hm : List.map (fun r : List ℕ => r.length + 1)
        (List.ofFn fun j : Fin x.1.J => [(x.1.block j).val]) =
        List.replicate x.1.J 2 := by
      apply List.ext_getElem <;> simp
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have h5 : (List.map (fun t : List (List ℕ) => 1 + (t.map fun r => r.length + 1).sum)
      (List.ofFn fun B : Fin x.1.K => circuitRows x.1.U (x.1.cost B).circuit)).sum ≤
      3 * x.1.K + 4 * x.1.K * x.1.size := by
    have hmap : List.map (fun t : List (List ℕ) => 1 + (t.map fun r => r.length + 1).sum)
        (List.ofFn fun B : Fin x.1.K => circuitRows x.1.U (x.1.cost B).circuit) =
        List.ofFn fun B : Fin x.1.K => 3 + 4 * (x.1.cost B).circuit.size := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp only [List.getElem_map, List.getElem_ofFn]
        have := circuitRows_encode_length x.1.U (x.1.cost ⟨i, by simpa using hi⟩).circuit
        rw [encode_table_length] at this
        exact this
    rw [hmap]
    calc (List.ofFn fun B : Fin x.1.K => 3 + 4 * (x.1.cost B).circuit.size).sum
        ≤ (List.ofFn fun _ : Fin x.1.K => 3 + 4 * x.1.size).sum := by
          rw [List.sum_ofFn, List.sum_ofFn]
          refine Finset.sum_le_sum fun B _ => ?_
          have hle : (x.1.cost B).circuit.size ≤ x.1.size :=
            Finset.le_sup (f := fun B => (x.1.cost B).circuit.size) (Finset.mem_univ B)
          omega
      _ = 3 * x.1.K + 4 * x.1.K * x.1.size := by
          rw [List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  simp only [List.map_nil, List.sum_nil, List.length_cons, List.length_nil] at h1 h2 h3 h4 ⊢
  omega

theorem highInput_encode_length_le_size (x : HighInput) :
    (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length ≤
      80 * PublicInput.size x := by
  have h1 := highInput_encode_length x
  have h2 := highInput_size_ge_dims x
  have h3 := highInput_size_pos x
  have hK : 3 * x.1.K + 4 * x.1.K * x.1.size ≤ 4 * (x.1.K * (x.1.size + 1)) := by
    have : 4 * (x.1.K * (x.1.size + 1)) = 4 * x.1.K * x.1.size + 4 * x.1.K := by ring
    omega
  omega

theorem highInput_encode_fits (x : HighInput) :
    WordMetric.Fits (x.1.R ^ 2 + 16) (PublicInput.encode x) := by
  obtain ⟨hR2, hdims, hpR, _, _, hJm⟩ := highData_R_bounds x
  have hn := x.2.shape.net
  have hU_pos : 0 < x.1.U := le_trans hn.eps_pos hn.eps_le
  set M := x.1.R ^ 2 + 16
  have hRsq_ge : x.1.R ≤ x.1.R ^ 2 := Nat.le_self_pow (by decide) _
  have hR_le : x.1.R ≤ M := by omega
  have hU2_le : x.1.U ^ 2 ≤ M := by
    have : x.1.U ^ 2 ≤ x.1.R ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hfit_nat : ∀ a : ℕ, a ≤ M → WordMetric.Fits M a := fun _ ha => WordMetric.nat ha
  have hfit_row : ∀ r : List ℕ, r.length ≤ M → (∀ w ∈ r, w ≤ M) → WordMetric.Fits M r :=
    fun r hl hw => WordMetric.list hl (fun w hw' => hfit_nat w (hw w hw'))
  have hfit_signed : ∀ z : ℤ, z.natAbs ≤ x.1.U ^ 2 → WordMetric.Fits M (NetData.signed z) := by
    intro z hz
    apply hfit_row _ (by simp [NetData.signed]; omega)
    intro w hw
    simp only [NetData.signed, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega
  have hfit_gate : ∀ (B : Fin x.1.K) {k : ℕ} (g : Gate x.1.J k),
      k ≤ x.1.size →
      (∀ a ha, g = .constant a ha → ∃ j ≤ x.1.U ^ 2, a = (j : ℝ) / x.1.U) →
      WordMetric.Fits M (gateRow x.1.U g) := by
    intro B k g hk hg
    cases g with
    | input j =>
      apply hfit_row _ (by simp [gateRow]; omega)
      intro w hw; simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · omega
      · exact j.isLt.le.trans (by omega)
      · omega
    | constant a ha =>
      obtain ⟨j, hj, rfl⟩ := hg a ha rfl
      have hU' : (x.1.U : ℝ) ≠ 0 := by positivity
      have hfl : ⌊((j : ℝ) / x.1.U) * x.1.U⌋₊ = j := by
        rw [div_mul_cancel₀ _ hU', Nat.floor_natCast]
      apply hfit_row _ (by simp [gateRow]; omega)
      intro w hw; simp only [gateRow, hfl, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> omega
    | add i j =>
      apply hfit_row _ (by simp [gateRow]; omega)
      intro w hw; simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> [omega; exact i.isLt.le.trans (by omega); exact j.isLt.le.trans (by omega)]
    | mul i j =>
      apply hfit_row _ (by simp [gateRow]; omega)
      intro w hw; simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> [omega; exact i.isLt.le.trans (by omega); exact j.isLt.le.trans (by omega)]
    | div i j =>
      apply hfit_row _ (by simp [gateRow]; omega)
      intro w hw; simp only [gateRow, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> [omega; exact i.isLt.le.trans (by omega); exact j.isLt.le.trans (by omega)]
  have hfit_dag : ∀ (B : Fin x.1.K) {k : ℕ} (dag : DAG x.1.J k),
      k ≤ x.1.size → GridConstants x.1.U dag →
      ∀ r ∈ gateRows x.1.U dag, WordMetric.Fits M r := by
    intro B k dag hk hg
    induction dag with
    | empty => intro r hr; simp [gateRows] at hr
    | snoc d g ih =>
      intro r hr
      simp only [gateRows, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact ih (by omega) hg.1 r hr
      · exact hfit_gate B g (by omega) (by rintro a ha rfl; exact hg.2)
  change WordMetric.Fits M x.1.sections
  apply WordMetric.list
  · unfold HighData.sections CircData.sections NetData.sections
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    have hK_le : x.1.K ≤ x.1.R := by omega
    omega
  · intro t ht
    unfold HighData.sections CircData.sections NetData.sections at ht
    simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append, List.mem_ofFn, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | ⟨B, rfl⟩ | rfl
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp at hr; subst hr
      apply hfit_row _ (by simp; omega)
      intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        [omega; omega; omega; exact hn.eps_le.trans (by omega); exact hn.delta_le.trans (by omega)]
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
      apply hfit_row _ (by simp [NetData.edgeRow, NetData.signed]; omega)
      intro w hw; simp only [NetData.edgeRow, NetData.signed, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      have hlo : (x.1.lower e).natAbs ≤ x.1.U ^ 2 := hn.lower_small e
      have hup : (x.1.upper e).natAbs ≤ x.1.U ^ 2 := hn.upper_small e
      have hst : (x.1.start e).natAbs ≤ x.1.U ^ 2 := hn.start_small e
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (x.1.tail e).isLt.le.trans (by omega)
      · exact (x.1.head e).isLt.le.trans (by omega)
      · exact (show (x.1.lower e).toNat ≤ (x.1.lower e).natAbs by omega).trans (hlo.trans hU2_le)
      · exact (show (-x.1.lower e).toNat ≤ (x.1.lower e).natAbs by omega).trans (hlo.trans hU2_le)
      · exact (show (x.1.upper e).toNat ≤ (x.1.upper e).natAbs by omega).trans (hup.trans hU2_le)
      · exact (show (-x.1.upper e).toNat ≤ (x.1.upper e).natAbs by omega).trans (hup.trans hU2_le)
      · exact (show (x.1.start e).toNat ≤ (x.1.start e).natAbs by omega).trans (hst.trans hU2_le)
      · exact (show (-x.1.start e).toNat ≤ (x.1.start e).natAbs by omega).trans (hst.trans hU2_le)
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨v, rfl⟩ := hr
      exact hfit_signed (x.1.demand v) (hn.demand_small v)
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp at hr; subst hr
      apply hfit_row _ (by simp; omega)
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> omega
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨e, rfl⟩ := hr
      apply hfit_row _ (by simp; omega)
      intro w hw; simp at hw
      rcases hw with rfl | rfl
      · exact (x.1.group e).isLt.le.trans (by omega)
      · exact (x.2.shape.coeff_le e).trans hU2_le
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j, rfl⟩ := hr
      apply hfit_row _ (by simp; omega)
      intro w hw; simp at hw; subst hw
      exact (x.1.block j).isLt.le.trans (by omega)
    · have hsz : (x.1.cost B).circuit.size ≤ x.1.size :=
        Finset.le_sup (f := fun B => (x.1.cost B).circuit.size) (Finset.mem_univ B)
      apply WordMetric.list (by simp [circuitRows, gateRows_length]; omega)
      intro r hr; simp only [circuitRows, List.mem_cons] at hr
      rcases hr with rfl | hr
      · apply hfit_row _ (by simp; omega)
        intro w hw; simp at hw; subst hw
        exact (x.1.cost B).circuit.out.isLt.le.trans (by omega)
      · exact hfit_dag B (x.1.cost B).circuit.dag hsz (x.2.shape.constants B) r hr
    · apply WordMetric.list (by simp; omega)
      intro r hr; simp at hr; subst hr
      apply hfit_row _ (by simp; omega)
      intro w hw; simp at hw
      have hlo_le : x.1.lo ≤ x.1.hi := by
        have hbr := x.2.bracket
        have hU' : (0 : ℝ) < x.1.U := hn.U_pos
        have hle : (x.1.lo : ℝ) / x.1.U ≤ (x.1.hi : ℝ) / x.1.U := hbr.1.trans hbr.2
        have hle' : (x.1.lo : ℝ) ≤ (x.1.hi : ℝ) := by
          rwa [div_le_div_iff_of_pos_right hU'] at hle
        exact_mod_cast hle'
      rcases hw with rfl | rfl | rfl
      · omega
      · exact (hlo_le.trans x.2.hi_le).trans hU2_le
      · exact x.2.hi_le.trans hU2_le

theorem highInput_trial_metric_le (bits : Budget) :
    ∃ C : ℕ, ∀ t : Trial HighInput bits.eval,
      inputMetric t ≤ 2 ^ (C * logScale t.input) := by
  refine ⟨bits.factor + bits.degree + 32, fun t => ?_⟩
  set x := t.input
  set L := logScale x
  have hR_le : PublicInput.R x ≤ 2 ^ L := by
    dsimp only [L]; unfold logScale
    exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hR2 : 2 ≤ PublicInput.R x := (highData_R_bounds x).1
  have hL1 : 1 ≤ L := by dsimp only [L]; unfold logScale; omega
  have h2L : 2 ≤ 2 ^ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL1
  have hR2_le : PublicInput.R x + 2 ≤ 2 ^ (2 * L) := by
    have : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
    rw [this]; nlinarith only [hR_le, h2L]
  have hsize_le : PublicInput.size x ≤ 2 ^ (16 * L) := by
    calc PublicInput.size x ≤ (PublicInput.R x + 2) ^ 8 := highInput_size_le_R x
      _ ≤ (2 ^ (2 * L)) ^ 8 := Nat.pow_le_pow_left hR2_le 8
      _ = 2 ^ (16 * L) := by rw [← pow_mul]; ring_nf
  have hbits_le : bits.eval x ≤ 2 ^ ((bits.factor + bits.degree + 16) * L) := by
    unfold Budget.eval
    have hf : bits.factor ≤ 2 ^ (bits.factor * L) := by
      calc bits.factor ≤ 2 ^ bits.factor := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ (bits.factor * L) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL1)
    have hLd : L ^ bits.degree ≤ 2 ^ (bits.degree * L) := by
      have hL2 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
      calc L ^ bits.degree ≤ (2 ^ L) ^ bits.degree := Nat.pow_le_pow_left hL2 _
        _ = 2 ^ (bits.degree * L) := by rw [← pow_mul, Nat.mul_comm]
    calc bits.factor * PublicInput.size x * L ^ bits.degree
        ≤ 2 ^ (bits.factor * L) * 2 ^ (16 * L) * 2 ^ (bits.degree * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul hf hsize_le) hLd
      _ = 2 ^ ((bits.factor + bits.degree + 16) * L) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hC : 2 ^ ((bits.factor + bits.degree + 32) * L) =
      2 ^ (16 * L) * 2 ^ ((bits.factor + bits.degree + 16) * L) := by
    rw [← pow_add]; congr 1; ring
  have h16L : 2 ^ 16 ≤ 2 ^ (16 * L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp1 : 16 * L ≤ (bits.factor + bits.degree + 32) * L :=
    Nat.mul_le_mul_right L (by omega)
  have hexp2 : (bits.factor + bits.degree + 16) * L ≤ (bits.factor + bits.degree + 32) * L :=
    Nat.mul_le_mul_right L (by omega)
  apply WordMetric.metric_le
  · -- Fits
    change WordMetric.Fits (2 ^ ((bits.factor + bits.degree + 32) * L)) (Trial.data t)
    apply WordMetric.prod
    · intro w hw
      have h1 := highInput_encode_fits x w hw
      have hRsq : x.1.R ^ 2 + 16 ≤ 2 ^ (16 * L) := by
        have hsq : x.1.R ^ 2 ≤ 2 ^ (2 * L) := by
          calc x.1.R ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hR_le 2
            _ = 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm]
        have h216 : 2 ^ (2 * L) + 16 ≤ 2 ^ (16 * L) := by
          have h1' : 2 ^ (2 * L) ≤ 2 ^ (15 * L) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2' : 16 ≤ 2 ^ (15 * L) :=
            (by decide : 16 ≤ 2 ^ 15).trans (Nat.pow_le_pow_right (by decide) (by omega))
          have h3' : 2 ^ (15 * L) + 2 ^ (15 * L) ≤ 2 ^ (16 * L) := by
            have : 2 ^ (15 * L) + 2 ^ (15 * L) = 2 ^ (15 * L + 1) := by rw [pow_succ]; omega
            rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      exact h1.trans (hRsq.trans (Nat.pow_le_pow_right (by decide) hexp1))
    · apply WordMetric.list
      · simp only [List.length_map, List.length_ofFn]
        exact hbits_le.trans (Nat.pow_le_pow_right (by decide) hexp2)
      · intro w hw
        simp only [List.mem_map, List.mem_ofFn] at hw
        obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hw
        exact WordMetric.nat (by have := (t.bits i).isLt; have := Nat.one_le_two_pow (n := (bits.factor + bits.degree + 32) * L); omega)
  · -- Length
    change (Formalgo.Code.encode (Value := ℕ) (Trial.data t)).length ≤ _
    change (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x) ++
      Formalgo.Code.encode (Value := ℕ) ((List.ofFn t.bits).map Fin.val)).length ≤ _
    rw [List.length_append, encode_list_nat_length]
    simp only [List.length_map, List.length_ofFn]
    have hlen1 := highInput_encode_length_le_size x
    have hlen1' : 80 * PublicInput.size x ≤ 80 * 2 ^ (16 * L) := Nat.mul_le_mul_left 80 hsize_le
    have hpow_ge : 1 ≤ 2 ^ ((bits.factor + bits.degree + 16) * L) := Nat.one_le_two_pow
    have h2_16 : 2 ^ 16 = 65536 := by decide
    have hbits_t : bits.eval t.input ≤ 2 ^ ((bits.factor + bits.degree + 16) * L) := hbits_le
    have hprod_ge : 80 * 2 ^ (16 * L) + 2 ^ ((bits.factor + bits.degree + 16) * L) + 1 ≤
        2 ^ (16 * L) * 2 ^ ((bits.factor + bits.degree + 16) * L) := by
      have hpow2 : 2 ^ 16 ≤ 2 ^ ((bits.factor + bits.degree + 16) * L) :=
        Nat.pow_le_pow_right (by decide) (by
          have : 16 ≤ (bits.factor + bits.degree + 16) * L :=
            (by omega : 16 ≤ bits.factor + bits.degree + 16).trans (Nat.le_mul_of_pos_right _ hL1)
          exact this)
      nlinarith only [h16L, hpow2, h2_16]
    rw [hC]
    omega

end BlockFlow.Word.Applications.High
