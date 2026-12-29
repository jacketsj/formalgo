import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolveMMWUMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOraclePrepRegion
import BlockFlow.Word.Setup.Matrix
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchLoops

set_option linter.all false

/-!
# Compiled Word-RAM Single-`σ` MMWU Feasibility Loop (`SpectralSolveMMWU.lean`)

Provides the modular compiled `VerifiedRegion`s implementing one MMWU feasibility check at a
fixed threshold `σ_j = σNum / σDen`, parameterized over any compiled `skReg` and `qolReg`:
1. `mmwuSliceBitsRegion`: `O(len + 1)` offset bit-slice extractor.
2. `emitSketchStreamRegion`: `O((t + 1)(n + m) + 1)` bit-exact `SketchInstance` stream emitter.
3. `sketchOutToQolRegion`: `O(n · k + n + m + log R + 1)` unconditional integer re-centering
   and `Nat.sqrt` normalization producing a `QOLQuery.Valid` flat query on EVERY tape.
4. `snapHistRegion`: `O(n + m + 1)` clamped downward snapping into preallocated `(xHist, dHist)`.
5. `mmwuCheckRegion`: compiled `Countdown` over `T_mmwu` rounds returning `MMWUOut`, with
   exact unconditional cost bound, polynomial `inputMetric` / `k` bounds, and adaptive
   conditional risk bound `≤ 2 * T_mmwu / d.R ^ a_sub`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Applications.Multi
open BlockFlow.Word.DirectedSpectral
open BlockFlow.Word.Setup.Matrix
open scoped Matrix

/-! ## 1. Flat Data Types & Common List Helpers -/

/-- Read-only flat graph arrays `((tail, head), (piNum, cVNum, cENum))`. -/
abbrev MMWUGraph := (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)

/-- Precomputed scalar parameters for one MMWU check:
`(((n, m, U, Dπ), (σN, σD, εD, Dζ)), ((κN, κD, Dhist, Tmmwu), (kCap, skSlLen, qolSlLen, witCap)))`.
Note: `xCap = Dhist * ((n + m) * U)` is computed inline from `(n, m, U, Dhist)` in `O(1)`. -/
abbrev MMWUScalars :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))

/-- Complete read-only MMWU parameter bundle `(scalars, graph)`. -/
abbrev MMWUParams := MMWUScalars × MMWUGraph

/-- Rational embedding witness `((witK, witDen), witPairs)`. -/
abbrev MMWUWit := (ℕ × ℕ) × List (ℕ × ℕ)

/-- Result of a single-`σ` MMWU check: `((flag, outcome), wit)`.
- `flag = 0`: failure.
- `flag = 1, outcome = 1`: feasible witness `wit`.
- `flag = 1, outcome = 2`: infeasible (all `T_mmwu` rounds returned Outcome 1). -/
abbrev MMWUOut := (ℕ × ℕ) × MMWUWit

private theorem sizeOK_pairList' {M : ℕ} {xs : List (ℕ × ℕ)}
    (hlen : xs.length < M) (h2len : 2 * xs.length < M)
    (hmem : ∀ p ∈ xs, p.1 < M ∧ p.2 < M) : SizeOK M xs := by
  have hrows_len : (rows xs).2.length = 2 * xs.length := by
    have h := length_payload (A := ℕ × ℕ) xs
    simpa [Layout.width] using h
  refine ⟨?_, ?_⟩
  · intro v hv
    change v ∈ [xs.length, (rows xs).2.length] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hlen
    · rw [hrows_len]; exact h2len
  · intro a ha v hv
    change a ∈ [(rows xs).2.toArray] at ha
    have ha_eq := List.mem_singleton.mp ha
    subst a
    have hv' : v ∈ (rows xs).2 := by simpa using hv
    change v ∈ xs.flatMap words at hv'
    rw [List.mem_flatMap] at hv'
    obtain ⟨p, hp, hvp⟩ := hv'
    change v ∈ [p.1, p.2] at hvp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with rfl | rfl
    · exact (hmem p hp).1
    · exact (hmem p hp).2

private theorem sizeOK_getD_pair_lt {B : ℕ} {xs : List (ℕ × ℕ)} (h : SizeOK B xs)
    (hpos : 0 < B) (i : ℕ) : (xs.getD i (0, 0)).1 < B ∧ (xs.getD i (0, 0)).2 < B := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : xs[i] ∈ xs := List.getElem_mem hi
    have h1 : (xs[i]).1 ∈ (rows xs).2 := by
      change (xs[i]).1 ∈ xs.flatMap words
      exact List.mem_flatMap.mpr ⟨xs[i], hmem, by change (xs[i]).1 ∈ [(xs[i]).1, (xs[i]).2]; simp⟩
    have h2 : (xs[i]).2 ∈ (rows xs).2 := by
      change (xs[i]).2 ∈ xs.flatMap words
      exact List.mem_flatMap.mpr ⟨xs[i], hmem, by change (xs[i]).2 ∈ [(xs[i]).1, (xs[i]).2]; simp⟩
    have hmemA : (rows xs).2.toArray ∈ [(rows xs).2.toArray] := by simp
    exact ⟨h.2 (rows xs).2.toArray hmemA _ (by simpa using h1),
           h.2 (rows xs).2.toArray hmemA _ (by simpa using h2)⟩
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨hpos, hpos⟩

private theorem concatNat_eq_append (xs ys : List ℕ) :
    concatNat ((xs.length, ys.length), (xs, ys)) = xs ++ ys := by
  apply List.ext_getElem
  · simp [concatNat]
  · intro i h1 _
    have hilt : i < xs.length + ys.length := by simpa [concatNat] using h1
    simp only [concatNat, concatNatEntry, List.getElem_map, List.getElem_range]
    have hread : ∀ (L : List ℕ) (k : ℕ), Coordinates.read L k = L.getD k 0 := fun _ _ => rfl
    split_ifs with hlt
    · rw [hread, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
    · have hge : xs.length ≤ i := by omega
      have hlt2 : i - xs.length < ys.length := by omega
      rw [hread, List.getD_eq_getElem _ _ hlt2, List.getElem_append_right hge]

/-- Compiled `O(xs.length + ys.length + 1)` list append region. -/
private noncomputable def appendNatListRegion :
    VerifiedRegion (fun p : List ℕ × List ℕ => p.1 ++ p.2) :=
  ((verified_moving_action(fun p : List ℕ × List ℕ => (((p.1.length, p.2.length), p) : ConcatNatIn)))
    |>.thenDo concatNatRegion
    |>.thenDo (verified_moving_action(fun z : ConcatNatIn × List ℕ => z.2))).congr (fun p => by
      dsimp only; exact concatNat_eq_append p.1 p.2)

private theorem appendNatListRegion_cost (p : List ℕ × List ℕ) :
    appendNatListRegion.plan.cost p ≤ 3 * (p.1.length + p.2.length) + 6 := by
  dsimp only [appendNatListRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  change (1 + concatNatWork ((p.1.length, p.2.length), p)) + 1 ≤ _
  unfold concatNatWork; dsimp only; omega

-- Compiled `O(1)` region allocating an owned empty `List (ℕ × ℕ)`.
private def empPairWord (_ : ℕ) (_ : ℕ) : ℕ × ℕ := (0, 0)
private def empPairLen (_ : ℕ) : ℕ := 0
private def empPairKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := (z, empPairWord z.1 z.2)
private noncomputable def empPairKeepReg :
    VerifiedRegion (fun z : ℕ × ℕ => (z, empPairWord z.1 z.2)) :=
  (verified_action(empPairKeepFn)).congr (fun _ => rfl)
private noncomputable def empPairTree : InvariantProgram empPairKeepReg.plan.kernel := .infer _
private noncomputable def empPairBound :
    OutputBound (fun z : ℕ × ℕ => (z, empPairWord z.1 z.2)) :=
  Classical.choice
    (empPairKeepReg.code.outputBound (ht := empPairKeepReg.growth) empPairKeepReg.plan.correct)
private noncomputable def empPairPlan :
    Algorithm (fun x : ℕ => (x, (List.range (empPairLen x)).map (empPairWord x))) :=
  OwnedTabulate.plan empPairWord empPairKeepReg.plan empPairLen
private instance : Growth empPairPlan.cost := by
  letI := empPairKeepReg.growth
  change Growth (fun x : ℕ =>
    empPairLen x + 1 + OwnedTabulate.traverseWork empPairWord empPairKeepReg.plan empPairLen x)
  unfold OwnedTabulate.traverseWork empPairLen; infer_instance
private noncomputable def empPairTabReg :
    VerifiedRegion (fun x : ℕ => (x, (List.range (empPairLen x)).map (empPairWord x))) :=
  VerifiedRegion.ofPlan empPairPlan (compile_invariant_region(
    OwnedTabulate.tree empPairWord empPairKeepReg.plan empPairLen
      empPairKeepReg.code empPairTree empPairBound))

/-- Compiled `O(1)` region allocating an owned empty `List (ℕ × ℕ)`. -/
noncomputable def emptyPairsRegion : VerifiedRegion (fun _ : ℕ => ([] : List (ℕ × ℕ))) :=
  (empPairTabReg |>.thenDo (verified_moving_action(fun z : ℕ × List (ℕ × ℕ) => z.2))).congr
    (fun _ => rfl)

theorem emptyPairsRegion_cost (x : ℕ) : emptyPairsRegion.plan.cost x = 5 := by
  have h1 := ownedTabulate_action_cost empPairLen empPairWord empPairKeepReg.plan (fun _ => rfl) x
  dsimp only [emptyPairsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, empPairTabReg, VerifiedRegion.ofPlan, empPairPlan]
  rw [h1]; unfold empPairLen; omega

-- Compiled `O(1)` region allocating a 2-element `List (ℕ × ℕ)` `[p.1, p.2]`.
private def pair2Word (p : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := if i = 0 then p.1 else p.2
private def pair2Len (_ : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ := 2
private def pair2KeepFn (z : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) := (z, pair2Word z.1 z.2)
private noncomputable def pair2KeepReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (z, pair2Word z.1 z.2)) :=
  (verified_action(pair2KeepFn)).congr (fun _ => rfl)
private noncomputable def pair2Tree : InvariantProgram pair2KeepReg.plan.kernel := .infer _
private noncomputable def pair2Bound :
    OutputBound (fun z : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (z, pair2Word z.1 z.2)) :=
  Classical.choice
    (pair2KeepReg.code.outputBound (ht := pair2KeepReg.growth) pair2KeepReg.plan.correct)
private noncomputable def pair2Plan :
    Algorithm (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p, (List.range (pair2Len p)).map (pair2Word p))) :=
  OwnedTabulate.plan pair2Word pair2KeepReg.plan pair2Len
private instance : Growth pair2Plan.cost := by
  letI := pair2KeepReg.growth
  change Growth (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    pair2Len p + 1 + OwnedTabulate.traverseWork pair2Word pair2KeepReg.plan pair2Len p)
  unfold OwnedTabulate.traverseWork pair2Len; infer_instance
private noncomputable def pair2TabReg :
    VerifiedRegion (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (p, (List.range (pair2Len p)).map (pair2Word p))) :=
  VerifiedRegion.ofPlan pair2Plan (compile_invariant_region(
    OwnedTabulate.tree pair2Word pair2KeepReg.plan pair2Len
      pair2KeepReg.code pair2Tree pair2Bound))

/-- Compiled `O(1)` region allocating an owned 2-element `List (ℕ × ℕ)` `[p.1, p.2]`. -/
noncomputable def pair2Region : VerifiedRegion (fun p : (ℕ × ℕ) × (ℕ × ℕ) => [p.1, p.2]) :=
  (pair2TabReg |>.thenDo (verified_moving_action(fun z : ((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) =>
    z.2))).congr (fun _ => rfl)

theorem pair2Region_cost (p : (ℕ × ℕ) × (ℕ × ℕ)) : pair2Region.plan.cost p = 17 := by
  have h1 := ownedTabulate_action_cost pair2Len pair2Word pair2KeepReg.plan (fun _ => rfl) p
  dsimp only [pair2Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, pair2TabReg, VerifiedRegion.ofPlan, pair2Plan]
  rw [h1]; unfold pair2Len; omega

/-! ## 2. Offset Bit-Slice Region (`mmwuSliceBitsRegion`) -/

def mmwuSliceBitsFn (p : (ℕ × ℕ) × List ℕ) : List ℕ :=
  (List.range p.1.2).map fun i => if p.2.getD (p.1.1 + i) 0 = 1 then 1 else 0

private def mSlWord (p : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if p.2.getD (p.1.1 + i) 0 = 1 then 1 else 0
private def mSlLen (p : (ℕ × ℕ) × List ℕ) : ℕ := p.1.2
private def mSlKeepFn (z : ((ℕ × ℕ) × List ℕ) × ℕ) : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ :=
  (z, mSlWord z.1 z.2)
private noncomputable def mSlKeepReg :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, mSlWord z.1 z.2)) :=
  (verified_action(mSlKeepFn)).congr (fun _ => rfl)
private noncomputable def mSlTree : InvariantProgram mSlKeepReg.plan.kernel := .infer _
private noncomputable def mSlBound :
    OutputBound (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, mSlWord z.1 z.2)) :=
  Classical.choice (mSlKeepReg.code.outputBound (ht := mSlKeepReg.growth) mSlKeepReg.plan.correct)
private noncomputable def mSlPlan :
    Algorithm (fun p : (ℕ × ℕ) × List ℕ => (p, (List.range (mSlLen p)).map (mSlWord p))) :=
  OwnedTabulate.plan mSlWord mSlKeepReg.plan mSlLen
private instance : Growth mSlPlan.cost := by
  letI := mSlKeepReg.growth
  change Growth (fun p : (ℕ × ℕ) × List ℕ =>
    mSlLen p + 1 + OwnedTabulate.traverseWork mSlWord mSlKeepReg.plan mSlLen p)
  unfold OwnedTabulate.traverseWork mSlLen; infer_instance
private noncomputable def mSlKeepTabReg :
    VerifiedRegion (fun p : (ℕ × ℕ) × List ℕ => (p, (List.range (mSlLen p)).map (mSlWord p))) :=
  VerifiedRegion.ofPlan mSlPlan (compile_invariant_region(
    OwnedTabulate.tree mSlWord mSlKeepReg.plan mSlLen mSlKeepReg.code mSlTree mSlBound))

/-- Keep-input bit-slice region: `((off, len), xs) ↦ (((off, len), xs), sliceBits)` in `6 len + 4`. -/
noncomputable def mmwuSliceBitsKeepRegion :
    VerifiedRegion (fun p : (ℕ × ℕ) × List ℕ => (p, mmwuSliceBitsFn p)) :=
  mSlKeepTabReg.congr (fun _ => rfl)

theorem mmwuSliceBitsKeepRegion_cost (p : (ℕ × ℕ) × List ℕ) :
    mmwuSliceBitsKeepRegion.plan.cost p = 6 * p.1.2 + 4 :=
  ownedTabulate_action_cost mSlLen mSlWord mSlKeepReg.plan (fun _ => rfl) p

theorem mmwuSliceBitsFn_len (p : (ℕ × ℕ) × List ℕ) : (mmwuSliceBitsFn p).length = p.1.2 := by
  simp [mmwuSliceBitsFn]

theorem mmwuSliceBitsFn_eq_map_slice {off len : ℕ} {bs : List Bool} (hN : off + len ≤ bs.length) :
    mmwuSliceBitsFn ((off, len), bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem
  · simp [mmwuSliceBitsFn]; omega
  · intro i h1 h2
    have hilt : i < len := by simpa [mmwuSliceBitsFn] using h1
    simp only [mmwuSliceBitsFn, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    have hlt : off + i < (bs.map fun b => if b then 1 else 0).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
    cases bs[off + i] <;> decide

/-! ## 3. Compiled `SketchInstance` Stream Emitter (`emitSketchStreamRegion`) -/

private abbrev SkEmitIn := (MMWUScalars × ℕ) × (MMWUGraph × List ℕ × List ℕ)

private def skHdrWord (x : SkEmitIn) (i : ℕ) : ℕ :=
  let sc := x.1.1; let t := x.1.2
  let n := sc.1.1.1; let m := sc.1.1.2.1; let Dπ := sc.1.1.2.2.2
  let σN := sc.1.2.1; let σD := sc.1.2.2.1; let εD := sc.1.2.2.2.1; let Dζ := sc.1.2.2.2.2
  let κN := sc.2.1.1; let κD := sc.2.1.2.1; let Dh := sc.2.1.2.2.1
  if i = 0 then 5 else if i = 1 then 1 else if i = 2 then 15
  else if i = 3 then n else if i = 4 then m else if i = 5 then t
  else if i = 6 then Dπ else if i = 7 then σN else if i = 8 then σD
  else if i = 9 then 1 else if i = 10 then εD else if i = 11 then κN
  else if i = 12 then κD else if i = 13 then 1 else if i = 14 then 4 * εD
  else if i = 15 then Dh else if i = 16 then Dh else Dζ

private def skHdrLen (_ : SkEmitIn) : ℕ := 18
private def skHdrKeepFn (z : SkEmitIn × ℕ) : (SkEmitIn × ℕ) × ℕ := (z, skHdrWord z.1 z.2)
private noncomputable def skHdrKeepReg :
    VerifiedRegion (fun z : SkEmitIn × ℕ => (z, skHdrWord z.1 z.2)) :=
  (verified_action(skHdrKeepFn)).congr (fun _ => rfl)
private noncomputable def skHdrTree : InvariantProgram skHdrKeepReg.plan.kernel := .infer _
private noncomputable def skHdrBound :
    OutputBound (fun z : SkEmitIn × ℕ => (z, skHdrWord z.1 z.2)) :=
  Classical.choice (skHdrKeepReg.code.outputBound (ht := skHdrKeepReg.growth) skHdrKeepReg.plan.correct)
private noncomputable def skHdrPlan :
    Algorithm (fun x : SkEmitIn => (x, (List.range (skHdrLen x)).map (skHdrWord x))) :=
  OwnedTabulate.plan skHdrWord skHdrKeepReg.plan skHdrLen
private instance : Growth skHdrPlan.cost := by
  letI := skHdrKeepReg.growth
  change Growth (fun x : SkEmitIn =>
    skHdrLen x + 1 + OwnedTabulate.traverseWork skHdrWord skHdrKeepReg.plan skHdrLen x)
  unfold OwnedTabulate.traverseWork skHdrLen; infer_instance
private noncomputable def skHdrTabReg :
    VerifiedRegion (fun x : SkEmitIn => (x, (List.range (skHdrLen x)).map (skHdrWord x))) :=
  VerifiedRegion.ofPlan skHdrPlan (compile_invariant_region(
    OwnedTabulate.tree skHdrWord skHdrKeepReg.plan skHdrLen skHdrKeepReg.code skHdrTree skHdrBound))

private def skPiWord (x : SkEmitIn) (i : ℕ) : ℕ :=
  if i = 0 then x.1.1.1.1.1
  else if (i - 1) % 2 = 0 then 1 else x.2.1.2.1.getD ((i - 1) / 2) 0
private def skPiLen (x : SkEmitIn) : ℕ := 1 + 2 * x.1.1.1.1.1
private def skPiKeepFn (z : SkEmitIn × ℕ) : (SkEmitIn × ℕ) × ℕ := (z, skPiWord z.1 z.2)
private noncomputable def skPiKeepReg :
    VerifiedRegion (fun z : SkEmitIn × ℕ => (z, skPiWord z.1 z.2)) :=
  (verified_action(skPiKeepFn)).congr (fun _ => rfl)
private noncomputable def skPiTree : InvariantProgram skPiKeepReg.plan.kernel := .infer _
private noncomputable def skPiBound :
    OutputBound (fun z : SkEmitIn × ℕ => (z, skPiWord z.1 z.2)) :=
  Classical.choice (skPiKeepReg.code.outputBound (ht := skPiKeepReg.growth) skPiKeepReg.plan.correct)
private noncomputable def skPiPlan :
    Algorithm (fun x : SkEmitIn => (x, (List.range (skPiLen x)).map (skPiWord x))) :=
  OwnedTabulate.plan skPiWord skPiKeepReg.plan skPiLen
private instance : Growth skPiPlan.cost := by
  letI := skPiKeepReg.growth
  change Growth (fun x : SkEmitIn =>
    skPiLen x + 1 + OwnedTabulate.traverseWork skPiWord skPiKeepReg.plan skPiLen x)
  unfold OwnedTabulate.traverseWork skPiLen; infer_instance
private noncomputable def skPiTabReg :
    VerifiedRegion (fun x : SkEmitIn => (x, (List.range (skPiLen x)).map (skPiWord x))) :=
  VerifiedRegion.ofPlan skPiPlan (compile_invariant_region(
    OwnedTabulate.tree skPiWord skPiKeepReg.plan skPiLen skPiKeepReg.code skPiTree skPiBound))

private def skEdWord (x : SkEmitIn) (i : ℕ) : ℕ :=
  if i = 0 then x.1.1.1.1.2.1
  else
    let r := i - 1
    if r % 3 = 0 then 2 else if r % 3 = 1 then x.2.1.1.1.getD (r / 3) 0 else x.2.1.1.2.getD (r / 3) 0
private def skEdLen (x : SkEmitIn) : ℕ := 1 + 3 * x.1.1.1.1.2.1
private def skEdKeepFn (z : SkEmitIn × ℕ) : (SkEmitIn × ℕ) × ℕ := (z, skEdWord z.1 z.2)
private noncomputable def skEdKeepReg :
    VerifiedRegion (fun z : SkEmitIn × ℕ => (z, skEdWord z.1 z.2)) :=
  (verified_action(skEdKeepFn)).congr (fun _ => rfl)
private noncomputable def skEdTree : InvariantProgram skEdKeepReg.plan.kernel := .infer _
private noncomputable def skEdBound :
    OutputBound (fun z : SkEmitIn × ℕ => (z, skEdWord z.1 z.2)) :=
  Classical.choice (skEdKeepReg.code.outputBound (ht := skEdKeepReg.growth) skEdKeepReg.plan.correct)
private noncomputable def skEdPlan :
    Algorithm (fun x : SkEmitIn => (x, (List.range (skEdLen x)).map (skEdWord x))) :=
  OwnedTabulate.plan skEdWord skEdKeepReg.plan skEdLen
private instance : Growth skEdPlan.cost := by
  letI := skEdKeepReg.growth
  change Growth (fun x : SkEmitIn =>
    skEdLen x + 1 + OwnedTabulate.traverseWork skEdWord skEdKeepReg.plan skEdLen x)
  unfold OwnedTabulate.traverseWork skEdLen; infer_instance
private noncomputable def skEdTabReg :
    VerifiedRegion (fun x : SkEmitIn => (x, (List.range (skEdLen x)).map (skEdWord x))) :=
  VerifiedRegion.ofPlan skEdPlan (compile_invariant_region(
    OwnedTabulate.tree skEdWord skEdKeepReg.plan skEdLen skEdKeepReg.code skEdTree skEdBound))

private def skXWord (x : SkEmitIn) (i : ℕ) : ℕ :=
  if i = 0 then x.1.2 * x.1.1.1.1.2.1
  else if (i - 1) % 2 = 0 then 1 else x.2.2.1.getD ((i - 1) / 2) 0
private def skXLen (x : SkEmitIn) : ℕ := 1 + 2 * (x.1.2 * x.1.1.1.1.2.1)
private def skXKeepFn (z : SkEmitIn × ℕ) : (SkEmitIn × ℕ) × ℕ := (z, skXWord z.1 z.2)
private noncomputable def skXKeepReg :
    VerifiedRegion (fun z : SkEmitIn × ℕ => (z, skXWord z.1 z.2)) :=
  (verified_action(skXKeepFn)).congr (fun _ => rfl)
private noncomputable def skXTree : InvariantProgram skXKeepReg.plan.kernel := .infer _
private noncomputable def skXBound :
    OutputBound (fun z : SkEmitIn × ℕ => (z, skXWord z.1 z.2)) :=
  Classical.choice (skXKeepReg.code.outputBound (ht := skXKeepReg.growth) skXKeepReg.plan.correct)
private noncomputable def skXPlan :
    Algorithm (fun x : SkEmitIn => (x, (List.range (skXLen x)).map (skXWord x))) :=
  OwnedTabulate.plan skXWord skXKeepReg.plan skXLen
private instance : Growth skXPlan.cost := by
  letI := skXKeepReg.growth
  change Growth (fun x : SkEmitIn =>
    skXLen x + 1 + OwnedTabulate.traverseWork skXWord skXKeepReg.plan skXLen x)
  unfold OwnedTabulate.traverseWork skXLen; infer_instance
private noncomputable def skXTabReg :
    VerifiedRegion (fun x : SkEmitIn => (x, (List.range (skXLen x)).map (skXWord x))) :=
  VerifiedRegion.ofPlan skXPlan (compile_invariant_region(
    OwnedTabulate.tree skXWord skXKeepReg.plan skXLen skXKeepReg.code skXTree skXBound))

private def skDWord (x : SkEmitIn) (i : ℕ) : ℕ :=
  if i = 0 then x.1.2 * x.1.1.1.1.1
  else if (i - 1) % 2 = 0 then 1 else x.2.2.2.getD ((i - 1) / 2) 0
private def skDLen (x : SkEmitIn) : ℕ := 1 + 2 * (x.1.2 * x.1.1.1.1.1)
private def skDKeepFn (z : SkEmitIn × ℕ) : (SkEmitIn × ℕ) × ℕ := (z, skDWord z.1 z.2)
private noncomputable def skDKeepReg :
    VerifiedRegion (fun z : SkEmitIn × ℕ => (z, skDWord z.1 z.2)) :=
  (verified_action(skDKeepFn)).congr (fun _ => rfl)
private noncomputable def skDTree : InvariantProgram skDKeepReg.plan.kernel := .infer _
private noncomputable def skDBound :
    OutputBound (fun z : SkEmitIn × ℕ => (z, skDWord z.1 z.2)) :=
  Classical.choice (skDKeepReg.code.outputBound (ht := skDKeepReg.growth) skDKeepReg.plan.correct)
private noncomputable def skDPlan :
    Algorithm (fun x : SkEmitIn => (x, (List.range (skDLen x)).map (skDWord x))) :=
  OwnedTabulate.plan skDWord skDKeepReg.plan skDLen
private instance : Growth skDPlan.cost := by
  letI := skDKeepReg.growth
  change Growth (fun x : SkEmitIn =>
    skDLen x + 1 + OwnedTabulate.traverseWork skDWord skDKeepReg.plan skDLen x)
  unfold OwnedTabulate.traverseWork skDLen; infer_instance
private noncomputable def skDTabReg :
    VerifiedRegion (fun x : SkEmitIn => (x, (List.range (skDLen x)).map (skDWord x))) :=
  VerifiedRegion.ofPlan skDPlan (compile_invariant_region(
    OwnedTabulate.tree skDWord skDKeepReg.plan skDLen skDKeepReg.code skDTree skDBound))

private theorem list_range_cons_map (a m : ℕ) (f : ℕ → ℕ) :
    (List.range (1 + m)).map (fun i => if i = 0 then a else f (i - 1)) =
      a :: (List.range m).map f := by
  rw [Nat.add_comm, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

/-- Pure stream emitter on `SkEmitIn` matching `emitSketchStream`. -/
def emitSketchKeepFn (x : SkEmitIn) : SkEmitIn × List ℕ :=
  let sc := x.1.1; let t := x.1.2
  (x, emitSketchStream sc.1.1.1 sc.1.1.2.1 t sc.1.1.2.2.2 sc.1.2.1 sc.1.2.2.1 sc.1.2.2.2.1
    sc.2.1.1 sc.2.1.2.1 sc.2.1.2.2.1 sc.1.2.2.2.2
    x.2.1.2.1 x.2.1.1.1 x.2.1.1.2 x.2.2.1 x.2.2.2)

private noncomputable def emitSkPart1Reg :
    VerifiedRegion (fun x : SkEmitIn =>
      (x, (List.range (skHdrLen x)).map (skHdrWord x) ++
          (List.range (skPiLen x)).map (skPiWord x))) :=
  ((skHdrTabReg
    |>.thenDo (skPiTabReg.first (List ℕ)))
    |>.thenDo (verified_moving_action(fun z : (SkEmitIn × List ℕ) × List ℕ =>
      ((z.2, z.1.2), z.1.1)))
    |>.thenDo (appendNatListRegion.first SkEmitIn)
    |>.thenDo (verified_moving_action(fun z : List ℕ × SkEmitIn => (z.2, z.1)))).congr (fun _ => rfl)

private noncomputable def emitSkPart2Reg :
    VerifiedRegion (fun z : SkEmitIn × List ℕ =>
      (z.1, z.2 ++ (List.range (skEdLen z.1)).map (skEdWord z.1))) :=
  ((skEdTabReg.first (List ℕ))
    |>.thenDo (verified_moving_action(fun z : (SkEmitIn × List ℕ) × List ℕ =>
      ((z.2, z.1.2), z.1.1)))
    |>.thenDo (appendNatListRegion.first SkEmitIn)
    |>.thenDo (verified_moving_action(fun z : List ℕ × SkEmitIn => (z.2, z.1)))).congr (fun _ => rfl)

private noncomputable def emitSkPart3Reg :
    VerifiedRegion (fun z : SkEmitIn × List ℕ =>
      (z.1, z.2 ++ (List.range (skXLen z.1)).map (skXWord z.1))) :=
  ((skXTabReg.first (List ℕ))
    |>.thenDo (verified_moving_action(fun z : (SkEmitIn × List ℕ) × List ℕ =>
      ((z.2, z.1.2), z.1.1)))
    |>.thenDo (appendNatListRegion.first SkEmitIn)
    |>.thenDo (verified_moving_action(fun z : List ℕ × SkEmitIn => (z.2, z.1)))).congr (fun _ => rfl)

private noncomputable def emitSkPart4Reg :
    VerifiedRegion (fun z : SkEmitIn × List ℕ =>
      (z.1, z.2 ++ (List.range (skDLen z.1)).map (skDWord z.1))) :=
  ((skDTabReg.first (List ℕ))
    |>.thenDo (verified_moving_action(fun z : (SkEmitIn × List ℕ) × List ℕ =>
      ((z.2, z.1.2), z.1.1)))
    |>.thenDo (appendNatListRegion.first SkEmitIn)
    |>.thenDo (verified_moving_action(fun z : List ℕ × SkEmitIn => (z.2, z.1)))).congr (fun _ => rfl)

/-- Compiled linear-time `SketchInstance` stream emitter (keeps input). -/
noncomputable def emitSketchKeepRegion : VerifiedRegion emitSketchKeepFn :=
  ((emitSkPart1Reg |>.thenDo emitSkPart2Reg)
    |>.thenDo (emitSkPart3Reg |>.thenDo emitSkPart4Reg)).congr (fun x => by
    unfold emitSketchKeepFn emitSketchStream emitSketchHeader emitSketchSegPi emitSketchSegEd
      emitSketchSegX emitSketchSegD
    dsimp only
    congr 1
    have hHdr : (List.range (skHdrLen x)).map (skHdrWord x) =
        [5, 1, 15, x.1.1.1.1.1, x.1.1.1.1.2.1, x.1.2, x.1.1.1.1.2.2.2, x.1.1.1.2.1,
         x.1.1.1.2.2.1, 1, x.1.1.1.2.2.2.1, x.1.1.2.1.1, x.1.1.2.1.2.1, 1,
         4 * x.1.1.1.2.2.2.1, x.1.1.2.1.2.2.1, x.1.1.2.1.2.2.1, x.1.1.1.2.2.2.2] := by
      unfold skHdrLen skHdrWord; rfl
    have hPi : (List.range (skPiLen x)).map (skPiWord x) =
        x.1.1.1.1.1 :: (List.range (2 * x.1.1.1.1.1)).map
          (fun i => if i % 2 = 0 then 1 else x.2.1.2.1.getD (i / 2) 0) := by
      unfold skPiLen skPiWord
      exact list_range_cons_map x.1.1.1.1.1 (2 * x.1.1.1.1.1)
        (fun i => if i % 2 = 0 then 1 else x.2.1.2.1.getD (i / 2) 0)
    have hEd : (List.range (skEdLen x)).map (skEdWord x) =
        x.1.1.1.1.2.1 :: (List.range (3 * x.1.1.1.1.2.1)).map
          (fun i => if i % 3 = 0 then 2 else if i % 3 = 1 then x.2.1.1.1.getD (i / 3) 0
            else x.2.1.1.2.getD (i / 3) 0) := by
      unfold skEdLen skEdWord
      exact list_range_cons_map x.1.1.1.1.2.1 (3 * x.1.1.1.1.2.1)
        (fun i => if i % 3 = 0 then 2 else if i % 3 = 1 then x.2.1.1.1.getD (i / 3) 0
          else x.2.1.1.2.getD (i / 3) 0)
    have hX : (List.range (skXLen x)).map (skXWord x) =
        (x.1.2 * x.1.1.1.1.2.1) :: (List.range (2 * (x.1.2 * x.1.1.1.1.2.1))).map
          (fun i => if i % 2 = 0 then 1 else x.2.2.1.getD (i / 2) 0) := by
      unfold skXLen skXWord
      exact list_range_cons_map (x.1.2 * x.1.1.1.1.2.1) (2 * (x.1.2 * x.1.1.1.1.2.1))
        (fun i => if i % 2 = 0 then 1 else x.2.2.1.getD (i / 2) 0)
    have hD : (List.range (skDLen x)).map (skDWord x) =
        (x.1.2 * x.1.1.1.1.1) :: (List.range (2 * (x.1.2 * x.1.1.1.1.1))).map
          (fun i => if i % 2 = 0 then 1 else x.2.2.2.getD (i / 2) 0) := by
      unfold skDLen skDWord
      exact list_range_cons_map (x.1.2 * x.1.1.1.1.1) (2 * (x.1.2 * x.1.1.1.1.1))
        (fun i => if i % 2 = 0 then 1 else x.2.2.2.getD (i / 2) 0)
    rw [hHdr, hPi, hEd, hX, hD])

private theorem emitSkPart1_cost (x : SkEmitIn) :
    emitSkPart1Reg.plan.cost x ≤ 28 * x.1.1.1.1.1 + 300 := by
  have h1 := ownedTabulate_action_cost skHdrLen skHdrWord skHdrKeepReg.plan (fun _ => rfl) x
  have h2 := ownedTabulate_action_cost skPiLen skPiWord skPiKeepReg.plan (fun _ => rfl) x
  have hc := appendNatListRegion_cost ((List.range (skHdrLen x)).map (skHdrWord x),
    (List.range (skPiLen x)).map (skPiWord x))
  dsimp only [emitSkPart1Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, skHdrTabReg, skPiTabReg,
    VerifiedRegion.ofPlan, skHdrPlan, skPiPlan]
  rw [h1, h2]
  simp only [List.length_map, List.length_range, skHdrLen, skPiLen] at hc ⊢
  omega

private theorem emitSkPart2_cost (z : SkEmitIn × List ℕ) :
    emitSkPart2Reg.plan.cost z ≤ 8 * z.2.length + 42 * z.1.1.1.1.1.2.1 + 40 := by
  have h1 := ownedTabulate_action_cost skEdLen skEdWord skEdKeepReg.plan (fun _ => rfl) z.1
  have hc := appendNatListRegion_cost (z.2, (List.range (skEdLen z.1)).map (skEdWord z.1))
  dsimp only [emitSkPart2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, skEdTabReg,
    VerifiedRegion.ofPlan, skEdPlan]
  rw [h1]
  simp only [List.length_map, List.length_range, skEdLen] at hc ⊢
  omega

private theorem emitSkPart3_cost (z : SkEmitIn × List ℕ) :
    emitSkPart3Reg.plan.cost z ≤ 8 * z.2.length + 28 * (z.1.1.2 * z.1.1.1.1.1.2.1) + 40 := by
  have h1 := ownedTabulate_action_cost skXLen skXWord skXKeepReg.plan (fun _ => rfl) z.1
  have hc := appendNatListRegion_cost (z.2, (List.range (skXLen z.1)).map (skXWord z.1))
  dsimp only [emitSkPart3Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, skXTabReg,
    VerifiedRegion.ofPlan, skXPlan]
  rw [h1]
  simp only [List.length_map, List.length_range, skXLen] at hc ⊢
  omega

private theorem emitSkPart4_cost (z : SkEmitIn × List ℕ) :
    emitSkPart4Reg.plan.cost z ≤ 8 * z.2.length + 28 * (z.1.1.2 * z.1.1.1.1.1.1) + 40 := by
  have h1 := ownedTabulate_action_cost skDLen skDWord skDKeepReg.plan (fun _ => rfl) z.1
  have hc := appendNatListRegion_cost (z.2, (List.range (skDLen z.1)).map (skDWord z.1))
  dsimp only [emitSkPart4Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, skDTabReg,
    VerifiedRegion.ofPlan, skDPlan]
  rw [h1]
  simp only [List.length_map, List.length_range, skDLen] at hc ⊢
  omega

theorem emitSketchKeepRegion_cost (x : SkEmitIn) :
    let n := x.1.1.1.1.1; let m := x.1.1.1.1.2.1; let t := x.1.2
    emitSketchKeepRegion.plan.cost x ≤ 120 * ((t + 1) * (n + m + 1)) + 1000 := by
  intro n m t
  have h1 := emitSkPart1_cost x
  set l1 := (List.range (skHdrLen x)).map (skHdrWord x) ++ (List.range (skPiLen x)).map (skPiWord x)
  have hl1 : l1.length = 19 + 2 * n := by simp [l1, skHdrLen, skPiLen, n]; omega
  have h2 := emitSkPart2_cost (x, l1)
  set l2 := l1 ++ (List.range (skEdLen x)).map (skEdWord x)
  have hl2 : l2.length = 20 + 2 * n + 3 * m := by simp [l2, hl1, skEdLen, m]; omega
  have h3 := emitSkPart3_cost (x, l2)
  set l3 := l2 ++ (List.range (skXLen x)).map (skXWord x)
  have hl3 : l3.length = 21 + 2 * n + 3 * m + 2 * (t * m) := by simp [l3, hl2, skXLen, t, m]; omega
  have h4 := emitSkPart4_cost (x, l3)
  dsimp only [emitSketchKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  change (emitSkPart1Reg.plan.cost x + emitSkPart2Reg.plan.cost (x, l1)) +
    (emitSkPart3Reg.plan.cost (x, l2) + emitSkPart4Reg.plan.cost (x, l3)) ≤ _
  have hmul : (t + 1) * (n + m + 1) = t * n + t * m + n + m + t + 1 := by ring
  rw [hl1] at h2; rw [hl2] at h3; rw [hl3] at h4
  dsimp only [n, m, t] at h1 h2 h3 h4 hmul ⊢
  omega

/-! ## 4. Unconditional Re-Centering & `Nat.sqrt` Normalization (`sketchOutToQolRegion`) -/

-- Stage 4A: Compute `(mPos, mNeg)` of length `k` via a `Countdown` over `n * k`.
private abbrev MeanAccSt :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List (ℕ × ℕ))
-- `((rem, idx, k), (mPos, mNeg), (piL, yPairs))`

private def meanAccRem (s : MeanAccSt) : ℕ := s.1.1
private def meanAccDone (_ : MeanAccSt) : ℕ := 0
private def meanAccStepFn (s : MeanAccSt) : MeanAccSt :=
  let rem := s.1.1; let idx := s.1.2.1; let k := s.1.2.2
  let mP := s.2.1.1; let mN := s.2.1.2
  let piL := s.2.2.1; let yP := s.2.2.2
  let v := idx / k; let j := idx % k
  let pv := piL.getD v 0; let pr := yP.getD idx (0, 0)
  ((rem - 1, idx + 1, k),
   (mP.set j (mP.getD j 0 + pv * pr.1), mN.set j (mN.getD j 0 + pv * pr.2)),
   (piL, yP))

private noncomputable def meanAccStepReg : VerifiedRegion meanAccStepFn :=
  verified_action(meanAccStepFn)
private noncomputable def meanAccProbe : CheckedProbe (Countdown.more meanAccRem meanAccDone) :=
  compile_checked_probe(Countdown.more meanAccRem meanAccDone)

private def meanAccBound : IterationBound (Kernel.call meanAccStepFn meanAccStepReg.plan.cost) where
  cap := skQuadEnv
  inv m i s :=
    0 < m ∧ SizeOK (m + i) s.1.1 ∧ SizeOK (m + i) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK (m + m * m * i) s.2.1.1 ∧ SizeOK (m + m * m * i) s.2.1.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h122,
      by simpa using h211, by simpa using h212, h221, h222⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hk, hmP, hmN, hpi, hyP⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hpv := sizeOK_getD_lt hpi hm (s.1.2.1 / s.1.2.2)
    have hpr := sizeOK_getD_pair_lt hyP hm s.1.2.1
    have hpr1 := hpr.1
    have hpr2 := hpr.2
    have hmPj := sizeOK_getD_lt hmP (by omega) (s.1.2.1 % s.1.2.2)
    have hmNj := sizeOK_getD_lt hmN (by omega) (s.1.2.1 % s.1.2.2)
    have hmul1 : s.2.2.1.getD (s.1.2.1 / s.1.2.2) 0 * (s.2.2.2.getD s.1.2.1 (0, 0)).1 < m * m :=
      Nat.mul_lt_mul'' hpv hpr1
    have hmul2 : s.2.2.1.getD (s.1.2.1 / s.1.2.2) 0 * (s.2.2.2.getD s.1.2.1 (0, 0)).2 < m * m :=
      Nat.mul_lt_mul'' hpv hpr2
    have hring : m + m * m * (i + 1) = (m + m * m * i) + m * m := by ring
    unfold meanAccStepFn; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, ?_, ?_, hpi, hyP⟩
    · exact SizeOK.set (hmP.widen (by rw [hring]; omega)) (SizeOK.nat_iff.mpr (by rw [hring]; omega))
    · exact SizeOK.set (hmN.widen (by rw [hring]; omega)) (SizeOK.nat_iff.mpr (by rw [hring]; omega))
  fits := by
    intro m i s _ hst
    obtain ⟨hm, hrem, hidx, hk, hmP, hmN, hpi, hyP⟩ := hst
    have h1 : m + i ≤ m + 2 * m * m * i + 2 * i := by omega
    have h2 : m + m * m * i ≤ m + 2 * m * m * i + 2 * i := by
      have : 2 * m * m * i = m * m * i + m * m * i := by ring
      omega
    change SizeOK (m + 2 * m * m * i + 2 * i) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨hidx.widen h1, hk.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hmP.widen h2, hmN.widen h2⟩,
         SizeOK.pair_iff.mpr ⟨hpi.widen (by omega), hyP.widen (by omega)⟩⟩⟩

private instance : Growth meanAccRem := by unfold meanAccRem; infer_instance
private noncomputable def meanAccLoopReg :
    VerifiedRegion (Countdown.output meanAccRem meanAccDone meanAccStepFn) :=
  VerifiedRegion.countdown meanAccRem meanAccDone meanAccStepFn meanAccStepReg meanAccProbe
    (fun _ _ => rfl) meanAccBound

private theorem meanAccLoopReg_cost (s : MeanAccSt) :
    meanAccLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' meanAccDone meanAccStepFn s.1.1 s

private theorem meanAccLoop_spec (n k : ℕ) (hk : 1 ≤ k) (piL : List ℕ) (yP : List (ℕ × ℕ)) :
    let fin := Countdown.output meanAccRem meanAccDone meanAccStepFn
      ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (piL, yP))
    fin.2.1.1 = (List.range k).map (skMeanPos n k piL yP) ∧
    fin.2.1.2 = (List.range k).map (skMeanNeg n k piL yP) := by
  intro fin
  have aux : ∀ (rem idx : ℕ) (mP mN : List ℕ),
      mP.length = k → mN.length = k →
      let out := Countdown.run meanAccDone meanAccStepFn rem ((rem, idx, k), (mP, mN), (piL, yP))
      out.2.1.1.length = k ∧ out.2.1.2.length = k ∧
      ∀ j < k,
        out.2.1.1.getD j 0 = mP.getD j 0 +
          ∑ r ∈ (Finset.range rem).filter (fun r => (idx + r) % k = j),
            piL.getD ((idx + r) / k) 0 * (yP.getD (idx + r) (0, 0)).1 ∧
        out.2.1.2.getD j 0 = mN.getD j 0 +
          ∑ r ∈ (Finset.range rem).filter (fun r => (idx + r) % k = j),
            piL.getD ((idx + r) / k) 0 * (yP.getD (idx + r) (0, 0)).2 := by
    intro rem
    induction rem with
    | zero => intro idx mP mN hl1 hl2; simp [Countdown.run, hl1, hl2]
    | succ rem ih =>
      intro idx mP mN hl1 hl2
      simp only [Countdown.run, meanAccDone, ↓reduceIte, meanAccStepFn, Nat.add_sub_cancel]
      have hih := ih (idx + 1)
        (mP.set (idx % k) (mP.getD (idx % k) 0 + piL.getD (idx / k) 0 * (yP.getD idx (0, 0)).1))
        (mN.set (idx % k) (mN.getD (idx % k) 0 + piL.getD (idx / k) 0 * (yP.getD idx (0, 0)).2))
        (by simp [hl1]) (by simp [hl2])
      refine ⟨hih.1, hih.2.1, fun j hj => ?_⟩
      have hstep := hih.2.2 j hj
      have hshift : ∀ f : ℕ → ℕ,
          (∑ r ∈ (Finset.range (rem + 1)).filter (fun r => (idx + r) % k = j), f (idx + r)) =
          (if idx % k = j then f idx else 0) +
            ∑ r ∈ (Finset.range rem).filter (fun r => (idx + 1 + r) % k = j), f (idx + 1 + r) := by
        intro f
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => by
          have : idx + (r + 1) = idx + 1 + r := by omega
          rw [this]
      constructor
      · rw [hstep.1, hshift (fun u => piL.getD (u / k) 0 * (yP.getD u (0, 0)).1)]
        by_cases hmod : idx % k = j
        · rw [if_pos hmod, hmod, List.getD_eq_getElem _ _ (by simp [hl1, hj]), List.getElem_set_self]
          omega
        · rw [if_neg hmod, List.getD_eq_getElem?_getD, List.getElem?_set_ne hmod,
            ← List.getD_eq_getElem?_getD]
          omega
      · rw [hstep.2, hshift (fun u => piL.getD (u / k) 0 * (yP.getD u (0, 0)).2)]
        by_cases hmod : idx % k = j
        · rw [if_pos hmod, hmod, List.getD_eq_getElem _ _ (by simp [hl2, hj]), List.getElem_set_self]
          omega
        · rw [if_neg hmod, List.getD_eq_getElem?_getD, List.getElem?_set_ne hmod,
            ← List.getD_eq_getElem?_getD]
          omega
  have h0 := aux (n * k) 0 (List.replicate k 0) (List.replicate k 0) (by simp) (by simp)
  have hsum_eq : ∀ (j : ℕ) (_hj : j < k) (g : ℕ → ℕ),
      (∑ r ∈ (Finset.range (n * k)).filter (fun r => (0 + r) % k = j), g (0 + r)) =
      ∑ v ∈ Finset.range n, g (v * k + j) := by
    intro j hj g
    refine Finset.sum_bij (fun r _ => r / k) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add] at hr ⊢
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr.1)
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add] at ha hb
      have h1 := Nat.div_add_mod a k; have h2 := Nat.div_add_mod b k
      rw [hab] at h1; omega
    · intro v hv
      simp only [Finset.mem_range] at hv
      have hlt : v * k + j < n * k := by
        have := Nat.mul_le_mul_right k hv; rw [Nat.succ_mul] at this; omega
      refine ⟨v * k + j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add]
        exact ⟨hlt, by rw [Nat.mul_comm v k, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
      · rw [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_add] at hr
      rw [Nat.zero_add, ← hr.2, mul_comm (r / k) k, Nat.div_add_mod]
  constructor
  · apply List.ext_getElem (by simp [fin, Countdown.output, meanAccRem, h0.1])
    intro j hj1 hj2
    have hj : j < k := by simpa using hj2
    rw [← List.getD_eq_getElem _ 0 hj1]
    change (Countdown.run meanAccDone meanAccStepFn (n * k) _).2.1.1.getD j 0 = _
    rw [(h0.2.2 j hj).1, List.getElem_map, List.getElem_range]
    have hrep : (List.replicate k 0).getD j 0 = 0 := by simp [hj]
    rw [hrep, Nat.zero_add, hsum_eq j hj (fun u => piL.getD (u / k) 0 * (yP.getD u (0, 0)).1)]
    unfold skMeanPos
    rw [show (List.range n).foldl (fun acc v => acc + piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).1) 0 =
        ∑ v ∈ Finset.range n, piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).1 from by
      suffices h : ∀ (m init : ℕ),
          (List.range m).foldl (fun acc v => acc + piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).1) init =
            init + ∑ v ∈ Finset.range m, piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).1 by
        simpa using h n 0
      intro m; induction m with
      | zero => intro init; simp
      | succ m ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih]; omega]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_comm]
  · apply List.ext_getElem (by simp [fin, Countdown.output, meanAccRem, h0.2.1])
    intro j hj1 hj2
    have hj : j < k := by simpa using hj2
    rw [← List.getD_eq_getElem _ 0 hj1]
    change (Countdown.run meanAccDone meanAccStepFn (n * k) _).2.1.2.getD j 0 = _
    rw [(h0.2.2 j hj).2, List.getElem_map, List.getElem_range]
    have hrep : (List.replicate k 0).getD j 0 = 0 := by simp [hj]
    rw [hrep, Nat.zero_add, hsum_eq j hj (fun u => piL.getD (u / k) 0 * (yP.getD u (0, 0)).2)]
    unfold skMeanNeg
    rw [show (List.range n).foldl (fun acc v => acc + piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).2) 0 =
        ∑ v ∈ Finset.range n, piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).2 from by
      suffices h : ∀ (m init : ℕ),
          (List.range m).foldl (fun acc v => acc + piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).2) init =
            init + ∑ v ∈ Finset.range m, piL.getD v 0 * (yP.getD (v * k + j) (0, 0)).2 by
        simpa using h n 0
      intro m; induction m with
      | zero => intro init; simp
      | succ m ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih]; omega]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.mul_comm v k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_comm]

-- Stage 4B: Compute `sInt = skNormSqInt` via a `Countdown` over `n * k`.
private abbrev NormAccSt :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) × List (ℕ × ℕ)
-- `((rem, idx, k, Dπ, acc), (piL, mPos, mNeg), yPairs)`

private def normAccRem (s : NormAccSt) : ℕ := s.1.1
private def normAccDone (_ : NormAccSt) : ℕ := 0
private def normAccStepFn (s : NormAccSt) : NormAccSt :=
  let rem := s.1.1; let idx := s.1.2.1; let k := s.1.2.2.1; let Dπ := s.1.2.2.2.1; let acc := s.1.2.2.2.2
  let piL := s.2.1.1; let mP := s.2.1.2.1; let mN := s.2.1.2.2; let yP := s.2.2
  let v := idx / k; let j := idx % k
  let pr := yP.getD idx (0, 0)
  let cp := Dπ * pr.1 + mN.getD j 0
  let cn := Dπ * pr.2 + mP.getD j 0
  let df := if cp ≤ cn then cn - cp else cp - cn
  ((rem - 1, idx + 1, k, Dπ, acc + piL.getD v 0 * (df * df)), (piL, mP, mN), yP)

private noncomputable def normAccStepReg : VerifiedRegion normAccStepFn :=
  verified_action(normAccStepFn)
private noncomputable def normAccProbe : CheckedProbe (Countdown.more normAccRem normAccDone) :=
  compile_checked_probe(Countdown.more normAccRem normAccDone)

private def normAccEnv : Envelope where
  eval m i := m + 8 * m * m * m * m * m * i + 2 * i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add hm
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 8 hm) hm) hm) hm) hm) hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + 8 * f x * f x * f x * f x * f x * g x) (g := fun x => 2 * g x)

private def normAccBound : IterationBound (Kernel.call normAccStepFn normAccStepReg.plan.cost) where
  cap := normAccEnv
  inv m i s :=
    0 < m ∧ SizeOK (m + i) s.1.1 ∧ SizeOK (m + i) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK (m + 4 * m * m * m * m * m * i) s.1.2.2.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2.1 ∧ SizeOK m s.2.1.2.2 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h2121, h2122⟩ := SizeOK.pair_iff.mp h212
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h12221, by simpa using h12222,
      h211, h2121, h2122, h22⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hk, hDπ, hacc, hpi, hmP, hmN, hyP⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hDπv := SizeOK.nat_iff.mp hDπ
    have haccv := SizeOK.nat_iff.mp hacc
    have hpv := sizeOK_getD_lt hpi hm (s.1.2.1 / s.1.2.2.1)
    have hmPv := sizeOK_getD_lt hmP hm (s.1.2.1 % s.1.2.2.1)
    have hmNv := sizeOK_getD_lt hmN hm (s.1.2.1 % s.1.2.2.1)
    have hpr := sizeOK_getD_pair_lt hyP hm s.1.2.1
    have hpr1 := hpr.1
    have hpr2 := hpr.2
    have hcp : s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).1 + s.2.1.2.2.getD (s.1.2.1 % s.1.2.2.1) 0 < 2 * m * m := by
      have h1 : s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).1 < m * m := Nat.mul_lt_mul'' hDπv hpr1
      have h2 : m ≤ m * m := Nat.le_mul_self m
      have h3 : 2 * m * m = m * m + m * m := by ring
      omega
    have hcn : s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).2 + s.2.1.2.1.getD (s.1.2.1 % s.1.2.2.1) 0 < 2 * m * m := by
      have h1 : s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).2 < m * m := Nat.mul_lt_mul'' hDπv hpr2
      have h2 : m ≤ m * m := Nat.le_mul_self m
      have h3 : 2 * m * m = m * m + m * m := by ring
      omega
    set cp := s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).1 + s.2.1.2.2.getD (s.1.2.1 % s.1.2.2.1) 0
    set cn := s.1.2.2.2.1 * (s.2.2.getD s.1.2.1 (0, 0)).2 + s.2.1.2.1.getD (s.1.2.1 % s.1.2.2.1) 0
    set df := if cp ≤ cn then cn - cp else cp - cn
    have hdf : df < 2 * m * m := by dsimp [df]; split_ifs <;> omega
    have hdf2 : df * df < 4 * m * m * m * m := by
      have h1 := Nat.mul_lt_mul'' hdf hdf
      have h2 : (2 * m * m) * (2 * m * m) = 4 * m * m * m * m := by ring
      omega
    have hterm : s.2.1.1.getD (s.1.2.1 / s.1.2.2.1) 0 * (df * df) < 4 * m * m * m * m * m := by
      have h1 := Nat.mul_lt_mul'' hpv hdf2
      have h2 : m * (4 * m * m * m * m) = 4 * m * m * m * m * m := by ring
      omega
    have hring : m + 4 * m * m * m * m * m * (i + 1) =
        (m + 4 * m * m * m * m * m * i) + 4 * m * m * m * m * m := by ring
    unfold normAccStepFn; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hDπ,
      SizeOK.nat_iff.mpr (by
        change s.1.2.2.2.2 + s.2.1.1.getD (s.1.2.1 / s.1.2.2.1) 0 * (df * df) <
          m + 4 * m * m * m * m * m * (i + 1)
        rw [hring]; omega), hpi, hmP, hmN, hyP⟩
  fits := by
    intro m i s _ hst
    obtain ⟨hm, hrem, hidx, hk, hDπ, hacc, hpi, hmP, hmN, hyP⟩ := hst
    have h1 : m + i ≤ m + 8 * m * m * m * m * m * i + 2 * i := by omega
    have h2 : m + 4 * m * m * m * m * m * i ≤ m + 8 * m * m * m * m * m * i + 2 * i := by
      have : 8 * m * m * m * m * m * i =
          4 * m * m * m * m * m * i + 4 * m * m * m * m * m * i := by ring
      omega
    change SizeOK (m + 8 * m * m * m * m * m * i + 2 * i) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨hidx.widen h1,
        SizeOK.pair_iff.mpr ⟨hk.widen (by omega), SizeOK.pair_iff.mpr ⟨hDπ.widen (by omega),
          hacc.widen h2⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hmP.widen (by omega), hmN.widen (by omega)⟩⟩,
        hyP.widen (by omega)⟩⟩

private instance : Growth normAccRem := by unfold normAccRem; infer_instance
private noncomputable def normAccLoopReg :
    VerifiedRegion (Countdown.output normAccRem normAccDone normAccStepFn) :=
  VerifiedRegion.countdown normAccRem normAccDone normAccStepFn normAccStepReg normAccProbe
    (fun _ _ => rfl) normAccBound

private theorem normAccLoopReg_cost (s : NormAccSt) :
    normAccLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' normAccDone normAccStepFn s.1.1 s

private theorem normAccLoop_spec (n k Dπ : ℕ) (piL mP mN : List ℕ) (yP : List (ℕ × ℕ)) :
    (Countdown.output normAccRem normAccDone normAccStepFn
      ((n * k, 0, k, Dπ, 0), (piL, mP, mN), yP)).1.2.2.2.2 =
      skNormSqInt n k Dπ piL mP mN yP := by
  have aux : ∀ (rem idx acc : ℕ),
      (Countdown.run normAccDone normAccStepFn rem ((rem, idx, k, Dπ, acc), (piL, mP, mN), yP)).1.2.2.2.2 =
      (List.range rem).foldl (fun a r =>
        let i := idx + r
        let cp := skRecenterPos Dπ k mN yP i
        let cn := skRecenterNeg Dπ k mP yP i
        let df := natAbsDiff cp cn
        a + piL.getD (i / k) 0 * (df * df)) acc := by
    intro rem
    induction rem with
    | zero => intro idx acc; simp [Countdown.run]
    | succ rem ih =>
      intro idx acc
      simp only [Countdown.run, normAccDone, ↓reduceIte, normAccStepFn, Nat.add_sub_cancel]
      rw [ih (idx + 1)]
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [Nat.add_zero]
      congr 1
      funext a r; simp only [show idx + (r + 1) = idx + 1 + r by omega]
  simpa [Countdown.output, normAccRem, skNormSqInt] using aux (n * k) 0 0

private theorem meanAccLoop_preserves (s : MeanAccSt) :
    (Countdown.output meanAccRem meanAccDone meanAccStepFn s).2.2 = s.2.2 := by
  suffices h : ∀ (rem : ℕ) (st : MeanAccSt),
      (Countdown.run meanAccDone meanAccStepFn rem st).2.2 = st.2.2 from h _ s
  intro rem; induction rem with
  | zero => intro st; rfl
  | succ rem ih =>
    intro st; simp only [Countdown.run, meanAccDone, ↓reduceIte]
    exact ih (meanAccStepFn st)

private theorem normAccLoop_preserves (s : NormAccSt) :
    (Countdown.output normAccRem normAccDone normAccStepFn s).2 = s.2 := by
  suffices h : ∀ (rem : ℕ) (st : NormAccSt),
      (Countdown.run normAccDone normAccStepFn rem st).2 = st.2 from h _ s
  intro rem; induction rem with
  | zero => intro st; rfl
  | succ rem ih =>
    intro st; simp only [Countdown.run, normAccDone, ↓reduceIte]
    exact ih (normAccStepFn st)

-- Stage 4C: Build `fPairs` of length `n * k` via `OwnedTabulate`.
private abbrev FPairsIn := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List (ℕ × ℕ)
-- `((n, k, Dπ, mult), (mPos, mNeg), yPairs)`
private def fPairWord (x : FPairsIn) (idx : ℕ) : ℕ × ℕ :=
  let k := x.1.2.1; let Dπ := x.1.2.2.1; let mult := x.1.2.2.2
  let mP := x.2.1.1; let mN := x.2.1.2; let yP := x.2.2
  (mult * skRecenterPos Dπ k mN yP idx, mult * skRecenterNeg Dπ k mP yP idx)
private def fPairLen (x : FPairsIn) : ℕ := x.1.1 * x.1.2.1
private def fPairKeepFn (z : FPairsIn × ℕ) : (FPairsIn × ℕ) × (ℕ × ℕ) := (z, fPairWord z.1 z.2)
private noncomputable def fPairKeepReg :
    VerifiedRegion (fun z : FPairsIn × ℕ => (z, fPairWord z.1 z.2)) :=
  (verified_action(fPairKeepFn)).congr (fun _ => rfl)
private noncomputable def fPairTree : InvariantProgram fPairKeepReg.plan.kernel := .infer _
private noncomputable def fPairBound :
    OutputBound (fun z : FPairsIn × ℕ => (z, fPairWord z.1 z.2)) :=
  Classical.choice (fPairKeepReg.code.outputBound (ht := fPairKeepReg.growth) fPairKeepReg.plan.correct)
private noncomputable def fPairPlan :
    Algorithm (fun x : FPairsIn => (x, (List.range (fPairLen x)).map (fPairWord x))) :=
  OwnedTabulate.plan fPairWord fPairKeepReg.plan fPairLen
private instance : Growth fPairPlan.cost := by
  letI := fPairKeepReg.growth
  change Growth (fun x : FPairsIn =>
    fPairLen x + 1 + OwnedTabulate.traverseWork fPairWord fPairKeepReg.plan fPairLen x)
  unfold OwnedTabulate.traverseWork fPairLen; infer_instance
private noncomputable def fPairTabReg :
    VerifiedRegion (fun x : FPairsIn => (x, (List.range (fPairLen x)).map (fPairWord x))) :=
  VerifiedRegion.ofPlan fPairPlan (compile_invariant_region(
    OwnedTabulate.tree fPairWord fPairKeepReg.plan fPairLen fPairKeepReg.code fPairTree fPairBound))

private theorem fPairTabReg_cost (x : FPairsIn) :
    fPairTabReg.plan.cost x = 6 * (x.1.1 * x.1.2.1) + 4 :=
  ownedTabulate_action_cost fPairLen fPairWord fPairKeepReg.plan (fun _ => rfl) x

-- Copy `MMWUGraph` cleanly (5 lists via `copyNatListRegion`).
private noncomputable def copyMMWUGraphRegion :
    VerifiedRegion (fun g : MMWUGraph => (g, g)) :=
  ((verified_moving_action(fun g : MMWUGraph => (g.1.1, (g.1.2, g.2))))
    |>.thenDo (copyNatListRegion.first (List ℕ × (List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ × List ℕ)) =>
      (z.2.1, (z.1, z.2.2))))
    |>.thenDo (copyNatListRegion.first ((List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)) =>
      (z.2.2.1, (z.2.1, z.1, z.2.2.2))))
    |>.thenDo (copyNatListRegion.first ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      (z.2.2.2.1, (z.2.1, z.2.2.1, z.1, z.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first
      ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ) =>
      (z.2.2.2.2, (z.2.1, z.2.2.1, z.2.2.2.1, z.1))))
    |>.thenDo (copyNatListRegion.first
      ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        (List ℕ × List ℕ) ×
        ((List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      ((((z.2.1.1, z.2.2.1.1), (z.2.2.2.1.1, z.2.2.2.2.1, z.1.1)),
        ((z.2.1.2, z.2.2.1.2), (z.2.2.2.1.2, z.2.2.2.2.2, z.1.2))) : MMWUGraph × MMWUGraph)))).congr
    (fun _ => rfl)

private theorem copyMMWUGraphRegion_cost (g : MMWUGraph) :
    copyMMWUGraphRegion.plan.cost g ≤
      7 * (g.1.1.length + g.1.2.length + g.2.1.length + g.2.2.1.length + g.2.2.2.length) + 30 := by
  dsimp only [copyMMWUGraphRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  rw [copyNatListRegion_cost, copyNatListRegion_cost, copyNatListRegion_cost,
    copyNatListRegion_cost, copyNatListRegion_cost]
  omega

/-- Dummy `QOLFlat` returned when `sketchOutToQolFn` rejects a bad output. -/
def dummyQolFlat : QOLFlat :=
  (((0, 0, 0), (0, 0), (0, 0, 0, 0), (0, 0, 0)), (([], []), ([], [], []), []))

private noncomputable def dummyQolFlatRegion : VerifiedRegion (fun _ : ℕ => dummyQolFlat) :=
  ((verified_moving_action(fun _ : ℕ => (0, 0)))
    |>.thenDo (zerosRegion.first ℕ)
    |>.thenDo (verified_moving_action(fun z : List ℕ × ℕ => (0, z.1)))
    |>.thenDo (zerosRegion.first (List ℕ))
    |>.thenDo (verified_moving_action(fun z : List ℕ × List ℕ => (0, z)))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action(fun z : List ℕ × (List ℕ × List ℕ) => (0, z)))
    |>.thenDo (zerosRegion.first (List ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z : List ℕ × (List ℕ × (List ℕ × List ℕ)) => (0, z)))
    |>.thenDo (zerosRegion.first (List ℕ × (List ℕ × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action(fun z :
        List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ))) => (0, z)))
    |>.thenDo (emptyPairsRegion.first (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))))
    |>.thenDo (verified_moving_action(fun z :
        List (ℕ × ℕ) × (List ℕ × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) =>
      ((((0, 0, 0), (0, 0), (0, 0, 0, 0), (0, 0, 0)),
        ((z.2.2.2.2.2, z.2.2.2.2.1), (z.2.2.2.1, z.2.2.1, z.2.1), z.1)) : QOLFlat)))).congr
    (fun _ => rfl)

private theorem dummyQolFlatRegion_cost (x : ℕ) : dummyQolFlatRegion.plan.cost x ≤ 45 := by
  dsimp only [dummyQolFlatRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have hz : zerosRegion.plan.cost 0 = 6 * 0 + 5 := zerosRegion_cost 0
  rw [hz, emptyPairsRegion_cost]
  omega

/-- Pure re-center + `Nat.sqrt` normalization converting `(MMWUParams, Output)` into
`(MMWUParams, (ok, k, QOLFlat))` where `ok = 1` iff `y.1 = 1 ∧ 1 ≤ k ∧ k ≤ kCap ∧ 0 < sInt`. -/
def sketchOutToQolKeepFn (p : MMWUParams × Output) : MMWUParams × (ℕ × ℕ × QOLFlat) :=
  let sc := p.1.1; let g := p.1.2; let y := p.2
  let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1; let Dπ := sc.1.1.2.2.2
  let σN := sc.1.2.1; let σD := sc.1.2.2.1; let εD := sc.1.2.2.2.1
  let κN := sc.2.1.1; let κD := sc.2.1.2.1; let kCap := sc.2.2.1
  let k := (y.2.2.1.getD 0 (0, 0)).1
  if y.1 = 1 ∧ 1 ≤ k ∧ k ≤ kCap then
    let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
      ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, y.2.2.2))
    let mP := mSt.2.1.1; let mN := mSt.2.1.2
    let sInt := (Countdown.output normAccRem normAccDone normAccStepFn
      ((n * k, 0, k, Dπ, 0), (g.2.1, mP, mN), y.2.2.2)).1.2.2.2.2
    if 0 < sInt then
      let Df := Nat.sqrt ((64 * εD) * (64 * εD) * Dπ * sInt)
      let mult := 64 * εD * Dπ
      let fPairs := (List.range (n * k)).map (fPairWord ((n, k, Dπ, mult), (mP, mN), y.2.2.2))
      (p.1, (1, k, (((n, m, k), (U, Dπ), (σN, σD, 1, εD), (κN, κD, Df)), (g.1, g.2, fPairs))))
    else (p.1, (0, 0, dummyQolFlat))
  else (p.1, (0, 0, dummyQolFlat))

private theorem sketchOutToQolKeepFn_fst (p : MMWUParams × Output) :
    (sketchOutToQolKeepFn p).1 = p.1 := by
  unfold sketchOutToQolKeepFn; dsimp only; split_ifs <;> rfl

private abbrev SkGuardIn := ℕ × (MMWUParams × Output)

private def skGuardTest (z : SkGuardIn) : Prop :=
  z.2.2.1 = 1 ∧ 1 ≤ z.1 ∧ z.1 ≤ z.2.1.1.2.2.1

private instance : DecidablePred skGuardTest := fun z => by unfold skGuardTest; infer_instance

private noncomputable def skGuardProbe : CheckedProbe skGuardTest :=
  compile_checked_probe(skGuardTest)

private noncomputable def skToQolFailReg :
    VerifiedRegion (fun z : SkGuardIn => (z.2.1, (0, 0, dummyQolFlat))) :=
  ((verified_moving_action(fun z : SkGuardIn => (0, z.2.1)))
    |>.thenDo (dummyQolFlatRegion.first MMWUParams)
    |>.thenDo (verified_moving_action(fun z : QOLFlat × MMWUParams => (z.2, (0, 0, z.1))))).congr
    (fun _ => rfl)

private abbrev QolMidSt := (MMWUParams × ℕ × ℕ) × (List ℕ × List ℕ) × List (ℕ × ℕ)
-- `((params, k, sInt), (mPos, mNeg), yPairs)`

private noncomputable def skToQolMidReg :
    VerifiedRegion (fun p : MMWUParams × Output =>
      let sc := p.1.1; let g := p.1.2; let y := p.2
      let n := sc.1.1.1; let Dπ := sc.1.1.2.2.2; let k := (y.2.2.1.getD 0 (0, 0)).1
      let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
        ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, y.2.2.2))
      let sInt := (Countdown.output normAccRem normAccDone normAccStepFn
        ((n * k, 0, k, Dπ, 0), (g.2.1, mSt.2.1.1, mSt.2.1.2), y.2.2.2)).1.2.2.2.2
      (((p.1, k, sInt), (mSt.2.1.1, mSt.2.1.2), y.2.2.2) : QolMidSt)) :=
  ((verified_moving_action(fun p : MMWUParams × Output =>
      let k := (p.2.2.2.1.getD 0 (0, 0)).1
      (k, (k, p.1.1, p.1.2, p.2.2.2.2))))
    |>.thenDo (zerosRegion.first (ℕ × MMWUScalars × MMWUGraph × List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        List ℕ × (ℕ × MMWUScalars × MMWUGraph × List (ℕ × ℕ)) =>
      (z.2.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × (ℕ × MMWUScalars × MMWUGraph × List (ℕ × ℕ))))
    |>.thenDo (verified_moving_action(fun z :
        List ℕ × (List ℕ × (ℕ × MMWUScalars × MMWUGraph × List (ℕ × ℕ))) =>
      let mN := z.1; let mP := z.2.1; let k := z.2.2.1
      let sc := z.2.2.2.1; let g := z.2.2.2.2.1; let yP := z.2.2.2.2.2
      ((((sc.1.1.1 * k, 0, k), (mP, mN), (g.2.1, yP)) : MeanAccSt),
        (k, sc, g.1, g.2.2))))
    |>.thenDo (meanAccLoopReg.first (ℕ × MMWUScalars × (List ℕ × List ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        MeanAccSt × (ℕ × MMWUScalars × (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      let mSt := z.1; let k := z.2.1; let sc := z.2.2.1
      ((((sc.1.1.1 * k, 0, k, sc.1.1.2.2.2, 0), (mSt.2.2.1, mSt.2.1.1, mSt.2.1.2), mSt.2.2.2) :
          NormAccSt),
        (k, sc, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (normAccLoopReg.first (ℕ × MMWUScalars × (List ℕ × List ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        NormAccSt × (ℕ × MMWUScalars × (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      let nSt := z.1; let k := z.2.1; let sc := z.2.2.1
      let g : MMWUGraph := (z.2.2.2.1, (nSt.2.1.1, z.2.2.2.2))
      ((((sc, g), k, nSt.1.2.2.2.2), (nSt.2.1.2.1, nSt.2.1.2.2), nSt.2.2) : QolMidSt)))).congr
    (fun p => by
      dsimp only
      set k := (p.2.2.2.1.getD 0 (0, 0)).1
      set mStIn : MeanAccSt :=
        ((p.1.1.1.1.1 * k, 0, k), (List.replicate k 0, List.replicate k 0), (p.1.2.2.1, p.2.2.2.2))
      have hm := meanAccLoop_preserves mStIn
      have hm1 : (Countdown.output meanAccRem meanAccDone meanAccStepFn mStIn).2.2.1 = p.1.2.2.1 :=
        congrArg Prod.fst hm
      have hm2 : (Countdown.output meanAccRem meanAccDone meanAccStepFn mStIn).2.2.2 = p.2.2.2.2 :=
        congrArg Prod.snd hm
      set mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn mStIn
      rw [hm1, hm2]
      set nStIn : NormAccSt :=
        ((p.1.1.1.1.1 * k, 0, k, p.1.1.1.1.2.2.2, 0), (p.1.2.2.1, mSt.2.1.1, mSt.2.1.2), p.2.2.2.2)
      have hn := normAccLoop_preserves nStIn
      have hn1 : (Countdown.output normAccRem normAccDone normAccStepFn nStIn).2.1.1 = p.1.2.2.1 :=
        congrArg (fun x => x.1.1) hn
      have hn2 : (Countdown.output normAccRem normAccDone normAccStepFn nStIn).2.1.2.1 = mSt.2.1.1 :=
        congrArg (fun x => x.1.2.1) hn
      have hn3 : (Countdown.output normAccRem normAccDone normAccStepFn nStIn).2.1.2.2 = mSt.2.1.2 :=
        congrArg (fun x => x.1.2.2) hn
      have hn4 : (Countdown.output normAccRem normAccDone normAccStepFn nStIn).2.2 = p.2.2.2.2 :=
        congrArg Prod.snd hn
      rw [hn1, hn2, hn3, hn4])

private def sIntPosTest (q : QolMidSt) : Prop := 0 < q.1.2.2
private instance : DecidablePred sIntPosTest := fun q => by unfold sIntPosTest; infer_instance
private noncomputable def sIntPosProbe : CheckedProbe sIntPosTest :=
  compile_checked_probe(sIntPosTest)

private noncomputable def skToQolBuildReg :
    VerifiedRegion (fun q : QolMidSt =>
      let sc := q.1.1.1; let g := q.1.1.2; let k := q.1.2.1; let sInt := q.1.2.2
      let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1; let Dπ := sc.1.1.2.2.2
      let σN := sc.1.2.1; let σD := sc.1.2.2.1; let εD := sc.1.2.2.2.1
      let κN := sc.2.1.1; let κD := sc.2.1.2.1
      let Df := Nat.sqrt ((64 * εD) * (64 * εD) * Dπ * sInt)
      let mult := 64 * εD * Dπ
      let fPairs := (List.range (n * k)).map (fPairWord ((n, k, Dπ, mult), q.2.1, q.2.2))
      (q.1.1, (1, k, (((n, m, k), (U, Dπ), (σN, σD, 1, εD), (κN, κD, Df)), (g.1, g.2, fPairs))))) :=
  ((verified_moving_action(fun q : QolMidSt =>
      let sc := q.1.1.1; let Dπ := sc.1.1.2.2.2; let εD := sc.1.2.2.2.1; let sInt := q.1.2.2
      ((64 * εD) * (64 * εD) * Dπ * sInt, q)))
    |>.thenDo (natSqrtRegion.first QolMidSt)
    |>.thenDo (verified_moving_action(fun z : ℕ × QolMidSt =>
      let Df := z.1; let q := z.2; let sc := q.1.1.1; let k := q.1.2.1
      let n := sc.1.1.1; let Dπ := sc.1.1.2.2.2; let εD := sc.1.2.2.2.1
      ((((n, k, Dπ, 64 * εD * Dπ), q.2.1, q.2.2) : FPairsIn), (Df, k, q.1.1))))
    |>.thenDo (fPairTabReg.first (ℕ × ℕ × MMWUParams))
    |>.thenDo (verified_moving_action(fun z : (FPairsIn × List (ℕ × ℕ)) × (ℕ × ℕ × MMWUParams) =>
      (z.2.2.2.2, (z.1.2, z.2.1, z.2.2.1, z.2.2.2.1))))
    |>.thenDo (copyMMWUGraphRegion.first (List (ℕ × ℕ) × ℕ × ℕ × MMWUScalars))
    |>.thenDo (verified_moving_action(fun z : (MMWUGraph × MMWUGraph) × (List (ℕ × ℕ) × ℕ × ℕ × MMWUScalars) =>
      let g1 := z.1.1; let g2 := z.1.2; let fPairs := z.2.1; let Df := z.2.2.1
      let k := z.2.2.2.1; let sc := z.2.2.2.2
      let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1; let Dπ := sc.1.1.2.2.2
      let σN := sc.1.2.1; let σD := sc.1.2.2.1; let εD := sc.1.2.2.2.1
      let κN := sc.2.1.1; let κD := sc.2.1.2.1
      ((sc, g1), (1, k, (((n, m, k), (U, Dπ), (σN, σD, 1, εD), (κN, κD, Df)), (g2.1, g2.2, fPairs))))))).congr (fun _ => rfl)

private noncomputable def skToQolZeroReg :
    VerifiedRegion (fun q : QolMidSt => (q.1.1, (0, 0, dummyQolFlat))) :=
  ((verified_moving_action(fun q : QolMidSt => (0, q.1.1)))
    |>.thenDo (dummyQolFlatRegion.first MMWUParams)
    |>.thenDo (verified_moving_action(fun z : QOLFlat × MMWUParams => (z.2, (0, 0, z.1))))).congr
    (fun _ => rfl)

private noncomputable def skToQolOkReg :
    VerifiedRegion (fun z : SkGuardIn =>
      let p := z.2; let sc := p.1.1; let g := p.1.2; let y := p.2
      let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1; let Dπ := sc.1.1.2.2.2
      let σN := sc.1.2.1; let σD := sc.1.2.2.1; let εD := sc.1.2.2.2.1
      let κN := sc.2.1.1; let κD := sc.2.1.2.1; let k := (y.2.2.1.getD 0 (0, 0)).1
      let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
        ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, y.2.2.2))
      let sInt := (Countdown.output normAccRem normAccDone normAccStepFn
        ((n * k, 0, k, Dπ, 0), (g.2.1, mSt.2.1.1, mSt.2.1.2), y.2.2.2)).1.2.2.2.2
      if 0 < sInt then
        let Df := Nat.sqrt ((64 * εD) * (64 * εD) * Dπ * sInt)
        let mult := 64 * εD * Dπ
        let fPairs := (List.range (n * k)).map
          (fPairWord ((n, k, Dπ, mult), (mSt.2.1.1, mSt.2.1.2), y.2.2.2))
        (p.1, (1, k, (((n, m, k), (U, Dπ), (σN, σD, 1, εD), (κN, κD, Df)), (g.1, g.2, fPairs))))
      else (p.1, (0, 0, dummyQolFlat))) :=
  ((verified_moving_action(fun z : SkGuardIn => z.2))
    |>.thenDo skToQolMidReg
    |>.thenDo (VerifiedRegion.branch sIntPosTest sIntPosProbe skToQolBuildReg skToQolZeroReg)).congr
    (fun z => by unfold sIntPosTest; dsimp only; split_ifs <;> rfl)

/-- Compiled unconditional re-centering + `Nat.sqrt` normalization region. -/
noncomputable def sketchOutToQolKeepRegion : VerifiedRegion sketchOutToQolKeepFn :=
  ((verified_moving_action(fun p : MMWUParams × Output => ((p.2.2.2.1.getD 0 (0, 0)).1, p)))
    |>.thenDo (VerifiedRegion.branch skGuardTest skGuardProbe skToQolOkReg skToQolFailReg)).congr
    (fun p => by unfold sketchOutToQolKeepFn skGuardTest; dsimp only; split_ifs <;> rfl)

theorem sketchOutToQolKeepRegion_cost (p : MMWUParams × Output) :
    let sc := p.1.1; let g := p.1.2; let y := p.2
    let n := sc.1.1.1; let Dπ := sc.1.1.2.2.2; let εD := sc.1.2.2.2.1
    let k := (y.2.2.1.getD 0 (0, 0)).1
    let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
      ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, y.2.2.2))
    let sInt := (Countdown.output normAccRem normAccDone normAccStepFn
      ((n * k, 0, k, Dπ, 0), (g.2.1, mSt.2.1.1, mSt.2.1.2), y.2.2.2)).1.2.2.2.2
    let gLen := g.1.1.length + g.1.2.length + g.2.1.length + g.2.2.1.length + g.2.2.2.length
    sketchOutToQolKeepRegion.plan.cost p ≤
      if y.1 = 1 ∧ 1 ≤ k ∧ k ≤ sc.2.2.1 then
        12 * (n * k) + 12 * k + 7 * gLen +
          12 * Nat.clog 2 ((64 * εD) * (64 * εD) * Dπ * sInt + 1) + 125
      else 52 := by
  intro sc g y n Dπ εD k mSt sInt gLen
  dsimp only [sketchOutToQolKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  unfold skGuardTest; dsimp only
  split_ifs with hg
  · dsimp only [skToQolOkReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
    have hmid : skToQolMidReg.plan.cost p ≤ 6 * (n * k) + 12 * k + 25 := by
      dsimp only [skToQolMidReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, VerifiedRegion.action_cost]
      have hz : zerosRegion.plan.cost k = 6 * k + 5 := zerosRegion_cost k
      have h1 := meanAccLoopReg_cost ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, y.2.2.2))
      have h2 := normAccLoopReg_cost ((n * k, 0, k, Dπ, 0), (mSt.2.2.1, mSt.2.1.1, mSt.2.1.2), mSt.2.2.2)
      dsimp only [sc, g, y, n, Dπ, k, mSt] at hz h1 h2 ⊢
      omega
    unfold sIntPosTest; dsimp only
    split_ifs with hs
    · have hbuild : skToQolBuildReg.plan.cost (((p.1, k, sInt), (mSt.2.1.1, mSt.2.1.2), y.2.2.2)) ≤
          6 * (n * k) + 7 * gLen + 12 * Nat.clog 2 ((64 * εD) * (64 * εD) * Dπ * sInt + 1) + 92 := by
        dsimp only [skToQolBuildReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
          VerifiedRegion.first_cost, VerifiedRegion.action_cost]
        have hsq := natSqrtRegion_cost_clog ((64 * εD) * (64 * εD) * Dπ * sInt)
        have hfp := fPairTabReg_cost ((n, k, Dπ, 64 * εD * Dπ), (mSt.2.1.1, mSt.2.1.2), y.2.2.2)
        have hcg := copyMMWUGraphRegion_cost g
        dsimp only [sc, g, y, n, Dπ, εD, k, mSt, sInt, gLen] at hsq hfp hcg ⊢
        omega
      dsimp only [sc, g, y, n, Dπ, εD, k, mSt, sInt, gLen] at hmid hbuild ⊢
      omega
    · dsimp only [skToQolZeroReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, VerifiedRegion.action_cost]
      have hdq := dummyQolFlatRegion_cost 0
      omega
  · dsimp only [skToQolFailReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have hdq := dummyQolFlatRegion_cost 0
    omega

theorem normAcc_of_meanAcc_eq_skNormSqInt (n k Dπ : ℕ) (hk : 1 ≤ k)
    (piL : List ℕ) (yP : List (ℕ × ℕ)) :
    let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
      ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (piL, yP))
    (Countdown.output normAccRem normAccDone normAccStepFn
      ((n * k, 0, k, Dπ, 0), (piL, mSt.2.1.1, mSt.2.1.2), yP)).1.2.2.2.2 =
      skNormSqInt n k Dπ piL ((List.range k).map (skMeanPos n k piL yP))
        ((List.range k).map (skMeanNeg n k piL yP)) yP := by
  intro mSt
  have hm := meanAccLoop_spec n k hk piL yP
  dsimp only at hm
  dsimp only [mSt]; rw [hm.1, hm.2, normAccLoop_spec]

/-- Exact equality between `sketchOutToQolKeepFn` and `(recenterNormQolQuery ...).toFlat`. -/
theorem sketchOutToQolKeepFn_eq (d : DirectedSpectralData) (sc : MMWUScalars) (y : Output)
    (h_n : sc.1.1.1 = d.n) (h_m : sc.1.1.2.1 = d.m) (h_U : sc.1.1.2.2.1 = d.U)
    (h_Dπ : sc.1.1.2.2.2 = d.piTotal) (h_εD : sc.1.2.2.2.1 = solveEps0Den d.U d.eps)
    (h_κN : sc.2.1.1 = solveEffKappaNum d) (h_κD : sc.2.1.2.1 = solveEffKappaDen d)
    (hg : y.1 = 1 ∧ 1 ≤ (y.2.2.1.getD 0 (0, 0)).1 ∧ (y.2.2.1.getD 0 (0, 0)).1 ≤ sc.2.2.1) :
    let g : MMWUGraph := ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
      (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))
    let k := (y.2.2.1.getD 0 (0, 0)).1
    let piL := List.ofFn d.piNum
    let mP := (List.range k).map (skMeanPos d.n k piL y.2.2.2)
    let mN := (List.range k).map (skMeanNeg d.n k piL y.2.2.2)
    let sInt := skNormSqInt d.n k d.piTotal piL mP mN y.2.2.2
    sketchOutToQolKeepFn ((sc, g), y) =
      if 0 < sInt then
        ((sc, g), (1, k, (recenterNormQolQuery d sc.1.2.1 sc.1.2.2.1 k y.2.2.2).toFlat))
      else ((sc, g), (0, 0, dummyQolFlat)) := by
  intro g k piL mP mN sInt
  unfold sketchOutToQolKeepFn
  dsimp only
  rw [if_pos hg, h_n, h_m, h_U, h_Dπ, h_εD, h_κN, h_κD]
  have hm := meanAccLoop_spec d.n k hg.2.1 piL y.2.2.2
  dsimp only at hm
  rw [hm.1, hm.2, normAccLoop_spec]
  split_ifs with hs
  · congr 3
    unfold QOLQuery.toFlat recenterNormQolQuery
    dsimp only [g]
    congr 3
    apply List.ext_getElem (by dsimp only [k]; simp)
    intro idx hi1 _
    have hilt : idx < d.n * k := by dsimp only [k] at hi1 ⊢; simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    have hk0 : 0 < k := hg.2.1
    have hdiv : idx / k < d.n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hilt)
    have hmod : idx % k < k := Nat.mod_lt _ hk0
    rw [dif_pos ⟨hdiv, hmod⟩]
    have hre : (idx / k) * k + idx % k = idx := by rw [mul_comm]; exact Nat.div_add_mod idx k
    dsimp only [k, piL] at hre ⊢
    simp only [fPairWord, hre]
  · rfl

/-! ## 5. Clamped Downward History Snapping (`snapHistRegion`) & Witness-Cap Check (`witCheckRegion`) -/

private abbrev SnapLoopSt := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
-- `((rem, idx, baseOff, Dhist, den, cap), (srcL, dstHist))`

private def snapLoopRem (s : SnapLoopSt) : ℕ := s.1.1
private def snapLoopDone (_ : SnapLoopSt) : ℕ := 0
private def snapLoopStepFn (s : SnapLoopSt) : SnapLoopSt :=
  let rem := s.1.1; let idx := s.1.2.1; let off := s.1.2.2.1
  let Dh := s.1.2.2.2.1; let den := s.1.2.2.2.2.1; let cap := s.1.2.2.2.2.2
  let v := snapClamped (s.2.1.getD idx 0) Dh den cap
  ((rem - 1, idx + 1, off, Dh, den, cap), (s.2.1, s.2.2.set (off + idx) v))

private noncomputable def snapLoopStepReg : VerifiedRegion snapLoopStepFn :=
  verified_action(snapLoopStepFn)
private noncomputable def snapLoopProbe : CheckedProbe (Countdown.more snapLoopRem snapLoopDone) :=
  compile_checked_probe(Countdown.more snapLoopRem snapLoopDone)

private def snapLoopBound : IterationBound (Kernel.call snapLoopStepFn snapLoopStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m i s :=
    0 < m ∧ SizeOK (m + i) s.1.1 ∧ SizeOK (m + i) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h12221, h122221, h122222, h21, h22⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hoff, hDh, hden, hcap, hsrc, hdst⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hcapv := SizeOK.nat_iff.mp hcap
    have hv : snapClamped (s.2.1.getD s.1.2.1 0) s.1.2.2.2.1 s.1.2.2.2.2.1 s.1.2.2.2.2.2 < m := by
      unfold snapClamped; dsimp only; split_ifs <;> omega
    unfold snapLoopStepFn; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hoff, hDh, hden, hcap,
      hsrc, SizeOK.set hdst (SizeOK.nat_iff.mpr hv)⟩
  fits := by
    intro m i s _ hst
    obtain ⟨_, hrem, hidx, hoff, hDh, hden, hcap, hsrc, hdst⟩ := hst
    change SizeOK (m + 2 * i) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hoff.widen (by omega), SizeOK.pair_iff.mpr ⟨hDh.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hden.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hsrc.widen (by omega), hdst.widen (by omega)⟩⟩

private instance : Growth snapLoopRem := by unfold snapLoopRem; infer_instance
private noncomputable def snapLoopReg :
    VerifiedRegion (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn) :=
  VerifiedRegion.countdown snapLoopRem snapLoopDone snapLoopStepFn snapLoopStepReg snapLoopProbe
    (fun _ _ => rfl) snapLoopBound

private theorem snapLoopReg_cost (s : SnapLoopSt) :
    snapLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' snapLoopDone snapLoopStepFn s.1.1 s

private theorem snapLoop_spec (off Dh den cap : ℕ) (src : List ℕ) :
    ∀ (rem idx : ℕ) (dst : List ℕ),
      let out := (Countdown.run snapLoopDone snapLoopStepFn rem
        ((rem, idx, off, Dh, den, cap), (src, dst))).2.2
      out.length = dst.length ∧
      (∀ p, p < off + idx ∨ off + idx + rem ≤ p → out.getD p 0 = dst.getD p 0) ∧
      (∀ r < rem, off + idx + r < dst.length →
        out.getD (off + idx + r) 0 = snapClamped (src.getD (idx + r) 0) Dh den cap) ∧
      (∀ p, (∀ q, dst.getD q 0 ≤ cap) → out.getD p 0 ≤ cap) := by
  intro rem
  induction rem with
  | zero =>
    intro idx dst
    dsimp only [Countdown.run]
    exact ⟨rfl, fun _ _ => rfl, fun _ hr => by omega, fun p h => h p⟩
  | succ rem ih =>
    intro idx dst
    simp only [Countdown.run, snapLoopDone, ↓reduceIte, snapLoopStepFn, Nat.add_sub_cancel]
    set v0 := snapClamped (src.getD idx 0) Dh den cap
    have hv0 : v0 ≤ cap := by unfold v0 snapClamped; dsimp only; split_ifs <;> omega
    have hih := ih (idx + 1) (dst.set (off + idx) v0)
    refine ⟨by simpa [List.length_set] using hih.1, ?_, ?_, ?_⟩
    · intro p hp
      have hne : off + idx ≠ p := by omega
      rw [hih.2.1 p (by omega), List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
        ← List.getD_eq_getElem?_getD]
    · intro r hr hlt
      cases r with
      | zero =>
        simp only [Nat.add_zero]
        rw [hih.2.1 (off + idx) (by omega),
          List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
      | succ r' =>
        have h1 : off + idx + (r' + 1) = off + (idx + 1) + r' := by omega
        have h2 : idx + (r' + 1) = idx + 1 + r' := by omega
        rw [h1, h2]
        exact hih.2.2.1 r' (by omega) (by simp; omega)
    · intro p hall
      refine hih.2.2.2 p fun q => ?_
      by_cases hq : q = off + idx
      · subst hq
        by_cases hlt : off + idx < dst.length
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_set_self]; exact hv0
        · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hq),
          ← List.getD_eq_getElem?_getD]
        exact hall q

-- Witness-cap validator: checks `den ≤ witCap ∧ witPairs.length = n * k ∧ ∀ p ∈ witPairs, p.1 ≤ witCap ∧ p.2 ≤ witCap`.
private abbrev WitChkSt := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)
-- `((rem, idx, witCap, ok), witPairs)`

private def witChkRem (s : WitChkSt) : ℕ := s.1.1
private def witChkDone (_ : WitChkSt) : ℕ := 0
private def witChkStepFn (s : WitChkSt) : WitChkSt :=
  let rem := s.1.1; let idx := s.1.2.1; let cap := s.1.2.2.1; let ok := s.1.2.2.2
  let pr := s.2.getD idx (0, 0)
  let ok' := if ok = 1 ∧ pr.1 ≤ cap ∧ pr.2 ≤ cap then 1 else 0
  ((rem - 1, idx + 1, cap, ok'), s.2)

private noncomputable def witChkStepReg : VerifiedRegion witChkStepFn :=
  verified_action(witChkStepFn)
private noncomputable def witChkProbe : CheckedProbe (Countdown.more witChkRem witChkDone) :=
  compile_checked_probe(Countdown.more witChkRem witChkDone)

private def witChkBound : IterationBound (Kernel.call witChkStepFn witChkStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m i s :=
    0 < m ∧ SizeOK (m + i) s.1.1 ∧ SizeOK (m + i) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK (m + i) s.1.2.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, by simpa using h1222, h2⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hcap, _, hL⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    unfold witChkStepFn; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hcap,
      SizeOK.nat_iff.mpr (by split_ifs <;> omega), hL⟩
  fits := by
    intro m i s _ hst
    obtain ⟨_, hrem, hidx, hcap, hok, hL⟩ := hst
    change SizeOK (m + 2 * i) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcap.widen (by omega), hok.widen (by omega)⟩⟩⟩,
       hL.widen (by omega)⟩

private instance : Growth witChkRem := by unfold witChkRem; infer_instance
private noncomputable def witChkLoopReg :
    VerifiedRegion (Countdown.output witChkRem witChkDone witChkStepFn) :=
  VerifiedRegion.countdown witChkRem witChkDone witChkStepFn witChkStepReg witChkProbe
    (fun _ _ => rfl) witChkBound

private theorem witChkLoopReg_cost (s : WitChkSt) :
    witChkLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' witChkDone witChkStepFn s.1.1 s

private theorem witChkLoop_snd (s : WitChkSt) :
    (Countdown.output witChkRem witChkDone witChkStepFn s).2 = s.2 := by
  suffices h : ∀ (rem : ℕ) (st : WitChkSt),
      (Countdown.run witChkDone witChkStepFn rem st).2 = st.2 from h _ s
  intro rem
  induction rem with
  | zero => intro st; rfl
  | succ rem ih =>
    intro st
    simp only [Countdown.run, witChkDone, ↓reduceIte]
    exact ih (witChkStepFn st)

/-! ## 6. Single-`σ` MMWU Loop (`mmwuStepRegion` & `mmwuCheckRegion`) -/

/-- State of the compiled MMWU `Countdown` loop:
`((rem, t, status, tapeOff), wit, (xHist, dHist), (params, xs))`
where `status = 0` (running), `1` (found Outcome 2 witness), `2` (failed). -/
abbrev MMWUState :=
  (ℕ × ℕ × ℕ × ℕ) × MMWUWit × (List ℕ × List ℕ) × (MMWUParams × List ℕ)

def mmwuRem (s : MMWUState) : ℕ := s.1.1
def mmwuDone (s : MMWUState) : ℕ := if s.1.2.2.1 = 0 then 0 else 1

/-- Pure single-round MMWU step function. -/
def mmwuStepFn (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (s : MMWUState) : MMWUState :=
  let rem := s.1.1; let t := s.1.2.1; let st := s.1.2.2.1; let off := s.1.2.2.2
  let wit := s.2.1; let xH := s.2.2.1.1; let dH := s.2.2.1.2
  let par := s.2.2.2.1; let xs := s.2.2.2.2
  if st = 0 then
    let sc := par.1; let g := par.2
    let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1
    let Dh := sc.2.1.2.2.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1; let wCap := sc.2.2.2.2.2
    let rawSk := (emitSketchKeepFn ((sc, t), (g, xH, dH))).2
    let slSk := mmwuSliceBitsFn ((off, skSl), xs)
    let ySk := skRun (rawSk, slSk)
    let qRes := (sketchOutToQolKeepFn (par, ySk)).2
    if qRes.1 = 1 then
      let k := qRes.2.1; let qFlat := qRes.2.2
      let slQ := mmwuSliceBitsFn ((off + skSl, qolSl), xs)
      let qOut := qolRun (qFlat, slQ)
      if qOut.1.1 = 1 ∧ qOut.1.2.1 = 2 then
        let initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ wCap ∧ qOut.2.2.2.length = n * k then 1 else 0
        let chkOk := (Countdown.output witChkRem witChkDone witChkStepFn
          ((n * k, 0, wCap, initOk), qOut.2.2.2)).1.2.2.2
        if chkOk = 1 then
          ((rem - 1, t, 1, off + skSl + qolSl), ((k, qOut.1.2.2), qOut.2.2.2), (xH, dH), (par, xs))
        else
          ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))
      else if qOut.1.1 = 1 ∧ qOut.1.2.1 = 1 ∧ 0 < qOut.1.2.2 then
        let xCap := Dh * ((n + m) * U)
        let xH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
          ((m, 0, t * m, Dh, qOut.1.2.2, xCap), (qOut.2.1, xH))).2.2
        let dH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
          ((n, 0, t * n, Dh, qOut.1.2.2, Dh), (qOut.2.2.1, dH))).2.2
        ((rem - 1, t + 1, 0, off + skSl + qolSl), wit, (xH', dH'), (par, xs))
      else
        ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))
    else
      ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))
  else s

-- Decompose `mmwuStepRegion` into 4 tiny stages (each ≤ 4 `.thenDo`s)!
private abbrev StepS1Out := (ℕ × ℕ × QOLFlat) × MMWUState
private abbrev StepS2Out := QOLOut × (ℕ × MMWUState)

private noncomputable def mmwuStepS1aReg :
    VerifiedRegion (fun s : MMWUState =>
      let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2; let xs := s.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2))).2
      let slSk := mmwuSliceBitsFn ((s.1.2.2.2, sc.2.2.2.1), xs)
      ((rawSk, slSk), (s.1, s.2.1, ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2)), xs))) :=
  ((verified_moving_action(fun s : MMWUState =>
      ((((s.2.2.2.1.1, s.1.2.1), (s.2.2.2.1.2, s.2.2.1.1, s.2.2.1.2)) : SkEmitIn),
        (s.1, s.2.1, s.2.2.2.2))))
    |>.thenDo (emitSketchKeepRegion.first ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (SkEmitIn × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ) =>
      let eIn := z.1.1; let rawSk := z.1.2; let ctrl := z.2.1; let wit := z.2.2.1; let xs := z.2.2.2
      (((ctrl.2.2.2, eIn.1.1.2.2.2.1), xs), (rawSk, ctrl, wit, eIn))))
    |>.thenDo (mmwuSliceBitsKeepRegion.first (List ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × SkEmitIn))
    |>.thenDo (verified_moving_action(fun z :
        (((ℕ × ℕ) × List ℕ) × List ℕ) × (List ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × SkEmitIn) =>
      let xs := z.1.1.2; let slSk := z.1.2; let rawSk := z.2.1; let ctrl := z.2.2.1
      let wit := z.2.2.2.1; let eIn := z.2.2.2.2
      ((rawSk, slSk), (ctrl, wit, eIn, xs))))).congr (fun _ => rfl)

private noncomputable def mmwuStepS1bReg {skRun : List ℕ × List ℕ → Output}
    (skReg : VerifiedRegion skRun) :
    VerifiedRegion (fun z :
        (List ℕ × List ℕ) × ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × SkEmitIn × List ℕ) =>
      let ySk := skRun z.1
      let ctrl := z.2.1; let wit := z.2.2.1; let eIn := z.2.2.2.1; let xs := z.2.2.2.2
      (((sketchOutToQolKeepFn ((eIn.1.1, eIn.2.1), ySk)).2,
        (ctrl, wit, eIn.2.2, ((eIn.1.1, eIn.2.1), xs))) : StepS1Out)) :=
  ((skReg.first ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × SkEmitIn × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        Output × ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × SkEmitIn × List ℕ) =>
      let ySk := z.1; let ctrl := z.2.1; let wit := z.2.2.1; let eIn := z.2.2.2.1; let xs := z.2.2.2.2
      (((eIn.1.1, eIn.2.1), ySk), (ctrl, wit, eIn.2.2, xs))))
    |>.thenDo (sketchOutToQolKeepRegion.first
      ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × (List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action(fun z :
        (MMWUParams × (ℕ × ℕ × QOLFlat)) ×
        ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × (List ℕ × List ℕ) × List ℕ) =>
      let par := z.1.1; let qRes := z.1.2; let ctrl := z.2.1; let wit := z.2.2.1
      let hists := z.2.2.2.1; let xs := z.2.2.2.2
      ((qRes, (ctrl, wit, hists, (par, xs))) : StepS1Out)))).congr (fun z => by
        dsimp only; rw [sketchOutToQolKeepFn_fst])

private noncomputable def mmwuStepS1Reg {skRun : List ℕ × List ℕ → Output}
    (skReg : VerifiedRegion skRun) :
    VerifiedRegion (fun s : MMWUState =>
      let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2; let xs := s.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2))).2
      let slSk := mmwuSliceBitsFn ((s.1.2.2.2, sc.2.2.2.1), xs)
      let ySk := skRun (rawSk, slSk)
      (((sketchOutToQolKeepFn (s.2.2.2.1, ySk)).2, s) : StepS1Out)) :=
  (mmwuStepS1aReg.thenDo (mmwuStepS1bReg skReg)).congr (fun _ => rfl)

private def s1OkTest (z : StepS1Out) : Prop := z.1.1 = 1
private instance : DecidablePred s1OkTest := fun z => by unfold s1OkTest; infer_instance
private noncomputable def s1OkProbe : CheckedProbe s1OkTest := compile_checked_probe(s1OkTest)

private noncomputable def mmwuStepFail1Reg :
    VerifiedRegion (fun z : StepS1Out =>
      let s := z.2; let sc := s.2.2.2.1.1
      (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1), s.2.1, s.2.2.1, s.2.2.2) : MMWUState)) :=
  verified_moving_action(fun z : StepS1Out =>
    let s := z.2; let sc := s.2.2.2.1.1
    (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1), s.2.1, s.2.2.1, s.2.2.2) : MMWUState))

private noncomputable def mmwuStepS2Reg {qolRun : QOLFlat × List ℕ → QOLOut}
    (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (fun z : StepS1Out =>
      let s := z.2; let sc := s.2.2.2.1.1; let xs := s.2.2.2.2
      let slQ := mmwuSliceBitsFn ((s.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), xs)
      ((qolRun (z.1.2.2, slQ), (z.1.2.1, s)) : StepS2Out)) :=
  ((verified_moving_action(fun z : StepS1Out =>
      let s := z.2; let sc := s.2.2.2.1.1
      (((s.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), s.2.2.2.2), (z.1.2.2, z.1.2.1, s.1, s.2.1, s.2.2.1, s.2.2.2.1))))
    |>.thenDo (mmwuSliceBitsKeepRegion.first (QOLFlat × ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × (List ℕ × List ℕ) × MMWUParams))
    |>.thenDo (verified_moving_action(fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (QOLFlat × ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × (List ℕ × List ℕ) × MMWUParams) =>
      let xs := z.1.1.2; let slQ := z.1.2
      let qFlat := z.2.1; let k := z.2.2.1; let ctrl := z.2.2.2.1; let wit := z.2.2.2.2.1
      let hists := z.2.2.2.2.2.1; let par := z.2.2.2.2.2.2
      ((qFlat, slQ), (k, (ctrl, wit, hists, (par, xs))))))
    |>.thenDo (qolReg.first (ℕ × MMWUState))).congr (fun _ => rfl)

private def qOut2Test (z : StepS2Out) : Prop := z.1.1.1 = 1 ∧ z.1.1.2.1 = 2
private instance : DecidablePred qOut2Test := fun z => by unfold qOut2Test; infer_instance
private noncomputable def qOut2Probe : CheckedProbe qOut2Test := compile_checked_probe(qOut2Test)

private def qOut1Test (z : StepS2Out) : Prop := z.1.1.1 = 1 ∧ z.1.1.2.1 = 1 ∧ 0 < z.1.1.2.2
private instance : DecidablePred qOut1Test := fun z => by unfold qOut1Test; infer_instance
private noncomputable def qOut1Probe : CheckedProbe qOut1Test := compile_checked_probe(qOut1Test)

private noncomputable def mmwuHandleOut2Reg :
    VerifiedRegion (fun z : StepS2Out =>
      let qOut := z.1; let k := z.2.1; let s := z.2.2
      let sc := s.2.2.2.1.1; let n := sc.1.1.1
      let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1; let wCap := sc.2.2.2.2.2
      let initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ wCap ∧ qOut.2.2.2.length = n * k then 1 else 0
      let chkOk := (Countdown.output witChkRem witChkDone witChkStepFn
        ((n * k, 0, wCap, initOk), qOut.2.2.2)).1.2.2.2
      if chkOk = 1 then
        (((s.1.1 - 1, s.1.2.1, 1, s.1.2.2.2 + skSl + qolSl), ((k, qOut.1.2.2), qOut.2.2.2),
          s.2.2.1, s.2.2.2) : MMWUState)
      else
        (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + skSl + qolSl), s.2.1, s.2.2.1, s.2.2.2) : MMWUState)) :=
  ((verified_moving_action(fun z : StepS2Out =>
      let qOut := z.1; let k := z.2.1; let s := z.2.2
      let sc := s.2.2.2.1.1; let n := sc.1.1.1; let wCap := sc.2.2.2.2.2
      let initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ wCap ∧ qOut.2.2.2.length = n * k then 1 else 0
      ((((n * k, 0, wCap, initOk), qOut.2.2.2) : WitChkSt), (k, qOut.1.2.2, s))))
    |>.thenDo (witChkLoopReg.first (ℕ × ℕ × MMWUState))
    |>.thenDo (verified_moving_action(fun z : WitChkSt × (ℕ × ℕ × MMWUState) =>
      let chkOk := z.1.1.2.2.2; let wPairs := z.1.2
      let k := z.2.1; let den := z.2.2.1; let s := z.2.2.2
      let sc := s.2.2.2.1.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1
      if chkOk = 1 then
        (((s.1.1 - 1, s.1.2.1, 1, s.1.2.2.2 + skSl + qolSl), ((k, den), wPairs),
          s.2.2.1, s.2.2.2) : MMWUState)
      else
        (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + skSl + qolSl), s.2.1, s.2.2.1, s.2.2.2) :
          MMWUState)))).congr (fun z => by
            dsimp only; rw [witChkLoop_snd])

private noncomputable def mmwuHandleOut1Reg :
    VerifiedRegion (fun z : StepS2Out =>
      let qOut := z.1; let s := z.2.2
      let sc := s.2.2.2.1.1; let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1
      let Dh := sc.2.1.2.2.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1
      let t := s.1.2.1; let xCap := Dh * ((n + m) * U)
      let xH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
        ((m, 0, t * m, Dh, qOut.1.2.2, xCap), (qOut.2.1, s.2.2.1.1))).2.2
      let dH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
        ((n, 0, t * n, Dh, qOut.1.2.2, Dh), (qOut.2.2.1, s.2.2.1.2))).2.2
      (((s.1.1 - 1, t + 1, 0, s.1.2.2.2 + skSl + qolSl), s.2.1, (xH', dH'), s.2.2.2) : MMWUState)) :=
  ((verified_moving_action(fun z : StepS2Out =>
      let qOut := z.1; let s := z.2.2
      let sc := s.2.2.2.1.1; let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1
      let Dh := sc.2.1.2.2.1; let t := s.1.2.1; let xCap := Dh * ((n + m) * U)
      ((((m, 0, t * m, Dh, qOut.1.2.2, xCap), (qOut.2.1, s.2.2.1.1)) : SnapLoopSt),
        (qOut.1.2.2, qOut.2.2.1, s.1, s.2.1, s.2.2.1.2, s.2.2.2))))
    |>.thenDo (snapLoopReg.first (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ × (MMWUParams × List ℕ)))
    |>.thenDo (verified_moving_action(fun z : SnapLoopSt × (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ × (MMWUParams × List ℕ)) =>
      let xH' := z.1.2.2; let den := z.2.1; let dNum := z.2.2.1; let ctrl := z.2.2.2.1
      let wit := z.2.2.2.2.1; let dH := z.2.2.2.2.2.1; let env := z.2.2.2.2.2.2
      let sc := env.1.1; let n := sc.1.1.1; let Dh := sc.2.1.2.2.1; let t := ctrl.2.1
      ((((n, 0, t * n, Dh, den, Dh), (dNum, dH)) : SnapLoopSt), (ctrl, wit, xH', env))))
    |>.thenDo (snapLoopReg.first ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ × (MMWUParams × List ℕ)))
    |>.thenDo (verified_moving_action(fun z : SnapLoopSt × ((ℕ × ℕ × ℕ × ℕ) × MMWUWit × List ℕ × (MMWUParams × List ℕ)) =>
      let dH' := z.1.2.2; let ctrl := z.2.1; let wit := z.2.2.1; let xH' := z.2.2.2.1; let env := z.2.2.2.2
      let sc := env.1.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1
      (((ctrl.1 - 1, ctrl.2.1 + 1, 0, ctrl.2.2.2 + skSl + qolSl), wit, (xH', dH'), env) : MMWUState)))).congr (fun _ => rfl)

private noncomputable def mmwuHandleFail2Reg :
    VerifiedRegion (fun z : StepS2Out =>
      let s := z.2.2; let sc := s.2.2.2.1.1
      (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1), s.2.1, s.2.2.1, s.2.2.2) : MMWUState)) :=
  verified_moving_action(fun z : StepS2Out =>
    let s := z.2.2; let sc := s.2.2.2.1.1
    (((s.1.1 - 1, s.1.2.1, 2, s.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1), s.2.1, s.2.2.1, s.2.2.2) : MMWUState))

private noncomputable def mmwuStepActiveReg
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (fun s : MMWUState =>
      let rem := s.1.1; let t := s.1.2.1; let off := s.1.2.2.2
      let wit := s.2.1; let xH := s.2.2.1.1; let dH := s.2.2.1.2
      let par := s.2.2.2.1; let xs := s.2.2.2.2
      let sc := par.1; let g := par.2
      let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1
      let Dh := sc.2.1.2.2.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1; let wCap := sc.2.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, t), (g, xH, dH))).2
      let slSk := mmwuSliceBitsFn ((off, skSl), xs)
      let ySk := skRun (rawSk, slSk)
      let qRes := (sketchOutToQolKeepFn (par, ySk)).2
      if qRes.1 = 1 then
        let k := qRes.2.1; let qFlat := qRes.2.2
        let slQ := mmwuSliceBitsFn ((off + skSl, qolSl), xs)
        let qOut := qolRun (qFlat, slQ)
        if qOut.1.1 = 1 ∧ qOut.1.2.1 = 2 then
          let initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ wCap ∧ qOut.2.2.2.length = n * k then 1 else 0
          let chkOk := (Countdown.output witChkRem witChkDone witChkStepFn
            ((n * k, 0, wCap, initOk), qOut.2.2.2)).1.2.2.2
          if chkOk = 1 then
            ((rem - 1, t, 1, off + skSl + qolSl), ((k, qOut.1.2.2), qOut.2.2.2), (xH, dH), (par, xs))
          else
            ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))
        else if qOut.1.1 = 1 ∧ qOut.1.2.1 = 1 ∧ 0 < qOut.1.2.2 then
          let xCap := Dh * ((n + m) * U)
          let xH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
            ((m, 0, t * m, Dh, qOut.1.2.2, xCap), (qOut.2.1, xH))).2.2
          let dH' := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
            ((n, 0, t * n, Dh, qOut.1.2.2, Dh), (qOut.2.2.1, dH))).2.2
          ((rem - 1, t + 1, 0, off + skSl + qolSl), wit, (xH', dH'), (par, xs))
        else
          ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))
      else
        ((rem - 1, t, 2, off + skSl + qolSl), wit, (xH, dH), (par, xs))) :=
  (mmwuStepS1Reg skReg
    |>.thenDo (VerifiedRegion.branch s1OkTest s1OkProbe
      (mmwuStepS2Reg qolReg |>.thenDo
        (VerifiedRegion.branch qOut2Test qOut2Probe mmwuHandleOut2Reg
          (VerifiedRegion.branch qOut1Test qOut1Probe mmwuHandleOut1Reg mmwuHandleFail2Reg)))
      mmwuStepFail1Reg)).congr (fun s => by
    unfold s1OkTest qOut2Test qOut1Test; dsimp only; split_ifs <;> rfl)

private def mmwuStatusZeroTest (s : MMWUState) : Prop := s.1.2.2.1 = 0
private instance : DecidablePred mmwuStatusZeroTest := fun s => by
  unfold mmwuStatusZeroTest; infer_instance
private noncomputable def mmwuStatusZeroProbe : CheckedProbe mmwuStatusZeroTest :=
  compile_checked_probe(mmwuStatusZeroTest)
private noncomputable def mmwuNoopReg : VerifiedRegion (fun s : MMWUState => s) :=
  verified_moving_action(fun s : MMWUState => s)

/-- Compiled single-round MMWU step region. -/
noncomputable def mmwuStepRegion
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (mmwuStepFn skRun qolRun) :=
  (VerifiedRegion.branch mmwuStatusZeroTest mmwuStatusZeroProbe
    (mmwuStepActiveReg skReg qolReg) mmwuNoopReg).congr (fun s => by
    unfold mmwuStepFn mmwuStatusZeroTest; dsimp only; split_ifs <;> rfl)

private instance : Growth mmwuRem := by unfold mmwuRem; infer_instance
private noncomputable def mmwuLoopProbe : CheckedProbe (Countdown.more mmwuRem mmwuDone) :=
  compile_checked_probe(Countdown.more mmwuRem mmwuDone)

-- Clean polynomial envelope for `mmwuLoopBound`:
-- `xCap = Dh * ((n + m) * U) < 2 * m^3`, `wit` entries `≤ wCap < m`, `wit.length = n * k < m^2`,
-- `tapeOff` grows by `skSl + qolSl < 2 * m` per step!
private def mmwuLoopEnv : Envelope where
  eval m i := 4 * m * m * m + 4 * m * i + 4
  mono hm hi := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) hm) hm)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) hi)) le_rfl
  covers m _ := by
    have : m ≤ 4 * m * m * m := by
      cases m with
      | zero => simp
      | succ k =>
        have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
        calc k + 1 ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.le_mul_of_pos_right _ h1
          _ ≤ 4 * (k + 1) * (k + 1) * (k + 1) := by nlinarith
    omega
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => 4 * f x * f x * f x + 4 * f x * g x) (g := fun _ => 4)

private theorem snapLoop_sizeOK_out {M : ℕ} (hM : 0 < M) (off Dh den cap rem idx : ℕ)
    (hcap : cap < M) (src dst : List ℕ) (hdst : SizeOK M dst) :
    SizeOK M (Countdown.run snapLoopDone snapLoopStepFn rem
      ((rem, idx, off, Dh, den, cap), (src, dst))).2.2 := by
  induction rem generalizing idx dst with
  | zero => simpa [Countdown.run] using hdst
  | succ rem ih =>
    simp only [Countdown.run, snapLoopDone, ↓reduceIte, snapLoopStepFn]
    have hv : snapClamped (src.getD idx 0) Dh den cap < M := by
      unfold snapClamped; dsimp only; split_ifs <;> omega
    exact ih (idx + 1) (dst.set (off + idx) _) (SizeOK.set hdst (SizeOK.nat_iff.mpr hv))

private theorem witChkLoop_spec_01 (cap : ℕ) (L : List (ℕ × ℕ)) :
    ∀ (rem idx ok : ℕ), ok = 0 ∨ ok = 1 →
      (Countdown.run witChkDone witChkStepFn rem ((rem, idx, cap, ok), L)).1.2.2.2 =
        if ok = 1 ∧ ∀ r < rem, (L.getD (idx + r) (0, 0)).1 ≤ cap ∧
            (L.getD (idx + r) (0, 0)).2 ≤ cap then 1 else 0 := by
  intro rem
  induction rem with
  | zero =>
    intro idx ok hok
    simp only [Countdown.run]
    rcases hok with rfl | rfl
    · simp
    · simp
  | succ rem ih =>
    intro idx ok _
    simp only [Countdown.run, witChkDone, ↓reduceIte, witChkStepFn, Nat.add_sub_cancel]
    have h01 : (if ok = 1 ∧ (L.getD idx (0, 0)).1 ≤ cap ∧ (L.getD idx (0, 0)).2 ≤ cap then 1 else 0) = 0 ∨
        (if ok = 1 ∧ (L.getD idx (0, 0)).1 ≤ cap ∧ (L.getD idx (0, 0)).2 ≤ cap then 1 else 0) = 1 := by
      split_ifs <;> simp
    rw [ih (idx + 1) _ h01]
    by_cases h1 : ok = 1 ∧ (L.getD idx (0, 0)).1 ≤ cap ∧ (L.getD idx (0, 0)).2 ≤ cap
    · rw [if_pos h1]
      by_cases h2 : ∀ r < rem, (L.getD (idx + 1 + r) (0, 0)).1 ≤ cap ∧
          (L.getD (idx + 1 + r) (0, 0)).2 ≤ cap
      · have h2' : ∀ r < rem + 1, (L.getD (idx + r) (0, 0)).1 ≤ cap ∧
            (L.getD (idx + r) (0, 0)).2 ≤ cap := by
          intro r hr
          cases r with
          | zero => simpa using h1.2
          | succ r' => simpa [show idx + (r' + 1) = idx + 1 + r' by omega] using h2 r' (by omega)
        rw [if_pos ⟨rfl, h2⟩, if_pos ⟨h1.1, h2'⟩]
      · rw [if_neg (fun hc => h2 hc.2), if_neg (fun hc => h2 fun r hr => by
          simpa [show idx + 1 + r = idx + (r + 1) by omega] using hc.2 (r + 1) (by omega))]
    · rw [if_neg h1, if_neg (fun hc => absurd hc.1 (by decide)),
        if_neg (fun hc => h1 ⟨hc.1, by simpa using hc.2 0 (Nat.succ_pos _)⟩)]

private def mmwuLoopBound
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    IterationBound (Kernel.call (mmwuStepFn skRun qolRun) (mmwuStepRegion skReg qolReg).plan.cost) where
  cap := mmwuLoopEnv
  inv m i s :=
    0 < m ∧ SizeOK (m + i) s.1.1 ∧ SizeOK (m + i) s.1.2.1 ∧ SizeOK (m + 3) s.1.2.2.1 ∧
      SizeOK (m + 2 * m * i) s.1.2.2.2 ∧
      SizeOK (4 * m * m + 4) s.2.1 ∧
      SizeOK (2 * m * m * m + 1) s.2.2.1.1 ∧ SizeOK m s.2.2.1.2 ∧
      SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2211, h2212⟩ := SizeOK.pair_iff.mp h221
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    have hm2 : m ≤ 4 * m * m + 4 := by nlinarith
    have hm3 : m ≤ 2 * m * m * m + 1 := by
      have : 1 ≤ m * m := Nat.mul_pos hm hm
      have : m ≤ m * (m * m) := Nat.le_mul_of_pos_right m this
      nlinarith
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221.widen (by omega),
      by simpa using h1222, h21.widen hm2, h2211.widen hm3, h2212, h2221, h2222⟩
  step := by
    intro m i s _ _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, ht, hst0, hoff, hwit, hxH, hdH, hpar, hxs⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have htv := SizeOK.nat_iff.mp ht
    have hoffv := SizeOK.nat_iff.mp hoff
    have hsc := (SizeOK.pair_iff.mp hpar).1
    have hsc1 := (SizeOK.pair_iff.mp hsc).1
    have hsc2 := (SizeOK.pair_iff.mp hsc).2
    have hsc11 := (SizeOK.pair_iff.mp hsc1).1
    have hsc21 := (SizeOK.pair_iff.mp hsc2).1
    have hsc22 := (SizeOK.pair_iff.mp hsc2).2
    have hn_lt : s.2.2.2.1.1.1.1.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc11).1
    have hm_lt : s.2.2.2.1.1.1.1.2.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc11).2).1
    have hU_lt : s.2.2.2.1.1.1.1.2.2.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc11).2).2).1
    have hDh_lt : s.2.2.2.1.1.2.1.2.2.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc21).2).2).1
    have hkCap_lt : s.2.2.2.1.1.2.2.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc22).1
    have hskSl_lt : s.2.2.2.1.1.2.2.2.1 < m := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc22).2).1
    have hqolSl_lt : s.2.2.2.1.1.2.2.2.2.1 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc22).2).2).1
    have hwCap_lt : s.2.2.2.1.1.2.2.2.2.2 < m :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc22).2).2).2
    have hoff_next : s.1.2.2.2 + s.2.2.2.1.1.2.2.2.1 + s.2.2.2.1.1.2.2.2.2.1 < m + 2 * m * (i + 1) := by
      have : m + 2 * m * (i + 1) = (m + 2 * m * i) + 2 * m := by ring
      omega
    unfold mmwuStepFn; dsimp only
    by_cases hst_z : s.1.2.2.1 = 0
    · rw [if_pos hst_z]
      set rawSk := (emitSketchKeepFn ((s.2.2.2.1.1, s.1.2.1), (s.2.2.2.1.2, s.2.2.1.1, s.2.2.1.2))).2
      set slSk := mmwuSliceBitsFn ((s.1.2.2.2, s.2.2.2.1.1.2.2.2.1), s.2.2.2.2)
      set ySk := skRun (rawSk, slSk)
      set qRes := (sketchOutToQolKeepFn (s.2.2.2.1, ySk)).2
      by_cases hq1 : qRes.1 = 1
      · rw [if_pos hq1]
        set k := qRes.2.1
        set slQ := mmwuSliceBitsFn ((s.1.2.2.2 + s.2.2.2.1.1.2.2.2.1, s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2)
        set qOut := qolRun (qRes.2.2, slQ)
        by_cases hq2 : qOut.1.1 = 1 ∧ qOut.1.2.1 = 2
        · rw [if_pos hq2]
          set initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ s.2.2.2.1.1.2.2.2.2.2 ∧
            qOut.2.2.2.length = s.2.2.2.1.1.1.1.1 * k then 1 else 0
          by_cases hchk : (Countdown.output witChkRem witChkDone witChkStepFn
              ((s.2.2.2.1.1.1.1.1 * k, 0, s.2.2.2.1.1.2.2.2.2.2, initOk), qOut.2.2.2)).1.2.2.2 = 1
          · rw [if_pos hchk]; dsimp only
            have hk_le : k ≤ s.2.2.2.1.1.2.2.1 := by
              dsimp only [k, qRes] at hq1 ⊢
              unfold sketchOutToQolKeepFn at hq1 ⊢; dsimp only at hq1 ⊢
              by_cases hg : ySk.1 = 1 ∧ 1 ≤ (ySk.2.2.1.getD 0 (0, 0)).1 ∧
                  (ySk.2.2.1.getD 0 (0, 0)).1 ≤ s.2.2.2.1.1.2.2.1
              · rw [if_pos hg] at hq1 ⊢
                split_ifs at hq1 ⊢ <;> (dsimp only at hq1 ⊢; omega)
              · rw [if_neg hg] at hq1; change 0 = 1 at hq1; omega
            have hk_lt : k < m := lt_of_le_of_lt hk_le hkCap_lt
            have hchk' := witChkLoop_spec_01 s.2.2.2.1.1.2.2.2.2.2 qOut.2.2.2
              (s.2.2.2.1.1.1.1.1 * k) 0 initOk (by dsimp [initOk]; split_ifs <;> simp)
            unfold Countdown.output witChkRem at hchk
            rw [hchk'] at hchk
            have hcond : initOk = 1 ∧
                ∀ r < s.2.2.2.1.1.1.1.1 * k,
                  (qOut.2.2.2.getD (0 + r) (0, 0)).1 ≤ s.2.2.2.1.1.2.2.2.2.2 ∧
                  (qOut.2.2.2.getD (0 + r) (0, 0)).2 ≤ s.2.2.2.1.1.2.2.2.2.2 := by
              by_contra hc; rw [if_neg hc] at hchk; exact absurd hchk (by decide)
            have hinit : 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ s.2.2.2.1.1.2.2.2.2.2 ∧
                qOut.2.2.2.length = s.2.2.2.1.1.1.1.1 * k := by
              have h1 := hcond.1; dsimp only [initOk] at h1
              by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by decide)
            have hnk : s.2.2.2.1.1.1.1.1 * k < m * m := Nat.mul_lt_mul'' hn_lt hk_lt
            have h4mm : 4 * m * m = 4 * (m * m) := by ring
            have hlist : SizeOK (4 * m * m + 4) qOut.2.2.2 := by
              refine sizeOK_pairList' (by omega) (by omega) fun p hp => ?_
              obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
              have hr' : r < s.2.2.2.1.1.1.1.1 * k := by rwa [← hinit.2.2]
              have hpr := hcond.2 r hr'
              rw [Nat.zero_add, List.getD_eq_getElem _ _ hr] at hpr
              have hm1 : m ≤ m * m := Nat.le_mul_self m
              exact ⟨by omega, by omega⟩
            have hm1 : m ≤ m * m := Nat.le_mul_self m
            have hwit_ok : SizeOK (4 * m * m + 4) ((k, qOut.1.2.2), qOut.2.2.2) :=
              SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
                SizeOK.nat_iff.mpr (by omega)⟩, hlist⟩
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hoff_next, hwit_ok, hxH, hdH, hpar, hxs⟩
          · rw [if_neg hchk]; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hoff_next, hwit, hxH, hdH, hpar, hxs⟩
        · rw [if_neg hq2]
          by_cases hq1' : qOut.1.1 = 1 ∧ qOut.1.2.1 = 1 ∧ 0 < qOut.1.2.2
          · rw [if_pos hq1']; dsimp only
            have hxCap_lt : s.2.2.2.1.1.2.1.2.2.1 * ((s.2.2.2.1.1.1.1.1 + s.2.2.2.1.1.1.1.2.1) *
                s.2.2.2.1.1.1.1.2.2.1) < 2 * m * m * m + 1 := by
              have hnm : s.2.2.2.1.1.1.1.1 + s.2.2.2.1.1.1.1.2.1 < 2 * m := by omega
              have h1 := Nat.mul_lt_mul'' hnm hU_lt
              have h2 := Nat.mul_lt_mul'' hDh_lt h1
              have h3 : m * (2 * m * m) = 2 * m * m * m := by ring
              omega
            refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hoff_next, hwit, ?_, ?_, hpar, hxs⟩
            · exact snapLoop_sizeOK_out (by positivity) _ _ _ _ _ _ hxCap_lt _ _ hxH
            · exact snapLoop_sizeOK_out hm _ _ _ _ _ _ hDh_lt _ _ hdH
          · rw [if_neg hq1']; dsimp only
            exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
              SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hoff_next, hwit, hxH, hdH, hpar, hxs⟩
      · rw [if_neg hq1]; dsimp only
        exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
          SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hoff_next, hwit, hxH, hdH, hpar, hxs⟩
    · rw [if_neg hst_z]
      have hoff_w : m + 2 * m * i ≤ m + 2 * m * (i + 1) := by
        have hring : m + 2 * m * (i + 1) = m + 2 * m * i + 2 * m := by ring
        omega
      exact ⟨hm, hrem.widen (by omega), ht.widen (by omega), hst0,
        hoff.widen hoff_w, hwit, hxH, hdH, hpar, hxs⟩
  fits := by
    intro m i s _ hst
    obtain ⟨hm, hrem, ht, hst0, hoff, hwit, hxH, hdH, hpar, hxs⟩ := hst
    have h4m2 : 4 * m * m ≤ 4 * m * m * m := Nat.le_mul_of_pos_right (4 * m * m) hm
    have hm_m3 : m ≤ 4 * m * m * m := by
      have h1 : 1 ≤ 4 * m * m := Nat.mul_pos (Nat.mul_pos (by decide) hm) hm
      have h2 : m ≤ m * (4 * m * m) := Nat.le_mul_of_pos_right m h1
      have h3 : m * (4 * m * m) = 4 * m * m * m := by ring
      omega
    have hi_4mi : i ≤ 4 * m * i := Nat.le_mul_of_pos_left i (by omega)
    have h2mi : 2 * m * i ≤ 4 * m * i := by
      have : 4 * m * i = 2 * m * i + 2 * m * i := by ring
      omega
    have h2m3 : 2 * m * m * m ≤ 4 * m * m * m := by
      have : 4 * m * m * m = 2 * m * m * m + 2 * m * m * m := by ring
      omega
    have hA : m + i ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    have hB : m + 3 ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    have hC : m + 2 * m * i ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    have hD : 4 * m * m + 4 ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    have hE : 2 * m * m * m + 1 ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    have hM : m ≤ 4 * m * m * m + 4 * m * i + 4 := by omega
    change SizeOK (4 * m * m * m + 4 * m * i + 4) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen hA, SizeOK.pair_iff.mpr ⟨ht.widen hA,
        SizeOK.pair_iff.mpr ⟨hst0.widen hB, hoff.widen hC⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hwit.widen hD, SizeOK.pair_iff.mpr ⟨
         SizeOK.pair_iff.mpr ⟨hxH.widen hE, hdH.widen hM⟩,
         SizeOK.pair_iff.mpr ⟨hpar.widen hM, hxs.widen hM⟩⟩⟩⟩

/-- Compiled MMWU `Countdown` loop region. -/
noncomputable def mmwuLoopRegion
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (Countdown.output mmwuRem mmwuDone (mmwuStepFn skRun qolRun)) :=
  VerifiedRegion.countdown mmwuRem mmwuDone (mmwuStepFn skRun qolRun)
    (mmwuStepRegion skReg qolReg) mmwuLoopProbe
    (fun s hmore => by
      have hst0 : s.1.2.2.1 = 0 := by
        unfold Countdown.more mmwuDone at hmore
        by_contra hne; rw [if_neg hne] at hmore; exact absurd hmore.2 (by decide)
      unfold mmwuStepFn mmwuRem; dsimp only; rw [if_pos hst0]
      split_ifs <;> rfl)
    (mmwuLoopBound skReg qolReg)

/-- Pure full single-`σ` MMWU check function `(MMWUParams, tapeOff0, xs) ↦ ((MMWUParams, xs), MMWUOut)`
(keeps `(params, xs)` for clean composition inside the outer binary search loop!). -/
def mmwuCheckKeepFn (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (inp : ℕ × MMWUParams × List ℕ) : (MMWUParams × List ℕ) × MMWUOut :=
  let off0 := inp.1; let par := inp.2.1; let xs := inp.2.2
  let sc := par.1; let n := sc.1.1.1; let m := sc.1.1.2.1; let T := sc.2.1.2.2.2
  let init : MMWUState :=
    ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs))
  let fin := Countdown.output mmwuRem mmwuDone (mmwuStepFn skRun qolRun) init
  let out : MMWUOut :=
    if fin.1.2.2.1 = 1 then ((1, 1), fin.2.1)
    else if fin.1.2.2.1 = 0 then ((1, 2), ((0, 1), []))
    else ((0, 0), ((0, 1), []))
  (fin.2.2.2, out)

private def mmwuFinOkTest (fin : MMWUState) : Prop := fin.1.2.2.1 = 1
private instance : DecidablePred mmwuFinOkTest := fun fin => by unfold mmwuFinOkTest; infer_instance
private noncomputable def mmwuFinOkProbe : CheckedProbe mmwuFinOkTest :=
  compile_checked_probe(mmwuFinOkTest)

private noncomputable def mmwuPackFinOkReg :
    VerifiedRegion (fun fin : MMWUState => (fin.2.2.2, (((1, 1), fin.2.1) : MMWUOut))) :=
  verified_moving_action(fun fin : MMWUState => (fin.2.2.2, (((1, 1), fin.2.1) : MMWUOut)))

private noncomputable def mmwuPackFinOtherReg :
    VerifiedRegion (fun fin : MMWUState =>
      (fin.2.2.2,
        if fin.1.2.2.1 = 0 then (((1, 2), ((0, 1), [])) : MMWUOut) else ((0, 0), ((0, 1), [])))) :=
  ((verified_moving_action(fun fin : MMWUState => (0, (fin.1.2.2.1, fin.2.2.2))))
    |>.thenDo (emptyPairsRegion.first (ℕ × (MMWUParams × List ℕ)))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × (ℕ × (MMWUParams × List ℕ)) =>
      (z.2.2,
        if z.2.1 = 0 then (((1, 2), ((0, 1), z.1)) : MMWUOut) else ((0, 0), ((0, 1), z.1)))))).congr
    (fun _ => rfl)

private noncomputable def mmwuPackFinReg :
    VerifiedRegion (fun fin : MMWUState =>
      let out : MMWUOut :=
        if fin.1.2.2.1 = 1 then ((1, 1), fin.2.1)
        else if fin.1.2.2.1 = 0 then ((1, 2), ((0, 1), []))
        else ((0, 0), ((0, 1), []))
      (fin.2.2.2, out)) :=
  (VerifiedRegion.branch mmwuFinOkTest mmwuFinOkProbe mmwuPackFinOkReg mmwuPackFinOtherReg).congr
    (fun fin => by unfold mmwuFinOkTest; dsimp only; split_ifs <;> rfl)

private noncomputable def mmwuInitStateReg :
    VerifiedRegion (fun inp : ℕ × MMWUParams × List ℕ =>
      let off0 := inp.1; let par := inp.2.1; let xs := inp.2.2
      let sc := par.1; let n := sc.1.1.1; let m := sc.1.1.2.1; let T := sc.2.1.2.2.2
      (((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
        (par, xs)) : MMWUState)) :=
  ((verified_moving_action(fun inp : ℕ × MMWUParams × List ℕ => (0, inp)))
    |>.thenDo (emptyPairsRegion.first (ℕ × MMWUParams × List ℕ))
    |>.thenDo (verified_moving_action(fun z : List (ℕ × ℕ) × (ℕ × MMWUParams × List ℕ) =>
      let sc := z.2.2.1.1
      (sc.2.1.2.2.2 * sc.1.1.2.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List (ℕ × ℕ) × (ℕ × MMWUParams × List ℕ)))
    |>.thenDo (verified_moving_action(fun z :
        List ℕ × (List (ℕ × ℕ) × (ℕ × MMWUParams × List ℕ)) =>
      let sc := z.2.2.2.1.1
      (sc.2.1.2.2.2 * sc.1.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × (List (ℕ × ℕ) × (ℕ × MMWUParams × List ℕ))))
    |>.thenDo (verified_moving_action(fun z :
        List ℕ × (List ℕ × (List (ℕ × ℕ) × (ℕ × MMWUParams × List ℕ))) =>
      let dH := z.1; let xH := z.2.1; let emp := z.2.2.1
      let off0 := z.2.2.2.1; let par := z.2.2.2.2.1; let xs := z.2.2.2.2.2
      let T := par.1.2.1.2.2.2
      (((T, 0, 0, off0), ((0, 1), emp), (xH, dH), (par, xs)) : MMWUState)))).congr (fun _ => rfl)

/-- Compiled single-`σ` MMWU feasibility check region (keeps `(params, xs)`!). -/
noncomputable def mmwuCheckKeepRegion
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun) :
    VerifiedRegion (mmwuCheckKeepFn skRun qolRun) :=
  ((mmwuInitStateReg |>.thenDo (mmwuLoopRegion skReg qolReg))
    |>.thenDo mmwuPackFinReg).congr (fun _ => rfl)

/-! ## 7. Loop Invariants, Unconditional Cost Bound, & Adaptive Risk Bound -/

/-- Step invariant preserved by `mmwuStepFn` on every round (even on bad tapes!). -/
def MMWUHistInv (sc : MMWUScalars) (par : MMWUParams) (xs : List ℕ) (off0 : ℕ) (s : MMWUState) : Prop :=
  let n := sc.1.1.1; let m := sc.1.1.2.1; let U := sc.1.1.2.2.1
  let Dh := sc.2.1.2.2.1; let T := sc.2.1.2.2.2
  let kCap := sc.2.2.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1; let wCap := sc.2.2.2.2.2
  let xCap := Dh * ((n + m) * U)
  s.2.2.2 = (par, xs) ∧
  s.1.1 + s.1.2.1 ≤ T ∧
  (s.1.2.2.1 = 0 → s.1.1 + s.1.2.1 = T ∧ s.1.2.2.2 = off0 + s.1.2.1 * (skSl + qolSl)) ∧
  s.2.2.1.1.length = T * m ∧ s.2.2.1.2.length = T * n ∧
  (∀ i, s.2.2.1.1.getD i 0 ≤ xCap) ∧ (∀ i, s.2.2.1.2.getD i 0 ≤ Dh) ∧
  (s.1.2.2.1 = 1 →
    1 ≤ s.2.1.1.1 ∧ s.2.1.1.1 ≤ kCap ∧ 0 < s.2.1.1.2 ∧ s.2.1.1.2 ≤ wCap ∧
    s.2.1.2.length = n * s.2.1.1.1 ∧
    ∀ p ∈ s.2.1.2, p.1 ≤ wCap ∧ p.2 ≤ wCap)

theorem mmwuStep_preserves_inv (skRun : List ℕ × List ℕ → Output) (qolRun : QOLFlat × List ℕ → QOLOut)
    (par : MMWUParams) (xs : List ℕ) (off0 : ℕ) (s : MMWUState)
    (hinv : MMWUHistInv par.1 par xs off0 s) (hrem : 1 ≤ s.1.1) :
    MMWUHistInv par.1 par xs off0 (mmwuStepFn skRun qolRun s) := by
  obtain ⟨hpar_eq, hsum_le, hst0_inv, hxL, hdL, hxC, hdC, hwit_inv⟩ := hinv
  unfold mmwuStepFn; dsimp only
  by_cases hstz : s.1.2.2.1 = 0
  · rw [if_pos hstz]
    obtain ⟨hsum_eq, hoff_eq⟩ := hst0_inv hstz
    have hsc_eq : s.2.2.2.1 = par := congrArg Prod.fst hpar_eq
    set rawSk := (emitSketchKeepFn ((s.2.2.2.1.1, s.1.2.1), (s.2.2.2.1.2, s.2.2.1.1, s.2.2.1.2))).2
    set slSk := mmwuSliceBitsFn ((s.1.2.2.2, s.2.2.2.1.1.2.2.2.1), s.2.2.2.2)
    set ySk := skRun (rawSk, slSk)
    set qRes := (sketchOutToQolKeepFn (s.2.2.2.1, ySk)).2
    by_cases hq1 : qRes.1 = 1
    · rw [if_pos hq1]
      set k := qRes.2.1
      set slQ := mmwuSliceBitsFn ((s.1.2.2.2 + s.2.2.2.1.1.2.2.2.1, s.2.2.2.1.1.2.2.2.2.1), s.2.2.2.2)
      set qOut := qolRun (qRes.2.2, slQ)
      by_cases hq2 : qOut.1.1 = 1 ∧ qOut.1.2.1 = 2
      · rw [if_pos hq2]
        set initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ s.2.2.2.1.1.2.2.2.2.2 ∧
          qOut.2.2.2.length = s.2.2.2.1.1.1.1.1 * k then 1 else 0
        by_cases hchk : (Countdown.output witChkRem witChkDone witChkStepFn
            ((s.2.2.2.1.1.1.1.1 * k, 0, s.2.2.2.1.1.2.2.2.2.2, initOk), qOut.2.2.2)).1.2.2.2 = 1
        · rw [if_pos hchk]
          have hk_bds : 1 ≤ k ∧ k ≤ par.1.2.2.1 := by
            dsimp only [k, qRes] at hq1 ⊢
            rw [hsc_eq] at hq1 ⊢
            unfold sketchOutToQolKeepFn at hq1 ⊢; dsimp only at hq1 ⊢
            by_cases hg : ySk.1 = 1 ∧ 1 ≤ (ySk.2.2.1.getD 0 (0, 0)).1 ∧
                (ySk.2.2.1.getD 0 (0, 0)).1 ≤ par.1.2.2.1
            · rw [if_pos hg] at hq1 ⊢
              split_ifs at hq1 ⊢ <;> (dsimp only at hq1 ⊢; omega)
            · rw [if_neg hg] at hq1; change 0 = 1 at hq1; omega
          have hchk' := witChkLoop_spec_01 s.2.2.2.1.1.2.2.2.2.2 qOut.2.2.2
            (s.2.2.2.1.1.1.1.1 * k) 0 initOk (by dsimp [initOk]; split_ifs <;> simp)
          unfold Countdown.output witChkRem at hchk
          rw [hchk'] at hchk
          have hcond : initOk = 1 ∧
              ∀ r < s.2.2.2.1.1.1.1.1 * k,
                (qOut.2.2.2.getD (0 + r) (0, 0)).1 ≤ s.2.2.2.1.1.2.2.2.2.2 ∧
                (qOut.2.2.2.getD (0 + r) (0, 0)).2 ≤ s.2.2.2.1.1.2.2.2.2.2 := by
            by_contra hc; rw [if_neg hc] at hchk; exact absurd hchk (by decide)
          have hinit : 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ par.1.2.2.2.2.2 ∧
              qOut.2.2.2.length = par.1.1.1.1 * k := by
            rw [← hsc_eq]
            have h1 := hcond.1; dsimp only [initOk] at h1
            by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by decide)
          refine ⟨hpar_eq, by dsimp only; omega, fun hc => by dsimp only at hc; omega, hxL, hdL, hxC, hdC, fun _ => ?_⟩
          refine ⟨hk_bds.1, hk_bds.2, hinit.1, hinit.2.1, hinit.2.2, fun p hp => ?_⟩
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hp
          have hr' : r < s.2.2.2.1.1.1.1.1 * k := by rw [hsc_eq, ← hinit.2.2]; exact hr
          have hpr := hcond.2 r hr'
          rw [Nat.zero_add, List.getD_eq_getElem _ _ hr, hsc_eq] at hpr
          exact hpr
        · rw [if_neg hchk]
          exact ⟨hpar_eq, by dsimp only; omega, fun hc => by dsimp only at hc; omega, hxL, hdL, hxC, hdC,
            fun hc => by dsimp only at hc; omega⟩
      · rw [if_neg hq2]
        by_cases hq1' : qOut.1.1 = 1 ∧ qOut.1.2.1 = 1 ∧ 0 < qOut.1.2.2
        · rw [if_pos hq1']
          have hsnX := snapLoop_spec (s.1.2.1 * s.2.2.2.1.1.1.1.2.1) s.2.2.2.1.1.2.1.2.2.1
            qOut.1.2.2 (s.2.2.2.1.1.2.1.2.2.1 * ((s.2.2.2.1.1.1.1.1 + s.2.2.2.1.1.1.1.2.1) *
              s.2.2.2.1.1.1.1.2.2.1)) qOut.2.1 s.2.2.2.1.1.1.1.2.1 0 s.2.2.1.1
          have hsnD := snapLoop_spec (s.1.2.1 * s.2.2.2.1.1.1.1.1) s.2.2.2.1.1.2.1.2.2.1
            qOut.1.2.2 s.2.2.2.1.1.2.1.2.2.1 qOut.2.2.1 s.2.2.2.1.1.1.1.1 0 s.2.2.1.2
          refine ⟨hpar_eq, by dsimp only; omega, fun _ => ⟨by dsimp only; omega, ?_⟩, ?_, ?_, ?_, ?_,
            fun hc => by dsimp only at hc; omega⟩
          · dsimp only; rw [hoff_eq, hsc_eq]; ring
          · dsimp only [Countdown.output, snapLoopRem]; rw [hsnX.1, hxL]
          · dsimp only [Countdown.output, snapLoopRem]; rw [hsnD.1, hdL]
          · intro i; dsimp only [Countdown.output, snapLoopRem]
            have := hsnX.2.2.2 i (by rw [hsc_eq]; exact hxC)
            rw [hsc_eq] at this ⊢; exact this
          · intro i; dsimp only [Countdown.output, snapLoopRem]
            have := hsnD.2.2.2 i (by rw [hsc_eq]; exact hdC)
            rw [hsc_eq] at this ⊢; exact this
        · rw [if_neg hq1']
          exact ⟨hpar_eq, by dsimp only; omega, fun hc => by dsimp only at hc; omega, hxL, hdL, hxC, hdC,
            fun hc => by dsimp only at hc; omega⟩
    · rw [if_neg hq1]
      exact ⟨hpar_eq, by dsimp only; omega, fun hc => by dsimp only at hc; omega, hxL, hdL, hxC, hdC,
        fun hc => by dsimp only at hc; omega⟩
  · rw [if_neg hstz]
    exact ⟨hpar_eq, hsum_le, hst0_inv, hxL, hdL, hxC, hdC, hwit_inv⟩

/-- One-step cost upper bound when `status = 0`. -/
theorem mmwuStepRegion_cost_le
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (s : MMWUState) (B_sk B_qol B_log : ℕ)
    (hst0 : s.1.2.2.1 = 0)
    (hsk_c :
      let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2; let xs := s.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2))).2
      let slSk := mmwuSliceBitsFn ((s.1.2.2.2, sc.2.2.2.1), xs)
      skReg.plan.cost (rawSk, slSk) ≤ B_sk)
    (hqol_c :
      let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2; let xs := s.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2))).2
      let slSk := mmwuSliceBitsFn ((s.1.2.2.2, sc.2.2.2.1), xs)
      let ySk := skRun (rawSk, slSk)
      let qRes := (sketchOutToQolKeepFn (s.2.2.2.1, ySk)).2
      qRes.1 = 1 →
        qolReg.plan.cost (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), xs)) ≤ B_qol)
    (hlog_c :
      let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2; let xs := s.2.2.2.2
      let rawSk := (emitSketchKeepFn ((sc, s.1.2.1), (g, s.2.2.1.1, s.2.2.1.2))).2
      let slSk := mmwuSliceBitsFn ((s.1.2.2.2, sc.2.2.2.1), xs)
      let ySk := skRun (rawSk, slSk)
      let k := (ySk.2.2.1.getD 0 (0, 0)).1
      ySk.1 = 1 ∧ 1 ≤ k ∧ k ≤ sc.2.2.1 →
        let mSt := Countdown.output meanAccRem meanAccDone meanAccStepFn
          ((sc.1.1.1 * k, 0, k), (List.replicate k 0, List.replicate k 0), (g.2.1, ySk.2.2.2))
        let sInt := (Countdown.output normAccRem normAccDone normAccStepFn
          ((sc.1.1.1 * k, 0, k, sc.1.1.2.2.2, 0), (g.2.1, mSt.2.1.1, mSt.2.1.2), ySk.2.2.2)).1.2.2.2.2
        Nat.clog 2 ((64 * sc.1.2.2.2.1) * (64 * sc.1.2.2.2.1) * sc.1.1.2.2.2 * sInt + 1) ≤ B_log) :
    let sc := s.2.2.2.1.1; let g := s.2.2.2.1.2
    let n := sc.1.1.1; let m := sc.1.1.2.1; let t := s.1.2.1
    let kCap := sc.2.2.1; let skSl := sc.2.2.2.1; let qolSl := sc.2.2.2.2.1
    let gLen := g.1.1.length + g.1.2.length + g.2.1.length + g.2.2.1.length + g.2.2.2.length
    (mmwuStepRegion skReg qolReg).plan.cost s ≤
      120 * ((t + 1) * (n + m + 1)) + 15 * (n * kCap) + 12 * kCap + 7 * gLen +
        6 * skSl + 6 * qolSl + 3 * (n + m) + 12 * B_log + B_sk + B_qol + 1200 := by
  intro sc g n m t kCap skSl qolSl gLen
  dsimp only [mmwuStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.branch_cost]
  unfold mmwuStatusZeroTest; rw [if_pos hst0]
  dsimp only [mmwuStepActiveReg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.branch_cost]
  set rawSk := (emitSketchKeepFn ((sc, t), (g, s.2.2.1.1, s.2.2.1.2))).2
  set slSk := mmwuSliceBitsFn ((s.1.2.2.2, skSl), s.2.2.2.2)
  set ySk := skRun (rawSk, slSk)
  set qRes := (sketchOutToQolKeepFn (s.2.2.2.1, ySk)).2
  have hs1_c : (mmwuStepS1Reg skReg).plan.cost s ≤
      120 * ((t + 1) * (n + m + 1)) + 6 * skSl + B_sk +
      12 * (n * kCap) + 12 * kCap + 7 * gLen + 12 * B_log + 1140 := by
    dsimp only [mmwuStepS1Reg, mmwuStepS1aReg, mmwuStepS1bReg, VerifiedRegion.congr_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have he := emitSketchKeepRegion_cost ((sc, t), (g, s.2.2.1.1, s.2.2.1.2))
    have hsl := mmwuSliceBitsKeepRegion_cost ((s.1.2.2.2, skSl), s.2.2.2.2)
    have hq := sketchOutToQolKeepRegion_cost ((sc, g), ySk)
    have he_fst : (emitSketchKeepFn ((s.2.2.2.1.1, s.1.2.1),
        (s.2.2.2.1.2, s.2.2.1.1, s.2.2.1.2))).1.1.1.2.2.2.1 = s.2.2.2.1.1.2.2.2.1 := rfl
    rw [he_fst]
    dsimp only [sc, g, n, m, t, kCap, skSl, gLen, rawSk, slSk, ySk] at he hsl hq hsk_c hlog_c ⊢
    by_cases hg : ySk.1 = 1 ∧ 1 ≤ (ySk.2.2.1.getD 0 (0, 0)).1 ∧ (ySk.2.2.1.getD 0 (0, 0)).1 ≤ kCap
    · dsimp only [sc, g, n, m, t, kCap, skSl, rawSk, slSk, ySk] at hg
      rw [if_pos hg] at hq
      have hnk : s.2.2.2.1.1.1.1.1 * (ySk.2.2.1.getD 0 (0, 0)).1 ≤
          s.2.2.2.1.1.1.1.1 * s.2.2.2.1.1.2.2.1 := Nat.mul_le_mul_left _ hg.2.2
      dsimp only [sc, g, t, skSl, rawSk, slSk, ySk] at hnk
      have hlg := hlog_c hg
      omega
    · dsimp only [sc, g, n, m, t, kCap, skSl, rawSk, slSk, ySk] at hg
      rw [if_neg hg] at hq; omega
  unfold s1OkTest; dsimp only
  by_cases hok : qRes.1 = 1
  · rw [if_pos hok]
    have hk_le : qRes.2.1 ≤ kCap := by
      dsimp only [qRes] at hok ⊢
      unfold sketchOutToQolKeepFn at hok ⊢; dsimp only at hok ⊢
      by_cases hg : ySk.1 = 1 ∧ 1 ≤ (ySk.2.2.1.getD 0 (0, 0)).1 ∧
          (ySk.2.2.1.getD 0 (0, 0)).1 ≤ kCap
      · rw [if_pos hg] at hok ⊢
        split_ifs at hok ⊢ <;> (dsimp only at hok ⊢; omega)
      · rw [if_neg hg] at hok; change 0 = 1 at hok; omega
    have hs2_c : (mmwuStepS2Reg qolReg).plan.cost (qRes, s) ≤ 6 * qolSl + B_qol + 8 := by
      dsimp only [mmwuStepS2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost, VerifiedRegion.action_cost]
      have hsl := mmwuSliceBitsKeepRegion_cost ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2)
      have hqc := hqol_c hok
      dsimp only [sc, g, t, skSl, qolSl, rawSk, slSk, ySk, qRes] at hsl hqc ⊢
      omega
    unfold qOut2Test qOut1Test; dsimp only
    by_cases h2 : (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))).1.1 = 1 ∧
        (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))).1.2.1 = 2
    · rw [if_pos h2]
      set qOut := qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))
      have h2c : mmwuHandleOut2Reg.plan.cost (qOut, (qRes.2.1, s)) ≤ 3 * (n * kCap) + 5 := by
        dsimp only [mmwuHandleOut2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
          VerifiedRegion.first_cost, VerifiedRegion.action_cost]
        have hwc := witChkLoopReg_cost ((n * qRes.2.1, 0, sc.2.2.2.2.2,
          if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ sc.2.2.2.2.2 ∧ qOut.2.2.2.length = n * qRes.2.1
          then 1 else 0), qOut.2.2.2)
        have hnk : n * qRes.2.1 ≤ n * kCap := Nat.mul_le_mul_left n hk_le
        dsimp only [sc, n, skSl, qolSl, qOut] at hwc hnk ⊢; omega
      dsimp only [sc, skSl, qolSl, qOut] at hs1_c hs2_c h2c ⊢; omega
    · rw [if_neg h2]
      by_cases h1 : (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))).1.1 = 1 ∧
          (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))).1.2.1 = 1 ∧
          0 < (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))).1.2.2
      · rw [if_pos h1]
        set qOut := qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2))
        have h1c : mmwuHandleOut1Reg.plan.cost (qOut, (qRes.2.1, s)) ≤
            3 * (n + m) + 10 := by
          dsimp only [mmwuHandleOut1Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
            VerifiedRegion.first_cost, VerifiedRegion.action_cost]
          have hx := snapLoopReg_cost
            ((m, 0, t * m, sc.2.1.2.2.1, qOut.1.2.2, sc.2.1.2.2.1 * ((n + m) * sc.1.1.2.2.1)),
              (qOut.2.1, s.2.2.1.1))
          have hd := snapLoopReg_cost
            ((n, 0, t * n, sc.2.1.2.2.1, qOut.1.2.2, sc.2.1.2.2.1),
              (qOut.2.2.1, s.2.2.1.2))
          dsimp only [sc, n, m, t, skSl, qolSl, qOut] at hx hd ⊢; omega
        dsimp only [sc, skSl, qolSl, qOut] at hs1_c hs2_c h1c ⊢; omega
      · rw [if_neg h1]
        have hf2 : mmwuHandleFail2Reg.plan.cost
            (qolRun (qRes.2.2, mmwuSliceBitsFn ((s.1.2.2.2 + skSl, qolSl), s.2.2.2.2)), (qRes.2.1, s)) = 1 := rfl
        rw [hf2]; omega
  · rw [if_neg hok]
    have hf1 : mmwuStepFail1Reg.plan.cost (qRes, s) = 1 := rfl
    rw [hf1]; omega

/-- Tape-prefix determinism of `mmwuStepFn`: round `t` reads ONLY bits in
`[off0 + t * (skSl + qolSl), off0 + (t + 1) * (skSl + qolSl))`! -/
private theorem mmwuSliceBits_prefix_eq {off len : ℕ} {xs1 xs2 : List ℕ}
    (heq : ∀ i < len, xs1.getD (off + i) 0 = xs2.getD (off + i) 0) :
    mmwuSliceBitsFn ((off, len), xs1) = mmwuSliceBitsFn ((off, len), xs2) := by
  apply List.ext_getElem (by simp [mmwuSliceBitsFn])
  intro i h1 _
  have hilt : i < len := by simpa [mmwuSliceBitsFn] using h1
  simp only [mmwuSliceBitsFn, List.getElem_map, List.getElem_range]
  rw [heq i hilt]

/-- Unconditional loop-output invariants for `mmwuCheckKeepFn` (holds for ALL `xs : List ℕ`!). -/
theorem mmwuCheckKeepFn_inv (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (par : MMWUParams) (off0 : ℕ) (xs : List ℕ) :
    let res := mmwuCheckKeepFn skRun qolRun (off0, par, xs)
    let sc := par.1; let n := sc.1.1.1; let kCap := sc.2.2.1; let wCap := sc.2.2.2.2.2
    res.1 = (par, xs) ∧
    (res.2.1.1 = 0 ∨ res.2.1.1 = 1) ∧
    (res.2.1.1 = 1 → res.2.1.2 = 1 ∨ res.2.1.2 = 2) ∧
    (res.2.1.1 = 1 ∧ res.2.1.2 = 1 →
      1 ≤ res.2.2.1.1 ∧ res.2.2.1.1 ≤ kCap ∧ 0 < res.2.2.1.2 ∧ res.2.2.1.2 ≤ wCap ∧
      res.2.2.2.length = n * res.2.2.1.1 ∧ ∀ p ∈ res.2.2.2, p.1 ≤ wCap ∧ p.2 ≤ wCap) := by
  intro res sc n kCap wCap
  set m := sc.1.1.2.1; set T := sc.2.1.2.2.2
  have hrun : ∀ (k : ℕ) (s : MMWUState), k ≤ s.1.1 → MMWUHistInv sc par xs off0 s →
      MMWUHistInv sc par xs off0 (Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k s) := by
    intro k
    induction k with
    | zero => intro s _ h; simpa [Countdown.run] using h
    | succ k ih =>
      intro s hk hinv
      simp only [Countdown.run]
      split_ifs with hd
      · have hst0 : s.1.2.2.1 = 0 := by
          unfold mmwuDone at hd; by_contra hne; rw [if_neg hne] at hd; exact absurd hd (by decide)
        have hrem_step : (mmwuStepFn skRun qolRun s).1.1 = s.1.1 - 1 := by
          unfold mmwuStepFn; dsimp only; rw [if_pos hst0]; split_ifs <;> rfl
        exact ih (mmwuStepFn skRun qolRun s) (by omega)
          (mmwuStep_preserves_inv skRun qolRun par xs off0 s hinv (by omega))
      · exact hinv
  have hinit : MMWUHistInv sc par xs off0
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs)) := by
    unfold MMWUHistInv; dsimp only [T, m, n]
    refine ⟨rfl, by omega, fun _ => ⟨by omega, by simp⟩, by simp, by simp, ?_, ?_, fun hc => by omega⟩
    · intro i; by_cases hlt : i < sc.2.1.2.2.2 * sc.1.1.2.1
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
    · intro i; by_cases hlt : i < sc.2.1.2.2.2 * sc.1.1.1
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  have hfin := hrun T _ le_rfl hinit
  dsimp only [res, mmwuCheckKeepFn, Countdown.output, mmwuRem] at hfin ⊢
  refine ⟨hfin.1, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs with h1 h0
    · intro _; exact hfin.2.2.2.2.2.2.2 h1
    · intro hc; exact absurd hc.2 (by decide)
    · intro hc; exact absurd hc.1 (by decide)

/-- Full cost bound for `mmwuCheckKeepRegion` given a uniform per-round step cost bound `B_step`. -/
theorem mmwuCheckKeepRegion_cost_le
    {skRun : List ℕ × List ℕ → Output} (skReg : VerifiedRegion skRun)
    {qolRun : QOLFlat × List ℕ → QOLOut} (qolReg : VerifiedRegion qolRun)
    (par : MMWUParams) (off0 : ℕ) (xs : List ℕ) (B_step : ℕ)
    (hstep_cost : ∀ s : MMWUState, MMWUHistInv par.1 par xs off0 s →
      1 ≤ s.1.1 → s.1.2.2.1 = 0 → (mmwuStepRegion skReg qolReg).plan.cost s ≤ B_step) :
    let sc := par.1; let n := sc.1.1.1; let m := sc.1.1.2.1; let T := sc.2.1.2.2.2
    (mmwuCheckKeepRegion skReg qolReg).plan.cost (off0, par, xs) ≤
      6 * (T * m) + 6 * (T * n) + T * (B_step + 2) + 40 := by
  intro sc n m T
  have hinit : MMWUHistInv sc par xs off0
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs)) := by
    unfold MMWUHistInv; dsimp only [T, m, n]
    refine ⟨rfl, by omega, fun _ => ⟨by omega, by simp⟩, by simp, by simp, ?_, ?_, fun hc => by omega⟩
    · intro i; by_cases hlt : i < sc.2.1.2.2.2 * sc.1.1.2.1
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
    · intro i; by_cases hlt : i < sc.2.1.2.2.2 * sc.1.1.1
      · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
      · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  have hch : Countdown.charge mmwuDone (mmwuStepFn skRun qolRun)
      (mmwuStepRegion skReg qolReg).plan.cost T
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0), (par, xs)) ≤
      T * (B_step + 2) + 1 := by
    have aux : ∀ (k : ℕ) (s : MMWUState), k ≤ s.1.1 → MMWUHistInv sc par xs off0 s →
        Countdown.charge mmwuDone (mmwuStepFn skRun qolRun)
          (mmwuStepRegion skReg qolReg).plan.cost k s ≤ k * (B_step + 2) + 1 := by
      intro k
      induction k with
      | zero => intro s _ _; simp [Countdown.charge]
      | succ k ih =>
        intro s hk hinv
        simp only [Countdown.charge]
        split_ifs with hd
        · have hst0 : s.1.2.2.1 = 0 := by
            unfold mmwuDone at hd; by_contra hne; rw [if_neg hne] at hd; exact absurd hd (by decide)
          have hrem_step : (mmwuStepFn skRun qolRun s).1.1 = s.1.1 - 1 := by
            unfold mmwuStepFn; dsimp only; rw [if_pos hst0]; split_ifs <;> rfl
          have hp := hstep_cost s hinv (by omega) hst0
          have hr := ih (mmwuStepFn skRun qolRun s) (by omega)
            (mmwuStep_preserves_inv skRun qolRun par xs off0 s hinv (by omega))
          rw [Nat.succ_mul]; omega
        · omega
    exact aux T _ le_rfl hinit
  dsimp only [mmwuCheckKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    mmwuInitStateReg, mmwuPackFinReg, mmwuPackFinOkReg, mmwuPackFinOtherReg,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, VerifiedRegion.branch_cost,
    mmwuLoopRegion, VerifiedRegion.countdown, Countdown.metered, mmwuRem]
  rw [emptyPairsRegion_cost, zerosRegion_cost, zerosRegion_cost]
  dsimp only [sc, n, m, T] at hch ⊢
  split_ifs
  · omega
  · omega

private theorem mmwuRun_step (f : MMWUState → MMWUState) (m : ℕ) (s : MMWUState) :
    Countdown.run mmwuDone f (m + 1) s =
      if mmwuDone (Countdown.run mmwuDone f m s) = 0 then f (Countdown.run mmwuDone f m s)
      else Countdown.run mmwuDone f m s := by
  induction m generalizing s with
  | zero => simp [Countdown.run]
  | succ m ih =>
    by_cases hd : mmwuDone s = 0
    · simp only [Countdown.run, if_pos hd]; exact ih (f s)
    · simp only [Countdown.run, if_neg hd]

private theorem mmwuRun_preserves_inv (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (par : MMWUParams) (xs : List ℕ) (off0 : ℕ) :
    ∀ (k : ℕ) (s : MMWUState), k ≤ s.1.1 → MMWUHistInv par.1 par xs off0 s →
      MMWUHistInv par.1 par xs off0 (Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k s) := by
  intro k
  induction k with
  | zero => intro s _ hi; simpa [Countdown.run] using hi
  | succ k ih =>
    intro s hk hi
    simp only [Countdown.run]
    split_ifs with hd
    · have hst0 : s.1.2.2.1 = 0 := by
        unfold mmwuDone at hd; by_contra hne; rw [if_neg hne] at hd; exact absurd hd (by decide)
      have hrem_step : (mmwuStepFn skRun qolRun s).1.1 = s.1.1 - 1 := by
        unfold mmwuStepFn; dsimp only; rw [if_pos hst0]; split_ifs <;> rfl
      exact ih _ (by omega) (mmwuStep_preserves_inv skRun qolRun par xs off0 s hi (by omega))
    · exact hi

private theorem mmwuInit_histInv (par : MMWUParams) (xs : List ℕ) (off0 n m T : ℕ)
    (hn : par.1.1.1.1 = n) (hm : par.1.1.1.2.1 = m) (hT : par.1.2.1.2.2.2 = T) :
    MMWUHistInv par.1 par xs off0
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
        (par, xs)) := by
  unfold MMWUHistInv; dsimp only; rw [hn, hm, hT]
  refine ⟨rfl, by omega, fun _ => ⟨by omega, by simp⟩, by simp, by simp, ?_, ?_, fun hc => by omega⟩
  · intro i; by_cases hlt : i < T * m
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
    · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _
  · intro i; by_cases hlt : i < T * n
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]; exact Nat.zero_le _
    · rw [List.getD_eq_default _ _ (by simp; omega)]; exact Nat.zero_le _

private theorem mmwuStep_prefix_eq (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (s1 s2 : MMWUState)
    (h1 : s1.1 = s2.1) (h2 : s1.2.1 = s2.2.1) (h3 : s1.2.2.1 = s2.2.2.1)
    (hp : s1.2.2.2.1 = s2.2.2.2.1)
    (hsl1 : mmwuSliceBitsFn ((s2.1.2.2.2, s2.2.2.2.1.1.2.2.2.1), s1.2.2.2.2) =
            mmwuSliceBitsFn ((s2.1.2.2.2, s2.2.2.2.1.1.2.2.2.1), s2.2.2.2.2))
    (hsl2 : mmwuSliceBitsFn ((s2.1.2.2.2 + s2.2.2.2.1.1.2.2.2.1, s2.2.2.2.1.1.2.2.2.2.1), s1.2.2.2.2) =
            mmwuSliceBitsFn ((s2.1.2.2.2 + s2.2.2.2.1.1.2.2.2.1, s2.2.2.2.1.1.2.2.2.2.1), s2.2.2.2.2)) :
    (mmwuStepFn skRun qolRun s1).1 = (mmwuStepFn skRun qolRun s2).1 ∧
    (mmwuStepFn skRun qolRun s1).2.1 = (mmwuStepFn skRun qolRun s2).2.1 ∧
    (mmwuStepFn skRun qolRun s1).2.2.1 = (mmwuStepFn skRun qolRun s2).2.2.1 := by
  rcases s1 with ⟨a1, b1, c1, p1, x1⟩
  rcases s2 with ⟨a2, b2, c2, p2, x2⟩
  dsimp only at h1 h2 h3 hp hsl1 hsl2
  subst h1 h2 h3 hp
  unfold mmwuStepFn; dsimp only
  rw [hsl1, hsl2]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem mmwuRun_prefix_agree (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (par : MMWUParams) (off0 n m T : ℕ)
    (hn : par.1.1.1.1 = n) (hm : par.1.1.1.2.1 = m) (hT : par.1.2.1.2.2.2 = T) :
    ∀ (k : ℕ), k ≤ T → ∀ (xs1 xs2 : List ℕ),
      (∀ i < off0 + k * (par.1.2.2.2.1 + par.1.2.2.2.2.1), xs1.getD i 0 = xs2.getD i 0) →
      let init1 : MMWUState :=
        ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
          (par, xs1))
      let init2 : MMWUState :=
        ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
          (par, xs2))
      let s1 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k init1
      let s2 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k init2
      s1.1 = s2.1 ∧ s1.2.1 = s2.2.1 ∧ s1.2.2.1 = s2.2.2.1 := by
  set skSl := par.1.2.2.2.1
  set qolSl := par.1.2.2.2.2.1
  have ht_le_k : ∀ q st,
      (Countdown.run mmwuDone (mmwuStepFn skRun qolRun) q st).1.2.1 ≤ st.1.2.1 + q := by
    intro q; induction q with
    | zero => intro st; simp [Countdown.run]
    | succ q ihq =>
      intro st; simp only [Countdown.run]; split_ifs
      · have hs : (mmwuStepFn skRun qolRun st).1.2.1 ≤ st.1.2.1 + 1 := by
          unfold mmwuStepFn; dsimp only; split_ifs <;> (try dsimp only) <;> omega
        have := ihq (mmwuStepFn skRun qolRun st); omega
      · omega
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [Countdown.run]
  | succ k ihk =>
    intro hk xs1 xs2 hagree
    have hprev := ihk (by omega) xs1 xs2 fun i hi => hagree i (by
      have : k * (skSl + qolSl) ≤ (k + 1) * (skSl + qolSl) :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega)
    obtain ⟨h1, h2, h3⟩ := hprev
    dsimp only
    rw [mmwuRun_step, mmwuRun_step]
    set init1 : MMWUState :=
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
        (par, xs1))
    set init2 : MMWUState :=
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * m) 0, List.replicate (T * n) 0),
        (par, xs2))
    set s1 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k init1
    set s2 := Countdown.run mmwuDone (mmwuStepFn skRun qolRun) k init2
    have hdone : mmwuDone s1 = mmwuDone s2 := by unfold mmwuDone; rw [h1]
    rw [hdone]
    by_cases hd : mmwuDone s2 = 0
    · rw [if_pos hd, if_pos hd]
      have hst0_2 : s2.1.2.2.1 = 0 := by
        unfold mmwuDone at hd; by_contra hne; rw [if_neg hne] at hd; exact absurd hd (by decide)
      have hinv1 := mmwuRun_preserves_inv skRun qolRun par xs1 off0 k init1
        (by change k ≤ T; omega) (mmwuInit_histInv par xs1 off0 n m T hn hm hT)
      have hinv2 := mmwuRun_preserves_inv skRun qolRun par xs2 off0 k init2
        (by change k ≤ T; omega) (mmwuInit_histInv par xs2 off0 n m T hn hm hT)
      have ht2 : s2.1.2.1 ≤ k := by
        have h := ht_le_k k init2
        change s2.1.2.1 ≤ 0 + k at h; omega
      have hoff2 : s2.1.2.2.2 = off0 + s2.1.2.1 * (skSl + qolSl) := (hinv2.2.2.1 hst0_2).2
      have hpar1 : s1.2.2.2.1 = par := congrArg Prod.fst hinv1.1
      have hpar2 : s2.2.2.2.1 = par := congrArg Prod.fst hinv2.1
      have hxs1 : s1.2.2.2.2 = xs1 := congrArg Prod.snd hinv1.1
      have hxs2 : s2.2.2.2.2 = xs2 := congrArg Prod.snd hinv2.1
      have hsl1 : mmwuSliceBitsFn ((s2.1.2.2.2, s2.2.2.2.1.1.2.2.2.1), s1.2.2.2.2) =
          mmwuSliceBitsFn ((s2.1.2.2.2, s2.2.2.2.1.1.2.2.2.1), s2.2.2.2.2) := by
        rw [hpar2, hxs1, hxs2]
        apply mmwuSliceBits_prefix_eq; intro i hi; apply hagree
        have hmul : s2.1.2.1 * (skSl + qolSl) ≤ k * (skSl + qolSl) :=
          Nat.mul_le_mul_right _ ht2
        have hring : (k + 1) * (skSl + qolSl) = k * (skSl + qolSl) + skSl + qolSl := by ring
        omega
      have hsl2 : mmwuSliceBitsFn ((s2.1.2.2.2 + s2.2.2.2.1.1.2.2.2.1, s2.2.2.2.1.1.2.2.2.2.1), s1.2.2.2.2) =
          mmwuSliceBitsFn ((s2.1.2.2.2 + s2.2.2.2.1.1.2.2.2.1, s2.2.2.2.1.1.2.2.2.2.1), s2.2.2.2.2) := by
        rw [hpar2, hxs1, hxs2]
        apply mmwuSliceBits_prefix_eq; intro i hi; apply hagree
        have hmul : s2.1.2.1 * (skSl + qolSl) ≤ k * (skSl + qolSl) :=
          Nat.mul_le_mul_right _ ht2
        have hring : (k + 1) * (skSl + qolSl) = k * (skSl + qolSl) + skSl + qolSl := by ring
        omega
      exact mmwuStep_prefix_eq skRun qolRun s1 s2 h1 h2 h3 (by rw [hpar1, hpar2]) hsl1 hsl2
    · rw [if_neg hd, if_neg hd]; exact ⟨h1, h2, h3⟩

private theorem mmwuStepFn_eq_out1 (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (st : MMWUState)
    (hst0 : st.1.2.2.1 = 0)
    (k : ℕ) (qFlat : QOLFlat)
    (hqRes : (sketchOutToQolKeepFn (st.2.2.2.1,
      skRun ((emitSketchKeepFn ((st.2.2.2.1.1, st.1.2.1), (st.2.2.2.1.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, st.2.2.2.1.1.2.2.2.1), st.2.2.2.2)))).2 = (1, k, qFlat))
    (hq1 : let qOut := qolRun (qFlat,
        mmwuSliceBitsFn ((st.1.2.2.2 + st.2.2.2.1.1.2.2.2.1, st.2.2.2.1.1.2.2.2.2.1), st.2.2.2.2))
      qOut.1.1 = 1 ∧ qOut.1.2.1 = 1 ∧ 0 < qOut.1.2.2) :
    let sc := st.2.2.2.1.1
    let qOut := qolRun (qFlat,
      mmwuSliceBitsFn ((st.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), st.2.2.2.2))
    let newX := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
      ((sc.1.1.2.1, 0, st.1.2.1 * sc.1.1.2.1, sc.2.1.2.2.1, qOut.1.2.2,
        sc.2.1.2.2.1 * ((sc.1.1.1 + sc.1.1.2.1) * sc.1.1.2.2.1)), (qOut.2.1, st.2.2.1.1))).2.2
    let newD := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
      ((sc.1.1.1, 0, st.1.2.1 * sc.1.1.1, sc.2.1.2.2.1, qOut.1.2.2, sc.2.1.2.2.1),
        (qOut.2.2.1, st.2.2.1.2))).2.2
    mmwuStepFn skRun qolRun st =
      ((st.1.1 - 1, st.1.2.1 + 1, 0, st.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1),
        st.2.1, (newX, newD), st.2.2.2) := by
  unfold mmwuStepFn; dsimp only
  rw [if_pos hst0, hqRes]; dsimp only
  rw [if_pos rfl, if_neg (by omega), if_pos hq1]

private theorem mmwuStepFn_eq_out2 (skRun : List ℕ × List ℕ → Output)
    (qolRun : QOLFlat × List ℕ → QOLOut) (st : MMWUState)
    (hst0 : st.1.2.2.1 = 0)
    (k : ℕ) (qFlat : QOLFlat)
    (hqRes : (sketchOutToQolKeepFn (st.2.2.2.1,
      skRun ((emitSketchKeepFn ((st.2.2.2.1.1, st.1.2.1), (st.2.2.2.1.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, st.2.2.2.1.1.2.2.2.1), st.2.2.2.2)))).2 = (1, k, qFlat))
    (hq2 : let qOut := qolRun (qFlat,
        mmwuSliceBitsFn ((st.1.2.2.2 + st.2.2.2.1.1.2.2.2.1, st.2.2.2.1.1.2.2.2.2.1), st.2.2.2.2))
      qOut.1.1 = 1 ∧ qOut.1.2.1 = 2)
    (hchk : let sc := st.2.2.2.1.1
      let qOut := qolRun (qFlat,
        mmwuSliceBitsFn ((st.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), st.2.2.2.2))
      let initOk := if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ sc.2.2.2.2.2 ∧
        qOut.2.2.2.length = sc.1.1.1 * k then 1 else 0
      (Countdown.output witChkRem witChkDone witChkStepFn
        ((sc.1.1.1 * k, 0, sc.2.2.2.2.2, initOk), qOut.2.2.2)).1.2.2.2 = 1) :
    let sc := st.2.2.2.1.1
    let qOut := qolRun (qFlat,
      mmwuSliceBitsFn ((st.1.2.2.2 + sc.2.2.2.1, sc.2.2.2.2.1), st.2.2.2.2))
    mmwuStepFn skRun qolRun st =
      ((st.1.1 - 1, st.1.2.1, 1, st.1.2.2.2 + sc.2.2.2.1 + sc.2.2.2.2.1),
        ((k, qOut.1.2.2), qOut.2.2.2), st.2.2.1, st.2.2.2) := by
  unfold mmwuStepFn; dsimp only
  rw [if_pos hst0, hqRes]; dsimp only
  rw [if_pos rfl, if_pos hq2]
  rw [if_pos hchk]

/-- Per-round invariant held on every good tape after `r ≤ T` MMWU rounds. -/
private def MMWUGoodInv {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) (kCap : ℕ)
    (r : ℕ) (st : MMWUState) : Prop :=
  let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
  (st.1.2.2.1 = 1 ∧
    1 ≤ st.2.1.1.1 ∧ st.2.1.1.1 ≤ kCap ∧ 0 < st.2.1.1.2 ∧ st.2.1.2.length = d.n * st.2.1.1.1 ∧
    let fTilde : Fin d.n → Fin st.2.1.1.1 → ℝ := fun v c =>
      readNumber st.2.1.1.2 (st.2.1.2.getD (v.val * st.2.1.1.1 + c.val) (0, 0))
    IsCentred (d.toMeasure h) fTilde ∧ 0 < normSq (d.toMeasure h) fTilde ∧
    IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
      (normalizeEmbed (d.toMeasure h) fTilde) ∧
    embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) fTilde) ≤
      (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d j) ∨
  (st.1.2.2.1 = 0 ∧ st.1.2.1 = r ∧
    ∃ (xs_ex : Fin r → Fin d.m → ℝ) (ds_ex : Fin r → Fin d.n → ℝ),
      let xs' : Fin r → Fin d.m → ℝ := fun s e => (st.2.2.1.1.getD (s.val * d.m + e.val) 0 : ℝ) / D_h
      let ds' : Fin r → Fin d.n → ℝ := fun s v => (st.2.2.1.2.getD (s.val * d.n + v.val) 0 : ℝ) / D_h
      (∀ s, IsInDomainD d.toDigraph (d.toCapacities h) (xs_ex s) (ds_ex s)) ∧
      (∀ s e, 0 ≤ xs' s e ∧ xs' s e ≤ xs_ex s e ∧ xs_ex s e - xs' s e ≤ 1 / (D_h : ℝ)) ∧
      (∀ s v, 0 ≤ ds' s v ∧ ds' s v ≤ ds_ex s v ∧ ds_ex s v - ds' s v ≤ 1 / (D_h : ℝ)) ∧
      (∀ s : Fin r,
        let M' : Fin r → Matrix (Fin d.n) (Fin d.n) ℝ :=
          fun u => regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j)
            (solveEps0Real d.U d.eps) d.effKappa (xs' u) (ds' u)
        let W' := projU (d.toMeasure h) * NormedSpace.exp ((-(solveEps0Real d.U d.eps / 4)) •
          ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val < s.val), M' u) * projU (d.toMeasure h)
        let Q' := (W'.trace)⁻¹ • W'
        1 / 2 + (21 / 32 : ℝ) * solveEps0Real d.U d.eps ≤
          (regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j)
            (solveEps0Real d.U d.eps) d.effKappa (xs_ex s) (ds_ex s) * Q').trace))

private theorem mmwuGoodRoundStep
    {skRun : List ℕ × List ℕ → Output} {qolRun : QOLFlat × List ℕ → QOLOut}
    {d : DirectedSpectralData} (h : d.Valid) {j r : ℕ} (hr1 : r + 1 ≤ mmwuRoundCount d.n d.U d.eps)
    (par : MMWUParams)
    (hpar_eq :
      let sc := par.1; let g := par.2
      sc.1.1.1 = d.n ∧ sc.1.1.2.1 = d.m ∧ sc.1.1.2.2.1 = d.U ∧ sc.1.1.2.2.2 = d.piTotal ∧
      sc.1.2.1 = sigmaGridNum d j ∧ sc.1.2.2.1 = sigmaGridDen d ∧
      sc.1.2.2.2.1 = solveEps0Den d.U d.eps ∧ sc.1.2.2.2.2 = solveDZeta d.U d.eps ∧
      sc.2.1.1 = solveEffKappaNum d ∧ sc.2.1.2.1 = solveEffKappaDen d ∧
      sc.2.1.2.2.1 = solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) ∧
      sc.2.1.2.2.2 = mmwuRoundCount d.n d.U d.eps ∧
      g = ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
           (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum)))
    (st : MMWUState) (xs : List ℕ) (off0 : ℕ)
    (hinv : MMWUHistInv par.1 par xs off0 st)
    (hst0 : st.1.2.2.1 = 0) (ht_eq : st.1.2.1 = r)
    (xs_ex : Fin r → Fin d.m → ℝ) (ds_ex : Fin r → Fin d.n → ℝ)
    (hdom : ∀ s, IsInDomainD d.toDigraph (d.toCapacities h) (xs_ex s) (ds_ex s))
    (hxs'_b : ∀ s e,
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let x' := (st.2.2.1.1.getD (s.val * d.m + e.val) 0 : ℝ) / D_h
      0 ≤ x' ∧ x' ≤ xs_ex s e ∧ xs_ex s e - x' ≤ 1 / (D_h : ℝ))
    (hds'_b : ∀ s v,
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let d' := (st.2.2.1.2.getD (s.val * d.n + v.val) 0 : ℝ) / D_h
      0 ≤ d' ∧ d' ≤ ds_ex s v ∧ ds_ex s v - d' ≤ 1 / (D_h : ℝ))
    (hpay_prev : ∀ s : Fin r,
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let M' : Fin r → Matrix (Fin d.n) (Fin d.n) ℝ := fun u =>
        regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j) (solveEps0Real d.U d.eps)
          d.effKappa (fun e => (st.2.2.1.1.getD (u.val * d.m + e.val) 0 : ℝ) / D_h)
          (fun v => (st.2.2.1.2.getD (u.val * d.n + v.val) 0 : ℝ) / D_h)
      let W' := projU (d.toMeasure h) * NormedSpace.exp ((-(solveEps0Real d.U d.eps / 4)) •
        ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val < s.val), M' u) * projU (d.toMeasure h)
      let Q' := (W'.trace)⁻¹ • W'
      1 / 2 + (21 / 32 : ℝ) * solveEps0Real d.U d.eps ≤
        (regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j) (solveEps0Real d.U d.eps)
          d.effKappa (xs_ex s) (ds_ex s) * Q').trace)
    (hQol_sound : ∀ (I : QOLQuery) (hI : I.Valid) (xs' : List ℕ),
      (qolRun (I.toFlat, xs')).1.1 = 1 → I.Accepts hI (qolRun (I.toFlat, xs')))
    (hSk_good :
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) r D_h st.2.2.1.1 st.2.2.1.2
      let hS := mkMMWUSketchInstance_valid h (by
        unfold sigmaGridNum; exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
          (by have := sigmaGridB_pos d; omega)) (sigmaGridDen_pos h) (solveDHist_pos h)
        st.2.2.1.1 st.2.2.1.2
      let ySk := skRun ((emitSketchKeepFn ((par.1, r), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, par.1.2.2.2.1), xs))
      ySk.1 = 1 ∧ SketchInput.accepts ⟨S, hS⟩ ySk ∧ (ySk.2.2.1.getD 0 (0, 0)).1 ≤ par.1.2.2.1)
    (hQol_good :
      let ySk := skRun ((emitSketchKeepFn ((par.1, r), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, par.1.2.2.2.1), xs))
      let k := (ySk.2.2.1.getD 0 (0, 0)).1
      let I := recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k ySk.2.2.2
      I.Valid →
        let qOut := qolRun (I.toFlat, mmwuSliceBitsFn ((st.1.2.2.2 + par.1.2.2.2.1, par.1.2.2.2.2.1), xs))
        qOut.1.1 = 1 ∧ qOut.1.2.2 ≤ par.1.2.2.2.2.2 ∧
        ∀ p ∈ qOut.2.2.2, p.1 ≤ par.1.2.2.2.2.2 ∧ p.2 ≤ par.1.2.2.2.2.2) :
    MMWUGoodInv h j par.1.2.2.1 (r + 1) (mmwuStepFn skRun qolRun st) := by
  set sc := par.1
  set T := mmwuRoundCount d.n d.U d.eps
  set skSl := sc.2.2.2.1
  set qolSl := sc.2.2.2.2.1
  set D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
  have hσN_pos : 1 ≤ sigmaGridNum d j := by
    unfold sigmaGridNum
    exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
      (by have := sigmaGridB_pos d; omega)
  have hσD_pos : 1 ≤ sigmaGridDen d := sigmaGridDen_pos h
  have hDh_pos : 1 ≤ D_h := solveDHist_pos h
  have hpar_st : st.2.2.2.1 = par := congrArg Prod.fst hinv.1
  have hxs_st : st.2.2.2.2 = xs := congrArg Prod.snd hinv.1
  set S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) r D_h st.2.2.1.1 st.2.2.1.2
  have hS : S.Valid := mkMMWUSketchInstance_valid h hσN_pos hσD_pos hDh_pos st.2.2.1.1 st.2.2.1.2
  set ySk := skRun ((emitSketchKeepFn ((sc, r), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
    mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
  obtain ⟨hy1, hyAcc, hykLe⟩ := hSk_good
  set k := (ySk.2.2.1.getD 0 (0, 0)).1
  have hbridge := recenterNormQolQuery_of_sketchAccepts h hσN_pos hσD_pos hDh_pos
    (t := r) (D_hist := D_h) (xHist := st.2.2.1.1) (dHist := st.2.2.1.2)
    S hS rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hyAcc
  obtain ⟨hk_pos, hsInt_pos, hQol_transfer⟩ := hbridge
  set I := recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k ySk.2.2.2
  have hI : I.Valid := recenterNormQolQuery_valid h hσN_pos hσD_pos hk_pos ySk.2.2.2 hsInt_pos
  have hqRes_eq : (sketchOutToQolKeepFn (par, ySk)).2 = (1, k, I.toFlat) := by
    have h1 := sketchOutToQolKeepFn_eq d sc ySk hpar_eq.1 hpar_eq.2.1 hpar_eq.2.2.1
      hpar_eq.2.2.2.1 hpar_eq.2.2.2.2.2.2.1 hpar_eq.2.2.2.2.2.2.2.2.1
      hpar_eq.2.2.2.2.2.2.2.2.2.1 ⟨hy1, hk_pos, hykLe⟩
    have hpar_mk : par = (sc, ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
        (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum))) := by
      cases par; simp only [Prod.mk.injEq]; exact ⟨rfl, hpar_eq.2.2.2.2.2.2.2.2.2.2.2.2⟩
    rw [hpar_mk, h1, if_pos hsInt_pos, hpar_eq.2.2.2.2.1, hpar_eq.2.2.2.2.2.1]
  have hqRes_st : (sketchOutToQolKeepFn (st.2.2.2.1,
      skRun ((emitSketchKeepFn ((st.2.2.2.1.1, st.1.2.1), (st.2.2.2.1.2, st.2.2.1.1, st.2.2.1.2))).2,
        mmwuSliceBitsFn ((st.1.2.2.2, st.2.2.2.1.1.2.2.2.1), st.2.2.2.2)))).2 = (1, k, I.toFlat) := by
    rw [hpar_st, hxs_st, ht_eq]; exact hqRes_eq
  have hQol_ok := hQol_good hI
  set qOut := qolRun (I.toFlat, mmwuSliceBitsFn ((st.1.2.2.2 + skSl, qolSl), xs))
  have hqAcc : I.Accepts hI qOut := hQol_sound I hI _ hQol_ok.1
  obtain ⟨hqFl, hqDen_pos, hqOut12, hq1_spec, hq2_spec⟩ := hqAcc
  rcases hqOut12 with hqOut1 | hqOut2
  · have hstep_eq := mmwuStepFn_eq_out1 skRun qolRun st hst0 k I.toFlat hqRes_st (by
      rw [hpar_st, hxs_st]; exact ⟨hqFl, hqOut1, hqDen_pos⟩)
    rw [hstep_eq]; unfold MMWUGoodInv; right
    dsimp only
    rw [hpar_st, hxs_st, ht_eq]
    set newX := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
      ((sc.1.1.2.1, 0, r * sc.1.1.2.1, sc.2.1.2.2.1, qOut.1.2.2,
        sc.2.1.2.2.1 * ((sc.1.1.1 + sc.1.1.2.1) * sc.1.1.2.2.1)), (qOut.2.1, st.2.2.1.1))).2.2
    set newD := (Countdown.output snapLoopRem snapLoopDone snapLoopStepFn
      ((sc.1.1.1, 0, r * sc.1.1.1, sc.2.1.2.2.1, qOut.1.2.2, sc.2.1.2.2.1),
        (qOut.2.2.1, st.2.2.1.2))).2.2
    have htr := hQol_transfer hsInt_pos qOut ⟨hqFl, hqDen_pos, Or.inl hqOut1, hq1_spec, hq2_spec⟩ hqOut1
    obtain ⟨hdom_r, hpay_r⟩ := htr
    set x_r : Fin d.m → ℝ := fun e => (qOut.2.1.getD e.val 0 : ℝ) / qOut.1.2.2
    set d_r : Fin d.n → ℝ := fun v => (qOut.2.2.1.getD v.val 0 : ℝ) / qOut.1.2.2
    have hsnX := snapLoop_spec (r * d.m) D_h qOut.1.2.2 (D_h * ((d.n + d.m) * d.U))
      qOut.2.1 d.m 0 st.2.2.1.1
    have hsnD := snapLoop_spec (r * d.n) D_h qOut.1.2.2 D_h qOut.2.2.1 d.n 0 st.2.2.1.2
    have hnewX_eq : newX = (Countdown.run snapLoopDone snapLoopStepFn d.m
        ((d.m, 0, r * d.m, D_h, qOut.1.2.2, D_h * ((d.n + d.m) * d.U)), (qOut.2.1, st.2.2.1.1))).2.2 := by
      dsimp only [newX, Countdown.output, snapLoopRem]
      rw [hpar_eq.1, hpar_eq.2.1, hpar_eq.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1]
    have hnewD_eq : newD = (Countdown.run snapLoopDone snapLoopStepFn d.n
        ((d.n, 0, r * d.n, D_h, qOut.1.2.2, D_h), (qOut.2.2.1, st.2.2.1.2))).2.2 := by
      dsimp only [newD, Countdown.output, snapLoopRem]
      rw [hpar_eq.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1]
    have hxLen_st : st.2.2.1.1.length = T * d.m := by
      have := hinv.2.2.2.1; rw [hpar_eq.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1] at this; exact this
    have hdLen_st : st.2.2.1.2.length = T * d.n := by
      have := hinv.2.2.2.2.1; rw [hpar_eq.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1] at this; exact this
    have hx_old : ∀ (u : Fin r) (e : Fin d.m),
        newX.getD (u.val * d.m + e.val) 0 = st.2.2.1.1.getD (u.val * d.m + e.val) 0 := fun u e => by
      rw [hnewX_eq]
      have hlt_u : u.val * d.m + e.val < r * d.m + 0 := by
        have h1 := Nat.mul_le_mul_right d.m u.isLt; rw [Nat.succ_mul] at h1; omega
      exact hsnX.2.1 _ (Or.inl hlt_u)
    have hd_old : ∀ (u : Fin r) (v : Fin d.n),
        newD.getD (u.val * d.n + v.val) 0 = st.2.2.1.2.getD (u.val * d.n + v.val) 0 := fun u v => by
      rw [hnewD_eq]
      have hlt_u : u.val * d.n + v.val < r * d.n + 0 := by
        have h1 := Nat.mul_le_mul_right d.n u.isLt; rw [Nat.succ_mul] at h1; omega
      exact hsnD.2.1 _ (Or.inl hlt_u)
    refine ⟨rfl, rfl, Fin.snoc xs_ex x_r, Fin.snoc ds_ex d_r, ?_, ?_, ?_, ?_⟩
    · intro s; exact Fin.lastCases (by simpa using hdom_r) (fun u => by simpa using hdom u) s
    · intro s e
      refine Fin.lastCases ?_ ?_ s
      · simp only [Fin.val_last, Fin.snoc_last]; rw [hnewX_eq]
        have hlt : r * d.m + 0 + e.val < st.2.2.1.1.length := by
          rw [hxLen_st]; have h1 := Nat.mul_le_mul_right d.m hr1; rw [Nat.succ_mul] at h1; omega
        have hget := hsnX.2.2.1 e.val e.isLt hlt
        simp only [Nat.add_zero, Nat.zero_add] at hget; rw [hget]
        have hsn := snapX_nonbinding h hDh_pos hqDen_pos
          (xNum := fun e' : Fin d.m => qOut.2.1.getD e'.val 0) hdom_r e
        exact ⟨by positivity, hsn.2.1, hsn.2.2⟩
      · intro u; simp only [Fin.val_castSucc, Fin.snoc_castSucc]; rw [hx_old u e]; exact hxs'_b u e
    · intro s v
      refine Fin.lastCases ?_ ?_ s
      · simp only [Fin.val_last, Fin.snoc_last]; rw [hnewD_eq]
        have hlt : r * d.n + 0 + v.val < st.2.2.1.2.length := by
          rw [hdLen_st]; have h1 := Nat.mul_le_mul_right d.n hr1; rw [Nat.succ_mul] at h1; omega
        have hget := hsnD.2.2.1 v.val v.isLt hlt
        simp only [Nat.add_zero, Nat.zero_add] at hget; rw [hget]
        have hsn := snapD_nonbinding h hDh_pos hqDen_pos
          (dNum := fun v' : Fin d.n => qOut.2.2.1.getD v'.val 0) hdom_r v
        exact ⟨by positivity, hsn.2.1, hsn.2.2⟩
      · intro u; simp only [Fin.val_castSucc, Fin.snoc_castSucc]; rw [hd_old u v]; exact hds'_b u v
    · intro s
      refine Fin.lastCases ?_ ?_ s
      · simp only [Fin.snoc_last]
        have hπ_S : S.probMeasure hS = d.toMeasure h := by
          unfold SketchInstance.probMeasure DirectedSpectralData.toMeasure; congr 1
        have hσ_S : S.σReal = sigmaGrid d j := rfl
        have hε_S : S.ε₀Real = solveEps0Real d.U d.eps := by
          unfold SketchInstance.ε₀Real solveEps0Real; simp [S, mkMMWUSketchInstance]
        have hκ_S : S.κReal = d.effKappa := solveEffKappa_eq
        have hη_S : S.ηReal = solveEps0Real d.U d.eps / 4 := by
          unfold SketchInstance.ηReal solveEps0Real
          dsimp only [S, mkMMWUSketchInstance]
          unfold solveEtaDen; push_cast; ring
        let M_all : Fin (r + 1) → Matrix (Fin d.n) (Fin d.n) ℝ := fun u =>
          regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j) (solveEps0Real d.U d.eps)
            d.effKappa
            (fun e => (newX.getD (u.val * d.m + e.val) 0 : ℝ) / D_h)
            (fun v => (newD.getD (u.val * d.n + v.val) 0 : ℝ) / D_h)
        have hQ_eq := mmwuQ_eq_sketchQ (projU_isHermitian (d.toMeasure h))
          (projU_mul_self (d.toMeasure h)) M_all
          (fun u => (regLossMatrix_posSemidef _ _ (sigmaGrid_pos h j)
            (le_of_lt (solveEps0Real_pos h)) (dsd_effKappa_pos h)
            (fun _ => by positivity) (fun _ => by positivity)).1)
          (fun u => regLossMatrix_projU _ _ _ _ _ _ _)
          (solveEps0Real d.U d.eps / 4) (Fin.last r)
        dsimp only at hQ_eq
        have hC_eq : mmwuExpMatU S.digraph (S.probMeasure hS) S.σReal S.ε₀Real S.κReal S.ηReal
              S.xReal S.dReal =
            (solveEps0Real d.U d.eps / 4 / 2) •
              ∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) => u.val < (Fin.last r).val),
                (projU (d.toMeasure h) - M_all u) := by
          unfold mmwuExpMatU shiftedLossU
          rw [hπ_S, hσ_S, hε_S, hκ_S, hη_S]
          congr 1
          refine Finset.sum_bij (fun u _ => u.castSucc)
            (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
            (fun a _ b _ hab => Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hab))
            (fun u hu => ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun u _ => by
              dsimp only [M_all, S, mkMMWUSketchInstance]
              congr 2 <;> funext idx
              · exact congrArg (fun a : ℕ => (a : ℝ) / D_h) (hx_old u idx).symm
              · exact congrArg (fun a : ℕ => (a : ℝ) / D_h) (hd_old u idx).symm)
        rw [hC_eq, hπ_S, hσ_S, hε_S, hκ_S] at hpay_r
        have hpay_r' : 1 / 2 + 21 / 32 * solveEps0Real d.U d.eps ≤
            (regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j)
              (solveEps0Real d.U d.eps) d.effKappa x_r d_r *
             ((frobSq (NormedSpace.exp ((solveEps0Real d.U d.eps / 4 / 2) •
                ∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) => u.val < (Fin.last r).val),
                  (projU (d.toMeasure h) - M_all u)) * projU (d.toMeasure h)))⁻¹ •
              (NormedSpace.exp ((solveEps0Real d.U d.eps / 4 / 2) •
                ∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) => u.val < (Fin.last r).val),
                  (projU (d.toMeasure h) - M_all u)) * projU (d.toMeasure h) *
               (NormedSpace.exp ((solveEps0Real d.U d.eps / 4 / 2) •
                ∑ u ∈ Finset.univ.filter (fun u : Fin (r + 1) => u.val < (Fin.last r).val),
                  (projU (d.toMeasure h) - M_all u)) * projU (d.toMeasure h))ᵀ))).trace := hpay_r
        rw [hQ_eq] at hpay_r'
        exact hpay_r'
      · intro u
        simp only [Fin.snoc_castSucc]
        have hsum : (∑ w ∈ Finset.univ.filter (fun w : Fin (r + 1) => w.val < u.castSucc.val),
              regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j) (solveEps0Real d.U d.eps)
                d.effKappa
                (fun e => (newX.getD (w.val * d.m + e.val) 0 : ℝ) / D_h)
                (fun v => (newD.getD (w.val * d.n + v.val) 0 : ℝ) / D_h)) =
            ∑ w ∈ Finset.univ.filter (fun w : Fin r => w.val < u.val),
              regLossMatrix d.toDigraph (d.toMeasure h) (sigmaGrid d j) (solveEps0Real d.U d.eps)
                d.effKappa
                (fun e => (st.2.2.1.1.getD (w.val * d.m + e.val) 0 : ℝ) / D_h)
                (fun v => (st.2.2.1.2.getD (w.val * d.n + v.val) 0 : ℝ) / D_h) := by
          refine Finset.sum_bij
            (fun w hw => ⟨w.val, lt_trans (Finset.mem_filter.mp hw).2 u.isLt⟩)
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            (fun a _ b _ hab => Fin.ext (by simpa [Fin.ext_iff] using hab))
            (fun w hw => ⟨w.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hw).2⟩, Fin.ext rfl⟩)
            (fun w hw => by
              let w' : Fin r := ⟨w.val, lt_trans (Finset.mem_filter.mp hw).2 u.isLt⟩
              congr 1 <;> funext idx <;> [exact congrArg (fun a : ℕ => (a : ℝ) / D_h) (hx_old w' idx);
                exact congrArg (fun a : ℕ => (a : ℝ) / D_h) (hd_old w' idx)])
        rw [hsum]
        exact hpay_prev u
  · obtain ⟨hqLen, hqCent, hqNorm, hqBal, hqCost⟩ := hq2_spec hqOut2
    have hchk_eq : (Countdown.output witChkRem witChkDone witChkStepFn
        ((par.1.1.1.1 * k, 0, par.1.2.2.2.2.2,
          if 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ par.1.2.2.2.2.2 ∧
            qOut.2.2.2.length = par.1.1.1.1 * k then 1 else 0),
          qOut.2.2.2)).1.2.2.2 = 1 := by
      dsimp only [Countdown.output, witChkRem]
      rw [witChkLoop_spec_01 _ _ _ _ _ (by split_ifs <;> simp)]
      have hinit : 0 < qOut.1.2.2 ∧ qOut.1.2.2 ≤ par.1.2.2.2.2.2 ∧
          qOut.2.2.2.length = par.1.1.1.1 * k := by
        rw [hpar_eq.1]; exact ⟨hqDen_pos, hQol_ok.2.1, hqLen⟩
      have hloop : ∀ r' < par.1.1.1.1 * k,
          (qOut.2.2.2.getD (0 + r') (0, 0)).1 ≤ par.1.2.2.2.2.2 ∧
          (qOut.2.2.2.getD (0 + r') (0, 0)).2 ≤ par.1.2.2.2.2.2 := by
        intro r' hr'
        rw [Nat.zero_add]
        have hr'' : r' < qOut.2.2.2.length := by rw [hinit.2.2]; exact hr'
        rw [List.getD_eq_getElem _ _ hr'']
        exact hQol_ok.2.2 _ (List.getElem_mem hr'')
      rw [if_pos ⟨if_pos hinit, hloop⟩]
    have hstep_eq := mmwuStepFn_eq_out2 skRun qolRun st hst0 k I.toFlat hqRes_st
      (by rw [hpar_st, hxs_st]; exact ⟨hqFl, hqOut2⟩)
      (by rw [hpar_st, hxs_st]; exact hchk_eq)
    rw [hstep_eq]; unfold MMWUGoodInv; left
    dsimp only
    rw [hpar_st, hxs_st]
    refine ⟨rfl, hk_pos, hykLe, hqDen_pos, hqLen, hqCent, hqNorm, ?_, ?_⟩
    · have hκ_eq : I.κReal = d.effKappa := solveEffKappa_eq
      have hε_eq : I.ε₀Real = solveEps0Real d.U d.eps := by
        unfold QOLQuery.ε₀Real solveEps0Real; simp [I, recenterNormQolQuery]
      rw [hκ_eq, hε_eq] at hqBal; exact hqBal
    · have hσ_eq : I.σReal = sigmaGrid d j := rfl
      have hε_eq : I.ε₀Real = solveEps0Real d.U d.eps := by
        unfold QOLQuery.ε₀Real solveEps0Real; simp [I, recenterNormQolQuery]
      rw [hσ_eq, hε_eq] at hqCost; exact hqCost

private theorem tapeFraction_eq_zero_of_false {n : ℕ} {P : List Bool → Prop}
    (h : ∀ bs, ¬ P bs) : tapeFraction n P = 0 := by
  classical
  unfold tapeFraction
  have hempty : (Finset.univ.filter fun bits : Fin n → Fin 2 =>
      P ((List.ofFn bits).map finTwoEquiv)) = ∅ := by
    ext bits; simp [h]
  rw [hempty]; simp

private theorem tapeFraction_exists_fin_le {N T : ℕ} (P Q : Fin T → List Bool → Prop) (B : ℝ)
    (hP : ∀ r : Fin T, (tapeFraction N (P r) : ℝ) ≤ B)
    (hQ : ∀ r : Fin T, (tapeFraction N (Q r) : ℝ) ≤ B) :
    (tapeFraction N (fun bs => ∃ r : Fin T, P r bs ∨ Q r bs) : ℝ) ≤ 2 * (T : ℝ) * B := by
  classical
  have hcard : (Finset.univ.filter fun bits : Fin N → Fin 2 =>
        ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv) ∨ Q r ((List.ofFn bits).map finTwoEquiv)).card ≤
      ∑ r : Fin T,
        ((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card +
         (Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)).card) := by
    have hsub : (Finset.univ.filter fun bits : Fin N → Fin 2 =>
          ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv) ∨ Q r ((List.ofFn bits).map finTwoEquiv)) ⊆
        Finset.univ.biUnion fun r : Fin T =>
          (Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)) ∪
          (Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)) := by
      intro bits hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      obtain ⟨r, hr⟩ := hb
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun r _ => Finset.card_union_le _ _))
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard_r : ((Finset.univ.filter fun bits : Fin N → Fin 2 =>
        ∃ r : Fin T, P r ((List.ofFn bits).map finTwoEquiv) ∨ Q r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) ≤
      ∑ r : Fin T,
        (((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) +
         ((Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)).card : ℝ)) := by
    exact_mod_cast hcard
  unfold tapeFraction at hP hQ ⊢
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have hcard_r' : ((@Finset.filter _ (fun bits : Fin N → Fin 2 =>
        (fun bs => ∃ r : Fin T, P r bs ∨ Q r bs) ((List.ofFn bits).map finTwoEquiv))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ∑ r : Fin T,
        (((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) +
         ((Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)).card : ℝ)) := by
    refine le_trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ))
      (Finset.filter_congr_decidable _ _ _))) hcard_r
  refine le_trans (div_le_div_of_nonneg_right hcard_r' (le_of_lt hden_pos)) ?_
  rw [Finset.sum_div]
  calc ∑ r : Fin T,
          ((((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) +
            ((Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)).card : ℝ)) /
            (2 : ℝ) ^ N)
      = ∑ r : Fin T,
          (((Finset.univ.filter fun bits : Fin N → Fin 2 => P r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ N +
           ((Finset.univ.filter fun bits : Fin N → Fin 2 => Q r ((List.ofFn bits).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ N) :=
        Finset.sum_congr rfl fun r _ => add_div _ _ _
    _ ≤ ∑ _r : Fin T, (B + B) := by
        refine Finset.sum_le_sum fun r _ => add_le_add ?_ ?_
        · have h1 := hP r; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h1
          exact le_trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ) / (2 : ℝ) ^ N)
            (Finset.filter_congr_decidable _ _ _))) h1
        · have h2 := hQ r; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at h2
          exact le_trans (le_of_eq (congrArg (fun s : Finset _ => (s.card : ℝ) / (2 : ℝ) ^ N)
            (Finset.filter_congr_decidable _ _ _))) h2
    _ = 2 * (T : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem mmwuCheck_finish
    {skRun : List ℕ × List ℕ → Output} {qolRun : QOLFlat × List ℕ → QOLOut}
    {d : DirectedSpectralData} (h : d.Valid) {j off0 : ℕ}
    (par : MMWUParams) (xs : List ℕ)
    (hn : par.1.1.1.1 = d.n) (hm : par.1.1.1.2.1 = d.m)
    (hT : par.1.2.1.2.2.2 = mmwuRoundCount d.n d.U d.eps)
    (hfin : MMWUGoodInv h j par.1.2.2.1 (mmwuRoundCount d.n d.U d.eps)
      (Countdown.run mmwuDone (mmwuStepFn skRun qolRun) (mmwuRoundCount d.n d.U d.eps)
        ((mmwuRoundCount d.n d.U d.eps, 0, 0, off0), ((0, 1), []),
          (List.replicate (mmwuRoundCount d.n d.U d.eps * d.m) 0,
           List.replicate (mmwuRoundCount d.n d.U d.eps * d.n) 0), (par, xs)))) :
    let out := (mmwuCheckKeepFn skRun qolRun (off0, par, xs)).2
    out.1.1 = 1 ∧ (out.1.2 = 1 ∨ out.1.2 = 2) ∧
    (out.1.2 = 1 →
      let witK := out.2.1.1; let witDen := out.2.1.2; let witPairs := out.2.2
      1 ≤ witK ∧ witK ≤ par.1.2.2.1 ∧ 0 < witDen ∧ witPairs.length = d.n * witK ∧
      let fTilde : Fin d.n → Fin witK → ℝ := fun v c =>
        readNumber witDen (witPairs.getD (v.val * witK + c.val) (0, 0))
      IsCentred (d.toMeasure h) fTilde ∧ 0 < normSq (d.toMeasure h) fTilde ∧
      IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
        (normalizeEmbed (d.toMeasure h) fTilde) ∧
      embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) fTilde) ≤
        (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d j) ∧
    (out.1.2 = 2 → sigmaGrid d j ≤ d.targetGamma h) := by
  unfold MMWUGoodInv at hfin
  unfold mmwuCheckKeepFn
  dsimp only [Countdown.output, mmwuRem]
  rw [hn, hm, hT]
  rcases hfin with hwin | ⟨hst0, _, xs_ex, ds_ex, hdom, hxs'_b, hds'_b, hpay_T⟩
  · obtain ⟨hst1, hwk1, hwkLe, hwD, hwL, hcent, hnorm, hbal, hcost⟩ := hwin
    rw [if_pos hst1]
    exact ⟨rfl, Or.inl rfl, fun _ => ⟨hwk1, hwkLe, hwD, hwL, hcent, hnorm, hbal, hcost⟩,
      (fun hc => by cases hc)⟩
  · rw [if_neg (by omega), if_pos hst0]
    refine ⟨rfl, Or.inr rfl, (fun hc => by cases hc), fun _ => ?_⟩
    rw [dsd_targetGamma_eq_gammaKappa h]
    exact mmwu_snapped_infeasible h.n_ge_two (mmwuRoundCount_pos d.n d.U d.eps)
      d.toDigraph (d.toMeasure h) (d.toCapacities h) (sigmaGrid_pos h j)
      (solveEps0Real_pos h) h.effKappa_ge_one
      (div_pos zero_lt_one (Nat.cast_pos.mpr h.piTotal_pos))
      (fun v => div_le_div_of_nonneg_right (by exact_mod_cast h.pi_pos v) (Nat.cast_nonneg _))
      (Nat.cast_pos.mpr (solveDHist_pos h)) (solveDHist_err_le h j) (dsd_effKappa_feasible h)
      (mmwuRoundCount_ge_solveEps0Real h) xs_ex _ ds_ex _ hdom
      (fun s e => (hxs'_b s e).1) (fun s v => (hds'_b s v).1)
      (fun s e => (hxs'_b s e).2.1) (fun s v => (hds'_b s v).2.1)
      (fun s e => (hxs'_b s e).2.2) (fun s v => (hds'_b s v).2.2) hpay_T

/-- **Master Adaptive Risk & Soundness Theorem for `mmwuCheckKeepFn`**:
on any tape of length `N ≥ off0 + T_mmwu * (skSl + qolSl)`, `mmwuCheckKeepFn` fails with
probability at most `2 * T_mmwu / d.R ^ a_sub`, and off the bad event returns either:
- `outcome = 1`: a valid rational witness `((witK, witDen), witPairs)` for `(sigmaGrid d j, ε₀_run)`, or
- `outcome = 2`: a mathematical proof that `sigmaGrid d j ≤ d.targetGamma h`! -/
theorem mmwuCheck_risk_and_soundness
    {skRun : List ℕ × List ℕ → Output} {qolRun : QOLFlat × List ℕ → QOLOut}
    (a_sub yCap : ℕ) {d : DirectedSpectralData} (h : d.Valid)
    {j off0 N : ℕ} (hj : j ≤ sigmaGridJMax d)
    (par : MMWUParams)
    (hpar_eq :
      let sc := par.1; let g := par.2
      sc.1.1.1 = d.n ∧ sc.1.1.2.1 = d.m ∧ sc.1.1.2.2.1 = d.U ∧ sc.1.1.2.2.2 = d.piTotal ∧
      sc.1.2.1 = sigmaGridNum d j ∧ sc.1.2.2.1 = sigmaGridDen d ∧
      sc.1.2.2.2.1 = solveEps0Den d.U d.eps ∧ sc.1.2.2.2.2 = solveDZeta d.U d.eps ∧
      sc.2.1.1 = solveEffKappaNum d ∧ sc.2.1.2.1 = solveEffKappaDen d ∧
      sc.2.1.2.2.1 = solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) ∧
      sc.2.1.2.2.2 = mmwuRoundCount d.n d.U d.eps ∧
      g = ((List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val),
           (List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum)))
    (hN : off0 + par.1.2.1.2.2.2 * (par.1.2.2.2.1 + par.1.2.2.2.2.1) ≤ N)
    (hSk_risk : ∀ (t : ℕ) (xH dH : List ℕ),
      t ≤ mmwuRoundCount d.n d.U d.eps →
      (∀ i, xH.getD i 0 ≤ solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) *
        ((d.n + d.m) * d.U)) →
      (∀ i, dH.getD i 0 ≤ solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)) →
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) t D_h xH dH
      let hS := mkMMWUSketchInstance_valid h (by
        unfold sigmaGridNum; exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
          (by have := sigmaGridB_pos d; omega)) (sigmaGridDen_pos h) (solveDHist_pos h) xH dH
      ∃ bad : List Bool → Prop,
        (tapeFraction par.1.2.2.2.1 bad : ℝ) ≤ 1 / (d.R : ℝ) ^ a_sub ∧
        ∀ bs : List Bool, bs.length = par.1.2.2.2.1 → ¬ bad bs →
          let y := skRun (Formalgo.Code.encode (Value := ℕ) S.sections,
            bs.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ SketchInput.accepts ⟨S, hS⟩ y ∧
          (y.2.2.1.getD 0 (0, 0)).1 ≤ par.1.2.2.1)
    (hQol_sound : ∀ (I : QOLQuery) (hI : I.Valid) (xs : List ℕ),
      (qolRun (I.toFlat, xs)).1.1 = 1 → I.Accepts hI (qolRun (I.toFlat, xs)))
    (hQol_risk : ∀ (k : ℕ) (yP : List (ℕ × ℕ)),
      1 ≤ k → k ≤ par.1.2.2.1 →
      (∀ idx, (yP.getD idx (0, 0)).1 ≤ yCap ∧ (yP.getD idx (0, 0)).2 ≤ yCap) →
      let I := recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k yP
      ∀ (hI : I.Valid),
        ∃ bad : List Bool → Prop,
          (tapeFraction par.1.2.2.2.2.1 bad : ℝ) ≤ 1 / (d.R : ℝ) ^ a_sub ∧
          ∀ bs : List Bool, bs.length = par.1.2.2.2.2.1 → ¬ bad bs →
            let qOut := qolRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            qOut.1.1 = 1 ∧ qOut.1.2.2 ≤ par.1.2.2.2.2.2 ∧
            ∀ p ∈ qOut.2.2.2, p.1 ≤ par.1.2.2.2.2.2 ∧ p.2 ≤ par.1.2.2.2.2.2)
    (hSk_met : ∀ (t : ℕ) (xH dH : List ℕ) (sl : List ℕ),
      t ≤ mmwuRoundCount d.n d.U d.eps →
      (∀ i, xH.getD i 0 ≤ solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) *
        ((d.n + d.m) * d.U)) →
      (∀ i, dH.getD i 0 ≤ solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)) →
      sl.length = par.1.2.2.2.1 → (∀ w ∈ sl, w ≤ 1) →
      let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
      let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) t D_h xH dH
      let y := skRun (Formalgo.Code.encode (Value := ℕ) S.sections, sl)
      ∀ idx, (y.2.2.2.getD idx (0, 0)).1 ≤ yCap ∧
        (y.2.2.2.getD idx (0, 0)).2 ≤ yCap) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 2 * (mmwuRoundCount d.n d.U d.eps : ℝ) / (d.R : ℝ) ^ a_sub ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let out := (mmwuCheckKeepFn skRun qolRun (off0, par, bs.map fun b => if b then 1 else 0)).2
        out.1.1 = 1 ∧ (out.1.2 = 1 ∨ out.1.2 = 2) ∧
        (out.1.2 = 1 →
          let witK := out.2.1.1; let witDen := out.2.1.2; let witPairs := out.2.2
          1 ≤ witK ∧ witK ≤ par.1.2.2.1 ∧ 0 < witDen ∧ witPairs.length = d.n * witK ∧
          let fTilde : Fin d.n → Fin witK → ℝ := fun v c =>
            readNumber witDen (witPairs.getD (v.val * witK + c.val) (0, 0))
          IsCentred (d.toMeasure h) fTilde ∧ 0 < normSq (d.toMeasure h) fTilde ∧
          IsBalanced (d.toMeasure h) (8 * d.effKappa / solveEps0Real d.U d.eps)
            (normalizeEmbed (d.toMeasure h) fTilde) ∧
          embedCost d.toDigraph (d.toCapacities h) (normalizeEmbed (d.toMeasure h) fTilde) ≤
            (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d j) ∧
        (out.1.2 = 2 → sigmaGrid d j ≤ d.targetGamma h) := by
  classical
  set sc := par.1
  set T := mmwuRoundCount d.n d.U d.eps
  set skSl := sc.2.2.2.1
  set qolSl := sc.2.2.2.2.1
  set D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
  have hσN_pos : 1 ≤ sigmaGridNum d j := by
    unfold sigmaGridNum
    exact Nat.mul_pos (Nat.mul_pos h.delta_pos (Nat.one_le_pow _ 2 (by decide)))
      (by have := sigmaGridB_pos d; omega)
  have hσD_pos : 1 ≤ sigmaGridDen d := sigmaGridDen_pos h
  have hDh_pos : 1 ≤ D_h := solveDHist_pos h
  let stateOf : ℕ → List Bool → MMWUState := fun r pref =>
    let xsp := pref.map fun b => if b then 1 else 0
    Countdown.run mmwuDone (mmwuStepFn skRun qolRun) r
      ((T, 0, 0, off0), ((0, 1), []), (List.replicate (T * d.m) 0, List.replicate (T * d.n) 0),
        (par, xsp))
  have hstate_inv : ∀ (r : ℕ) (hr : r ≤ T) (pref : List Bool),
      MMWUHistInv sc par (pref.map fun b => if b then 1 else 0) off0 (stateOf r pref) := fun r hr pref =>
    mmwuRun_preserves_inv skRun qolRun par _ off0 r _ hr
      (mmwuInit_histInv par _ off0 d.n d.m T hpar_eq.1 hpar_eq.2.1 hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1)
  let offSk : ℕ → ℕ := fun r => off0 + r * (skSl + qolSl)
  let offQol : ℕ → ℕ := fun r => off0 + r * (skSl + qolSl) + skSl
  let badSkPred : (r : ℕ) → r < T → List Bool → List Bool → Prop := fun r hr pref sl =>
    let st := stateOf r pref
    st.1.2.2.1 = 0 ∧
      have hinv := hstate_inv r (le_of_lt hr) pref
      have ht_le : st.1.2.1 ≤ T := by
        have h1 := hinv.2.1; rw [hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1] at h1; dsimp only [st] at h1 ⊢; omega
      have hxC : ∀ i, st.2.2.1.1.getD i 0 ≤ D_h * ((d.n + d.m) * d.U) := by
        have h1 := hinv.2.2.2.2.2.1
        rw [hpar_eq.1, hpar_eq.2.1, hpar_eq.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
      have hdC : ∀ i, st.2.2.1.2.getD i 0 ≤ D_h := by
        have h1 := hinv.2.2.2.2.2.2.1
        rw [hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
      Classical.choose (hSk_risk st.1.2.1 st.2.2.1.1 st.2.2.1.2 ht_le hxC hdC) sl
  let badQolPred : (r : ℕ) → r < T → List Bool → List Bool → Prop := fun r hr pref sl =>
    let st := stateOf r (pref.take (offSk r))
    st.1.2.2.1 = 0 ∧
      let rawSk := (emitSketchKeepFn ((sc, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2
      let slSk := ((pref.drop (offSk r)).take skSl).map fun b => if b then 1 else 0
      let ySk := skRun (rawSk, slSk)
      let k := (ySk.2.2.1.getD 0 (0, 0)).1
      ∃ (hg : ySk.1 = 1 ∧ 1 ≤ k ∧ k ≤ sc.2.2.1)
        (hyB : ∀ idx, (ySk.2.2.2.getD idx (0, 0)).1 ≤ yCap ∧
          (ySk.2.2.2.getD idx (0, 0)).2 ≤ yCap)
        (hI : (recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k ySk.2.2.2).Valid),
        Classical.choose (hQol_risk k ySk.2.2.2 hg.2.1 hg.2.2 hyB hI) sl
  let badSkEv (r : Fin T) : List Bool → Prop := fun bs =>
    badSkPred r.val r.isLt (bs.take (offSk r.val)) ((bs.drop (offSk r.val)).take skSl)
  let badQolEv (r : Fin T) : List Bool → Prop := fun bs =>
    badQolPred r.val r.isLt (bs.take (offQol r.val)) ((bs.drop (offQol r.val)).take qolSl)
  let badAll : List Bool → Prop := fun bs => ∃ r : Fin T, badSkEv r bs ∨ badQolEv r bs
  have hprob_sk : ∀ r : Fin T, (tapeFraction N (badSkEv r) : ℝ) ≤ 1 / (d.R : ℝ) ^ a_sub := by
    intro r
    have hfit : offSk r.val + skSl ≤ N := by
      have hT_eq : par.1.2.1.2.2.2 = T := hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1
      have hlt : (r.val + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ r.isLt
      have hring : (r.val + 1) * (skSl + qolSl) = r.val * (skSl + qolSl) + skSl + qolSl := by ring
      dsimp only [offSk]; rw [hT_eq] at hN; omega
    refine tapeFraction_cond_slice_le (offSk r.val) skSl N hfit (badSkPred r.val r.isLt)
      (1 / (d.R : ℝ) ^ a_sub) fun pref _ => ?_
    dsimp only [badSkPred]
    by_cases hst0 : (stateOf r.val pref).1.2.2.1 = 0
    · have hspec := Classical.choose_spec (hSk_risk (stateOf r.val pref).1.2.1
        (stateOf r.val pref).2.2.1.1 (stateOf r.val pref).2.2.1.2
        (by have h1 := (hstate_inv r.val (le_of_lt r.isLt) pref).2.1
            rw [hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1] at h1; omega)
        (by have h1 := (hstate_inv r.val (le_of_lt r.isLt) pref).2.2.2.2.2.1
            rw [hpar_eq.1, hpar_eq.2.1, hpar_eq.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1)
        (by have h1 := (hstate_inv r.val (le_of_lt r.isLt) pref).2.2.2.2.2.2.1
            rw [hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1))
      refine (Rat.cast_le.mpr (tapeFraction_mono fun sl _ hsl => hsl.2)).trans hspec.1
    · rw [tapeFraction_eq_zero_of_false (fun _ hc => hst0 hc.1)]
      simp only [Rat.cast_zero]; positivity
  have hprob_qol : ∀ r : Fin T, (tapeFraction N (badQolEv r) : ℝ) ≤ 1 / (d.R : ℝ) ^ a_sub := by
    intro r
    have hfit : offQol r.val + qolSl ≤ N := by
      have hT_eq : par.1.2.1.2.2.2 = T := hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1
      have hlt : (r.val + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ r.isLt
      have hring : (r.val + 1) * (skSl + qolSl) = r.val * (skSl + qolSl) + skSl + qolSl := by ring
      dsimp only [offQol]; rw [hT_eq] at hN; omega
    refine tapeFraction_cond_slice_le (offQol r.val) qolSl N hfit (badQolPred r.val r.isLt)
      (1 / (d.R : ℝ) ^ a_sub) fun pref _ => ?_
    dsimp only [badQolPred]
    set st := stateOf r.val (pref.take (offSk r.val))
    set rawSk := (emitSketchKeepFn ((sc, st.1.2.1), (par.2, st.2.2.1.1, st.2.2.1.2))).2
    set slSk := ((pref.drop (offSk r.val)).take skSl).map fun b => if b then 1 else 0
    set ySk := skRun (rawSk, slSk)
    set k := (ySk.2.2.1.getD 0 (0, 0)).1
    by_cases hcond : st.1.2.2.1 = 0 ∧ (ySk.1 = 1 ∧ 1 ≤ k ∧ k ≤ sc.2.2.1) ∧
        (∀ idx, (ySk.2.2.2.getD idx (0, 0)).1 ≤ yCap ∧ (ySk.2.2.2.getD idx (0, 0)).2 ≤ yCap) ∧
        (recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k ySk.2.2.2).Valid
    · obtain ⟨_, hg, hyB, hI⟩ := hcond
      have hspec := Classical.choose_spec (hQol_risk k ySk.2.2.2 hg.2.1 hg.2.2 hyB hI)
      refine (Rat.cast_le.mpr (tapeFraction_mono fun sl _ hsl => by
        obtain ⟨_, _, _, _, hch⟩ := hsl; exact hch)).trans hspec.1
    · rw [tapeFraction_eq_zero_of_false (fun _ ⟨h1, h2, h3, h4, _⟩ => hcond ⟨h1, h2, h3, h4⟩)]
      simp only [Rat.cast_zero]; positivity
  have hprob_all : (tapeFraction N badAll : ℝ) ≤ 2 * (T : ℝ) / (d.R : ℝ) ^ a_sub := by
    have h1 := tapeFraction_exists_fin_le badSkEv badQolEv (1 / (d.R : ℝ) ^ a_sub) hprob_sk hprob_qol
    simpa only [mul_one_div] using h1
  refine ⟨badAll, hprob_all, fun bs hbs_len hgood => ?_⟩
  set xs := bs.map fun b => if b then 1 else 0
  have hpref_agree : ∀ (r : ℕ) (hr : r ≤ T),
      (stateOf r bs).1 = (stateOf r (bs.take (offSk r))).1 ∧
      (stateOf r bs).2.1 = (stateOf r (bs.take (offSk r))).2.1 ∧
      (stateOf r bs).2.2.1 = (stateOf r (bs.take (offSk r))).2.2.1 := by
    intro r hr
    refine mmwuRun_prefix_agree skRun qolRun par off0 d.n d.m T
      hpar_eq.1 hpar_eq.2.1 hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1 r hr _ _ fun i hi => ?_
    have hi' : i < off0 + r * (skSl + qolSl) := hi
    have hltN : i < bs.length := by
      have hT_eq : par.1.2.1.2.2.2 = T := hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1
      have hmul : r * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ hr
      rw [hbs_len]; rw [hT_eq] at hN; omega
    have hltT : i < (bs.take (offSk r)).length := by
      rw [List.length_take]; dsimp only [offSk]; omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hltN),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hltT),
      List.getElem_map, List.getElem_map, List.getElem_take]
  have hind : ∀ r : ℕ, r ≤ T → MMWUGoodInv h j sc.2.2.1 r (stateOf r bs) := by
    intro r
    induction r with
    | zero =>
      intro _
      right
      refine ⟨rfl, rfl, Fin.elim0, Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s,
        fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
    | succ r ihr =>
      intro hr1
      have hprev := ihr (by omega)
      set st := stateOf r bs
      have hst_succ : stateOf (r + 1) bs =
          if mmwuDone st = 0 then mmwuStepFn skRun qolRun st else st :=
        mmwuRun_step (mmwuStepFn skRun qolRun) r _
      rcases hprev with hwin | ⟨hst0, ht_eq, xs_ex, ds_ex, hdom, hxs'_b, hds'_b, hpay_prev⟩
      · left
        have hdone_ne : mmwuDone st ≠ 0 := by unfold mmwuDone; rw [if_neg (by omega)]; decide
        rw [hst_succ, if_neg hdone_ne]; exact hwin
      · have hdone_eq : mmwuDone st = 0 := by unfold mmwuDone; rw [if_pos hst0]
        rw [hst_succ, if_pos hdone_eq]
        let rFin : Fin T := ⟨r, hr1⟩
        have hnotSk : ¬ badSkEv rFin bs := fun h1 => hgood ⟨rFin, Or.inl h1⟩
        have hnotQol : ¬ badQolEv rFin bs := fun h1 => hgood ⟨rFin, Or.inr h1⟩
        have hinv := hstate_inv r (by omega) bs
        have hoff_st : st.1.2.2.2 = offSk r := by
          have := (hinv.2.2.1 hst0).2; rwa [ht_eq] at this
        have hpeq := hpref_agree r (by omega)
        set stP := stateOf r (bs.take (offSk r))
        have hstP_0 : stP.1.2.2.1 = 0 := by rw [← hpeq.1]; exact hst0
        have hstP_t : stP.1.2.1 = r := by rw [← hpeq.1]; exact ht_eq
        have hstP_x : stP.2.2.1.1 = st.2.2.1.1 := congrArg Prod.fst hpeq.2.2.symm
        have hstP_d : stP.2.2.1.2 = st.2.2.1.2 := congrArg Prod.snd hpeq.2.2.symm
        have hfitSk : offSk r + skSl ≤ bs.length := by
          have hT_eq : par.1.2.1.2.2.2 = T := hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1
          have hmul : (r + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ hr1
          have hring : (r + 1) * (skSl + qolSl) = r * (skSl + qolSl) + skSl + qolSl := by ring
          rw [hbs_len]; rw [hT_eq] at hN; dsimp only [offSk]; omega
        have hfitQ : offQol r + qolSl ≤ bs.length := by
          have hT_eq : par.1.2.1.2.2.2 = T := hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1
          have hmul : (r + 1) * (skSl + qolSl) ≤ T * (skSl + qolSl) := Nat.mul_le_mul_right _ hr1
          have hring : (r + 1) * (skSl + qolSl) = r * (skSl + qolSl) + skSl + qolSl := by ring
          rw [hbs_len]; rw [hT_eq] at hN; dsimp only [offQol]; omega
        have hslSk_eq : mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs) =
            ((bs.drop (offSk r)).take skSl).map fun b => if b then 1 else 0 := by
          rw [hoff_st]; exact mmwuSliceBitsFn_eq_map_slice hfitSk
        have hslQ_eq : mmwuSliceBitsFn ((st.1.2.2.2 + skSl, qolSl), xs) =
            ((bs.drop (offQol r)).take qolSl).map fun b => if b then 1 else 0 := by
          rw [hoff_st]; exact mmwuSliceBitsFn_eq_map_slice hfitQ
        have hxC : ∀ i, st.2.2.1.1.getD i 0 ≤ D_h * ((d.n + d.m) * d.U) := by
          have h1 := hinv.2.2.2.2.2.1
          rw [hpar_eq.1, hpar_eq.2.1, hpar_eq.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
        have hdC : ∀ i, st.2.2.1.2.getD i 0 ≤ D_h := by
          have h1 := hinv.2.2.2.2.2.2.1
          rw [hpar_eq.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1
        set S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) r D_h
          st.2.2.1.1 st.2.2.1.2
        have hS : S.Valid :=
          mkMMWUSketchInstance_valid h hσN_pos hσD_pos hDh_pos st.2.2.1.1 st.2.2.1.2
        have hraw_eq : (emitSketchKeepFn ((sc, r), (par.2, st.2.2.1.1, st.2.2.1.2))).2 =
            Formalgo.Code.encode (Value := ℕ) S.sections := by
          unfold emitSketchKeepFn; dsimp only
          rw [hpar_eq.1, hpar_eq.2.1, hpar_eq.2.2.2.1, hpar_eq.2.2.2.2.1, hpar_eq.2.2.2.2.2.1,
            hpar_eq.2.2.2.2.2.2.1, hpar_eq.2.2.2.2.2.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.1,
            hpar_eq.2.2.2.2.2.2.2.2.2.1, hpar_eq.2.2.2.2.2.2.2.2.2.2.1,
            hpar_eq.2.2.2.2.2.2.2.2.2.2.2.2]
          exact emitSketchStream_eq d (sigmaGridNum d j) (sigmaGridDen d) r D_h st.2.2.1.1 st.2.2.1.2
        set ySk := skRun ((emitSketchKeepFn ((sc, r), (par.2, st.2.2.1.1, st.2.2.1.2))).2,
          mmwuSliceBitsFn ((st.1.2.2.2, skSl), xs))
        have hySk_eq : ySk = skRun (Formalgo.Code.encode (Value := ℕ) S.sections,
            ((bs.drop (offSk r)).take skSl).map fun b => if b then 1 else 0) := by
          dsimp only [ySk]; rw [hraw_eq, hslSk_eq]
        have hSk_good : ySk.1 = 1 ∧ SketchInput.accepts ⟨S, hS⟩ ySk ∧
            (ySk.2.2.1.getD 0 (0, 0)).1 ≤ sc.2.2.1 := by
          have hspec := Classical.choose_spec (hSk_risk stP.1.2.1 stP.2.2.1.1 stP.2.2.1.2
            (by rw [hstP_t]; omega) (by rw [hstP_x]; exact hxC) (by rw [hstP_d]; exact hdC))
          have hnot_ch : ¬ Classical.choose (hSk_risk stP.1.2.1 stP.2.2.1.1 stP.2.2.1.2
              (by rw [hstP_t]; omega) (by rw [hstP_x]; exact hxC) (by rw [hstP_d]; exact hdC))
              ((bs.drop (offSk r)).take skSl) := fun hc => hnotSk ⟨hstP_0, hc⟩
          have hres := hspec.2 ((bs.drop (offSk r)).take skSl)
            (by simp [List.length_take]; omega) hnot_ch
          dsimp only at hres
          rw [hySk_eq]; simpa only [hstP_t, hstP_x, hstP_d, S] using hres
        have hyB : ∀ idx, (ySk.2.2.2.getD idx (0, 0)).1 ≤ yCap ∧
            (ySk.2.2.2.getD idx (0, 0)).2 ≤ yCap := by
          rw [hySk_eq]
          exact hSk_met r st.2.2.1.1 st.2.2.1.2 _ (by omega) hxC hdC
            (by simp [List.length_take]; omega)
            (fun w hw => by
              simp only [List.mem_map] at hw; obtain ⟨b, _, rfl⟩ := hw; cases b <;> decide)
        refine mmwuGoodRoundStep h hr1 par hpar_eq st xs off0 hinv hst0 ht_eq xs_ex ds_ex
          hdom hxs'_b hds'_b hpay_prev hQol_sound hSk_good fun hI => ?_
        have hk_pos : 1 ≤ (ySk.2.2.1.getD 0 (0, 0)).1 :=
          (recenterNormQolQuery_of_sketchAccepts h hσN_pos hσD_pos hDh_pos
            (t := r) (D_hist := D_h) (xHist := st.2.2.1.1) (dHist := st.2.2.1.2)
            S hS rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hSk_good.2.1).1
        have hspec := Classical.choose_spec (hQol_risk (ySk.2.2.1.getD 0 (0, 0)).1 ySk.2.2.2
          hk_pos hSk_good.2.2 hyB hI)
        have htake_eq : (bs.take (offQol r)).take (offSk r) = bs.take (offSk r) := by
          rw [List.take_take, min_eq_left (by dsimp [offSk, offQol]; omega)]
        have hdrop_eq : ((bs.take (offQol r)).drop (offSk r)).take skSl =
            (bs.drop (offSk r)).take skSl := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop]; dsimp [offSk, offQol] at hfitSk ⊢; omega
          · intro i h1 _
            simp only [List.getElem_take, List.getElem_drop]
        have hnot_ch : ¬ Classical.choose (hQol_risk (ySk.2.2.1.getD 0 (0, 0)).1 ySk.2.2.2
            hk_pos hSk_good.2.2 hyB hI) ((bs.drop (offQol r)).take qolSl) := by
          intro hc; apply hnotQol
          dsimp only [badQolEv, badQolPred]
          rw [htake_eq, hdrop_eq]
          have hy_same : skRun ((emitSketchKeepFn ((sc, stP.1.2.1),
              (par.2, stP.2.2.1.1, stP.2.2.1.2))).2,
              ((bs.drop (offSk r)).take skSl).map fun b => if b then 1 else 0) = ySk := by
            rw [hstP_t, hstP_x, hstP_d, hraw_eq, hySk_eq]
          rw [hy_same]
          exact ⟨hstP_0, ⟨hSk_good.1, hk_pos, hSk_good.2.2⟩, hyB, hI, hc⟩
        rw [hslQ_eq]
        exact hspec.2 ((bs.drop (offQol r)).take qolSl) (by simp [List.length_take]; omega) hnot_ch
  exact mmwuCheck_finish h par xs hpar_eq.1 hpar_eq.2.1 hpar_eq.2.2.2.2.2.2.2.2.2.2.2.1 (hind T le_rfl)

end BlockFlow.Word.DirectedSpectral
