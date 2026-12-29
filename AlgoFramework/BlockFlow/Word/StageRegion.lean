import BlockFlow.Word.Controller
import BlockFlow.Word.Exit
import BlockFlow.Impl.Finite.StageWords.Data
import BlockFlow.Impl.Finite.StageWords.Penalty
import BlockFlow.Impl.Finite.StageWords.Double
import BlockFlow.Impl.Finite.StageWords.Correct
import BlockFlow.Impl.Finite.StageWords.ReadoutLink
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalData
import BlockFlow.Impl.Finite.ReadoutWords.PhysicalWork
import BlockFlow.Impl.Finite.ReadoutWords.SourceWork
import Engine.FixedGridTrimLowerComplete
import Engine.GuardedCountdown
import Engine.Library.NaturalIncidenceEndpoint
import Engine.ClonePlan
import Engine.RawMetricPlan
import MachineKit.VerifiedRegion
import BlockFlow.Gen.BinaryReplayCursor
import BlockFlow.Word.StageRegion.Trim
import BlockFlow.Word.StageRegion.Boundary
import BlockFlow.Word.StageRegion.Readout
import BlockFlow.Word.StageRegion.Loop
import BlockFlow.Word.StageRegion.Extra

/-!
# WP2c: compiled controller steps and guarded stage loop (interface, D78)

Flat word encodings and compiled `VerifiedRegion` interfaces for the block finite controller
(`BlockFlow.Word.Controller`):

1. **Flat cursor encoding**: `BlockStageWords` (four fraction components: `tau`, `flow`, `slack`,
   `load`), `PointWords` (reusing `StageWords.encodePoint`, already generic in `(n, m, J)`), and
   `BlockCursorWords`.
2. **Grouped trim region** (`Trim.output`, `trim_region`): wraps
   `Engine.FixedGridTrim.LowerComplete.{plan,code}` for arbitrary grouped
   `(m, J, coeff, group, sizes, members)`, updating ONLY the flow words while preserving the stored
   slack, load, and price words, matching `blockTrimPlan` (`Word/Controller.lean`) with work
   `O(m * ell + J)`.
3. **Boundary region** (`Boundary.output`, `boundary_region`): compiles `boundaryPlan`
   (`Word/Controller.lean`) — penalty halve/drop on all three penalty arrays of `BlockStageWords`,
   and objective exit calling the frozen `Word/Exit.exit_region` (`Exit.exitRun`), followed by
   price and `tau` doubling on retry — with work `exit_region` + static clone + `O(n + m + J)`.
4. **Rounded readout region** (`Readout.output`, `readout_region`): wraps
   `ReadoutWords.{plan,code}` (`Impl/Finite/ReadoutWords`, generic in `(n, m, J, L, K)`) on
   `(PointWords, cuts, S, N, alpha, h, primalWords, priceWords)`, proved equal to `updatePlan`
   (`OuterUpdate`) with explicit sparse work bound.
5. **Guarded stage loop region** (`Loop.output`, `stageLoop_region`): via
   `Engine.GuardedCountdown.verified`, parameterized by an open compiled refinement
   `VerifiedRegion` (which WP6 supplies by composing Hierarchy + WP4e + WP4d + WP4 + WP3 + WP4c +
   readout) and an evaluator `E : Evaluator Store`, with exact replay (`Loop.output_eq`,
   `Loop.output_source`) on every metric-fitting trajectory (`Loop.Fits`) matching `meterLoop` over
   `blockStep` (`Word/Controller.lean`), plus an all-path cost bound.

All scales (`S`, `ell`, `N`, `alpha`, `h`, `Exit.Params`) are passed as input words (Rule 6).
Satisfiability of the typeclasses, contracts, and trajectory predicates is demonstrated at the end
(Rule 7).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

namespace BlockFlow.Word.StageRegion

open Engine Engine.Library Engine.FixedGrid Engine.FixedGridTrim
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings
open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Ipm.Nonlinear
open BlockFlow.Gen BlockFlow.Gen.BinaryReplay
open BlockFlow.Word BlockFlow.Word.Eval
open Formalgo.Algorithms.BlockConvexFlow

/-! ## 1. Flat word encoding of `BlockCursor` -/

abbrev FractionWords := StageWords.FractionWords
abbrev PointWords := StageWords.PointWords

/-- Flat word representation of `BlockStage m J`: `(tau, flow, slack, load)`. -/
abbrev BlockStageWords :=
  FractionWords × List FractionWords × List FractionWords × List FractionWords

/-- Flat word representation of `BlockCursor I`:
`((phaseTag, phaseIndex, left), point, stage)`. -/
abbrev BlockCursorWords := (ℕ × ℕ × ℕ) × PointWords × BlockStageWords

/-- Encode a `BlockStage` into four flat fraction-word components. -/
def encodeBlockStage {m J : ℕ} (s : BlockStage m J) : BlockStageWords :=
  (StageWords.encodeFraction s.tau,
   List.ofFn (fun e : Fin m => StageWords.encodeFraction s.flow[e.val]),
   List.ofFn (fun e : Fin m => StageWords.encodeFraction s.slack[e.val]),
   List.ofFn (fun j : Fin J => StageWords.encodeFraction s.load[j.val]))

/-- Encode a `BlockCursor` into `BlockCursorWords`. -/
def encodeBlockCursor {I : BlockInstance} (c : BlockCursor I) : BlockCursorWords :=
  ((StageWords.phaseTag c.phase, StageWords.phaseIndex c.phase, c.left),
   StageWords.encodePoint c.point,
   encodeBlockStage c.stage)

private theorem read_ofFn {α : Type} [Inhabited α] {d : ℕ} (f : Fin d → α) (i : Fin d) :
    Coordinates.read (List.ofFn f) i.val = f i := by
  simp [Coordinates.read, i.isLt]

/-! ## 2. Grouped trim region -/

/-- Static grouped trim layout: `((m, J), coeff, group, sizes, members)`. -/
abbrev TrimStatic := (ℕ × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ

/-- Input to the grouped trim: static layout, `(S, nb)`, and flat point words. -/
abbrev TrimInput := TrimStatic × (ℕ × ℕ) × PointWords

/-- Output of the grouped trim: retained static layout, validity flag (`1` or `0`),
and updated flat point words. -/
abbrev TrimOutput := TrimStatic × ℕ × PointWords

namespace Trim

def m (x : TrimInput) : ℕ := x.1.1.1
def J (x : TrimInput) : ℕ := x.1.1.2
def coeff (x : TrimInput) : List ℕ := x.1.2.1
def group (x : TrimInput) : List ℕ := x.1.2.2.1
def sizes (x : TrimInput) : List ℕ := x.1.2.2.2.1
def members (x : TrimInput) : List ℕ := x.1.2.2.2.2
def S (x : TrimInput) : ℕ := x.2.1.1
def nb (x : TrimInput) : ℕ := x.2.1.2
def point (x : TrimInput) : PointWords := x.2.2

def loadRows (x : TrimInput) : List ℕ :=
  (List.range (J x)).map fun j => Coordinates.read (point x).1 (2 * m x + j)

def flowRows (x : TrimInput) : List (ℕ × ℕ) :=
  (List.range (m x)).map fun e =>
    (Coordinates.read (coeff x) e, Coordinates.read (point x).1 e)

def sizeRows (x : TrimInput) : List ℕ :=
  (List.range (J x)).map fun j => Coordinates.read (sizes x) j

def memberRows (x : TrimInput) : List ℕ :=
  (List.range (members x).length).map fun k => Coordinates.read (members x) k

def groupRows (x : TrimInput) : List ℕ :=
  (List.range (m x)).map fun e => Coordinates.read (group x) e

def slackRows (x : TrimInput) : List ℕ :=
  (List.range (m x)).map fun e => Coordinates.read (point x).1 (m x + e)

/-- Grouped input assembled for `Engine.FixedGridTrim.LowerComplete`. -/
def lowerInput (x : TrimInput) : LowerComplete.Input :=
  (((S x, nb x, loadRows x, flowRows x, sizeRows x, memberRows x), groupRows x), slackRows x)

/-- Replace ONLY the leading `m` flow entries; keep the stored slack and load words verbatim. -/
def mergePrimal (m J : ℕ) (newFlow oldPrimal : List ℕ) : List ℕ :=
  (List.range (2 * m + J)).map fun i =>
    if i < m then Coordinates.read newFlow i else Coordinates.read oldPrimal i

/-- Source function of the grouped trim region. -/
def output (x : TrimInput) : TrimOutput :=
  let out := LowerComplete.trim (lowerInput x)
  if out.2.1.length = m x then
    (x.1, 1, mergePrimal (m x) (J x) out.2.1 (point x).1, (point x).2)
  else
    (x.1, 0, [], (point x).2)

/-- Static grouped trim layout encoded from `base : IpmIn ℕ n m J L K`. -/
def sourceStatic {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) : TrimStatic :=
  ((m, J),
   List.ofFn base.coeff,
   List.ofFn (fun e : Fin m => (base.group e).val),
   List.ofFn (fun j : Fin J => (base.members j).length),
   (List.ofFn (fun j : Fin J => (base.members j).map Fin.val)).flatten)

/-- Encoded grouped trim call from `base`, `(S, nb)`, and `p`. -/
def sourceInput {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) : TrimInput :=
  (sourceStatic base, (S, nb), StageWords.encodePoint p)

/-- Flat word encoding of the optional point returned by `blockTrimPlan`. -/
def encodeReply {n m J : ℕ} (p : PointData n m J) :
    Option (PointData n m J) → ℕ × PointWords
  | none => (0, [], (StageWords.encodePoint p).2)
  | some q => (1, StageWords.encodePoint q)

/-- Explicit all-input work bound for the grouped trim region. -/
def work (x : TrimInput) : ℕ :=
  (nb x + 1) * (2 * (members x).length + 13 * J x) +
    20 * m x + 24 * J x + 4 * (members x).length + 100

theorem source_loadRows {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) :
    loadRows (sourceInput base S nb p) = List.ofFn (fun j : Fin J => p.load[j.val]) := by
  apply List.ext_getElem
  · simp [loadRows, sourceInput, sourceStatic, Trim.J]
  · intro i hi hj
    have h : i < J := by simpa only [List.length_ofFn] using hj
    let j : Fin J := ⟨i, h⟩
    simp only [loadRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead p)) (2 * m + i) = p.load[i]
    rw [show 2 * m + i = (Fin.natAdd m (Fin.natAdd m j)).val by simp [j]; omega, read_ofFn]
    rw [primalRead, Fin.addCases_right, Fin.addCases_right]

theorem source_flowRows {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) :
    flowRows (sourceInput base S nb p) =
      List.ofFn (fun e : Fin m => (base.coeff e, p.flow[e.val])) := by
  apply List.ext_getElem
  · simp [flowRows, sourceInput, sourceStatic, Trim.m]
  · intro i hi hj
    have h : i < m := by simpa only [List.length_ofFn] using hj
    let e : Fin m := ⟨i, h⟩
    simp only [flowRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change (Coordinates.read (List.ofFn base.coeff) e.val,
      Coordinates.read (List.ofFn (primalRead p)) (Fin.castAdd (m + J) e).val) =
        (base.coeff e, p.flow[e.val])
    rw [read_ofFn, read_ofFn, primalRead, Fin.addCases_left]

theorem source_slackRows {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) :
    slackRows (sourceInput base S nb p) = List.ofFn (fun e : Fin m => p.slack[e.val]) := by
  apply List.ext_getElem
  · simp [slackRows, sourceInput, sourceStatic, Trim.m]
  · intro i hi hj
    have h : i < m := by simpa only [List.length_ofFn] using hj
    let e : Fin m := ⟨i, h⟩
    simp only [slackRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    change Coordinates.read (List.ofFn (primalRead p)) (Fin.natAdd m (Fin.castAdd J e)).val =
      p.slack[e.val]
    rw [read_ofFn, primalRead, Fin.addCases_right, Fin.addCases_left]

private theorem map_read_self {α : Type} [Inhabited α] (xs : List α) :
    (List.range xs.length).map (Coordinates.read xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Coordinates.read, List.getElem?_eq_getElem hj]

theorem source_lowerInput {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) :
    lowerInput (sourceInput base S nb p) = (blockTrimInput p base S nb).value := by
  rw [blockTrimInput_value]
  unfold lowerInput
  rw [source_loadRows, source_flowRows, source_slackRows]
  have hs : sizeRows (sourceInput base S nb p) =
      List.ofFn (fun j : Fin J => (base.members j).length) := by
    simpa [sizeRows, sourceInput, sourceStatic, Trim.J, Trim.sizes] using
      map_read_self (List.ofFn (fun j : Fin J => (base.members j).length))
  have hm : memberRows (sourceInput base S nb p) =
      (List.ofFn (fun j : Fin J => (base.members j).map Fin.val)).flatten := by
    simpa [memberRows, sourceInput, sourceStatic, Trim.members] using
      map_read_self (List.ofFn (fun j : Fin J => (base.members j).map Fin.val)).flatten
  have hg : groupRows (sourceInput base S nb p) =
      List.ofFn (fun e : Fin m => (base.group e).val) := by
    simpa [groupRows, sourceInput, sourceStatic, Trim.m, Trim.group] using
      map_read_self (List.ofFn (fun e : Fin m => (base.group e).val))
  rw [hs, hm, hg]
  simp only [BlockFlow.Ipm.GridTrim.lowerInput, completeInput, countedInput,
    BlockFlow.Ipm.GridTrim.memberRows, PointData.trimInput, Segments.countEncode,
    Trim.S, Trim.nb, sourceInput, List.map_ofFn, Function.comp_def, List.length_map]

/-- Exact equality of the grouped trim word function with `blockTrimPlan` (`Word/Controller.lean`),
updating ONLY the flow words while preserving stored slack, load, and price words. -/
theorem source_output {n m J L K : ℕ} (base : IpmIn ℕ n m J L K) (S nb : ℕ)
    (p : PointData n m J) :
    output (sourceInput base S nb p) =
      (sourceStatic base, encodeReply p (blockTrimPlan p base S nb).value) := by
  unfold output blockTrimPlan loadFlowPlan
  rw [source_lowerInput]
  simp only [Charged.thenDo_value, Charged.pay_value, freezeListPlan_value,
    List.size_toArray, sourceInput, Trim.m, Trim.J, Trim.point, sourceStatic]
  set out := LowerComplete.trim (blockTrimInput p base S nb).value
  by_cases hf : out.2.1.length = m
  · rw [if_pos hf, dif_pos hf]
    unfold encodeReply
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    let q : PointData n m J := { p with flow := ⟨out.2.1.toArray, by simpa using hf⟩ }
    change mergePrimal m J out.2.1 (StageWords.encodePoint p).1 = (StageWords.encodePoint q).1
    apply List.ext_getElem
    · simp [mergePrimal, StageWords.encodePoint]; omega
    · intro i hi hj
      have hi' : i < m + (m + J) := by simpa [StageWords.encodePoint] using hj
      simp only [mergePrimal, List.getElem_map, List.getElem_range, StageWords.encodePoint,
        List.getElem_ofFn]
      by_cases him : i < m
      · rw [if_pos him]
        have he : i < out.2.1.length := by omega
        change Coordinates.read out.2.1 i = primalRead q ⟨i, hi'⟩
        have hpr : primalRead q ⟨i, hi'⟩ = q.flow[i] := by
          have : (⟨i, hi'⟩ : Fin (m + (m + J))) = Fin.castAdd (m + J) ⟨i, him⟩ := by
            ext; rfl
          rw [this, primalRead, Fin.addCases_left]
        rw [hpr]
        simp [q, Coordinates.read, List.getElem?_eq_getElem he]
      · rw [if_neg him]
        change Coordinates.read (List.ofFn (primalRead p)) i = primalRead q ⟨i, hi'⟩
        have hread : Coordinates.read (List.ofFn (primalRead p)) i = primalRead p ⟨i, hi'⟩ :=
          read_ofFn (primalRead p) ⟨i, hi'⟩
        rw [hread]
        have hpr : primalRead p ⟨i, hi'⟩ = primalRead q ⟨i, hi'⟩ := by
          by_cases him2 : i < 2 * m
          · have : (⟨i, hi'⟩ : Fin (m + (m + J))) =
                Fin.natAdd m (Fin.castAdd J ⟨i - m, by omega⟩) := by ext; simp; omega
            rw [this, primalRead, Fin.addCases_right, Fin.addCases_left,
              primalRead, Fin.addCases_right, Fin.addCases_left]
          · have : (⟨i, hi'⟩ : Fin (m + (m + J))) =
                Fin.natAdd m (Fin.natAdd m ⟨i - 2 * m, by omega⟩) := by ext; simp; omega
            rw [this, primalRead, Fin.addCases_right, Fin.addCases_right,
              primalRead, Fin.addCases_right, Fin.addCases_right]
        exact hpr
  · rw [if_neg hf, dif_neg hf]
    rfl

private theorem members_flatten_length {I : BlockInstance} {L : ℕ}
    (base : IpmIn ℕ I.n I.m I.J L I.K) (hm : Members I base.members) :
    ((List.ofFn (fun j : Fin I.J => (base.members j).map Fin.val)).flatten).length = I.m := by
  classical
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_map, List.sum_ofFn]
  have h (j : Fin I.J) : (base.members j).length =
      (Finset.univ.filter fun e => I.group e = j).card := by
    rw [← List.toFinset_card_of_nodup (hm j).1]
    congr 1
    ext e
    simp [(hm j).2 e]
  simp only [h]
  exact (Finset.card_eq_sum_card_fiberwise (f := I.group) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm.trans (by simp)

/-- Explicit `O(m * ell + J)` work bound on any grouped `BlockInstance` layout. -/
theorem work_source {I : BlockInstance} {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K)
    (hm : Members I base.members) (S ell : ℕ) (p : PointData I.n I.m I.J) :
    work (sourceInput base S (75 * ell + 3) p) ≤
      150 * I.m * ell + 975 * I.J * ell + 32 * I.m + 76 * I.J + 100 := by
  have hlen := members_flatten_length base hm
  unfold work sourceInput sourceStatic Trim.m Trim.J Trim.nb Trim.members
  dsimp only
  rw [hlen]
  have : (75 * ell + 3 + 1) * (2 * I.m + 13 * I.J) + 20 * I.m + 24 * I.J + 4 * I.m + 100 =
      150 * I.m * ell + 975 * I.J * ell + 32 * I.m + 76 * I.J + 100 := by ring
  omega

/-- Simplified `O(m * ell + 1)` bound using `I.J ≤ I.m` (from `I.group_nonempty`). -/
theorem work_source_le {I : BlockInstance} {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K)
    (hm : Members I base.members) (S ell : ℕ) (p : PointData I.n I.m I.J) :
    work (sourceInput base S (75 * ell + 3) p) ≤ 1125 * I.m * ell + 108 * I.m + 100 := by
  have hJ : I.J ≤ I.m := by
    simpa using Fintype.card_le_of_surjective I.group I.group_nonempty
  have hw := work_source base hm S ell p
  have h1 : 975 * I.J * ell ≤ 975 * I.m * ell :=
    Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 975 hJ)
  have h2 : 76 * I.J ≤ 76 * I.m := Nat.mul_le_mul_left 76 hJ
  have h3 : 150 * I.m * ell + 975 * I.m * ell = 1125 * I.m * ell := by ring
  omega

end Trim

/-- Compiled grouped trim `VerifiedRegion` wrapping `LowerComplete.{plan,code}`,
with explicit all-input work bound `Trim.work`. -/
theorem trim_region :
    ∃ R : VerifiedRegion Trim.output, ∀ x : TrimInput, R.plan.cost x ≤ Trim.work x :=
  ⟨Impl.Trim.region, Impl.Trim.region_cost⟩

/-! ## 3. Boundary region -/

/-- Empty exit reply returned on continuing and rejecting branches. -/
def emptyReply : Exit.Reply := (0, [], [], 0)

/-- Static boundary environment: `((ell, S), exitStatic, exitParams)`. -/
abbrev BoundaryEnv := (ℕ × ℕ) × Exit.Static × Exit.Params

/-- Input to the completed-stage boundary. `BlockCursorWords` comes first so the phase tag
is probed before the polymorphic `Store`. -/
abbrev BoundaryInput (Store : Type) := BlockCursorWords × BoundaryEnv × Store

/-- Output of the completed-stage boundary:
continuation tag (`0` = continue, `1` = reject/exhausted, `2` = accept),
updated cursor, exit reply, retained `BoundaryEnv`, and retained `Store`. -/
abbrev BoundaryResult (Store : Type) :=
  ℕ × BlockCursorWords × Exit.Reply × BoundaryEnv × Store

namespace Boundary

variable {Store : Type}

def ell (x : BoundaryInput Store) : ℕ := x.2.1.1.1
def S (x : BoundaryInput Store) : ℕ := x.2.1.1.2
def static (x : BoundaryInput Store) : Exit.Static := x.2.1.2.1
def params (x : BoundaryInput Store) : Exit.Params := x.2.1.2.2
def n (x : BoundaryInput Store) : ℕ := (static x).1.1
def m (x : BoundaryInput Store) : ℕ := (static x).1.2.1

/-- Penalty halve or drop on all three penalty arrays (`flow`, `slack`, `load`) of
`BlockCursorWords`, reusing `StageWords.Penalty.batchOutput`. -/
def penaltyCursor (ell : ℕ) (c : BlockCursorWords) : BlockCursorWords :=
  let k := c.1.2.1
  let tag := if k < 8 * ell then 0 else 1
  let j := if k < 8 * ell then k + 1 else 0
  ((tag, j, 169 * ell), c.2.1,
    (c.2.2.1,
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.1),
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.2.1),
     StageWords.Penalty.batchOutput ((k, ell), c.2.2.2.2.2)))

/-- Objective retry doubling on `BlockCursorWords`, reusing `StageWords.Double.priceOutput`. -/
def doubleCursor (ell : ℕ) (c : BlockCursorWords) : BlockCursorWords :=
  ((1, c.1.2.1 + 1, 169 * ell),
   (c.2.1.1, StageWords.Double.priceOutput c.2.1.2),
   ((2 * c.2.2.1.1, c.2.2.1.2), c.2.2.2))

def flowSlice (x : BoundaryInput Store) : List ℕ :=
  (List.range (m x)).map (Coordinates.read x.1.2.1.1)

def slackSlice (x : BoundaryInput Store) : List ℕ :=
  (List.range (m x)).map fun i => Coordinates.read x.1.2.1.1 (m x + i)

def yBalSlice (x : BoundaryInput Store) : List Parts :=
  (List.range (n x)).map (Coordinates.read x.1.2.1.2)

/-- The `Exit.Call` assembled on an objective boundary, anchored at vertex `0`. -/
def exitCall (x : BoundaryInput Store) : Exit.Call :=
  (static x, params x, (S x, x.1.2.2.1.1, x.1.2.2.1.2, 0),
    (flowSlice x, slackSlice x, yBalSlice x))

/-- Complete deterministic boundary transition calling `Exit.exitRun E`. -/
def output [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (x : BoundaryInput Store) : BoundaryResult Store :=
  if x.1.1.1 = 0 then
    (0, penaltyCursor (ell x) x.1, emptyReply, x.2.1, x.2.2)
  else
    let res := Exit.exitRun E (x.2.2, exitCall x)
    let y := res.2
    if Exit.flag y = 1 then
      (2, x.1, y, x.2.1, res.1)
    else if x.1.1.2.1 < 12 * ell x then
      (0, doubleCursor (ell x) x.1, emptyReply, x.2.1, res.1)
    else
      (1, x.1, emptyReply, x.2.1, res.1)

/-- Flat word encoding of a `BlockMove I Exit.Reply` returned by `boundaryPlan`. -/
def encodeMove {I : BlockInstance} (env : BoundaryEnv) (store : Store)
    (old : BlockCursor I) : BlockMove I Exit.Reply → BoundaryResult Store
  | .inl c => (0, encodeBlockCursor c, emptyReply, env, store)
  | .inr none => (1, encodeBlockCursor old, emptyReply, env, store)
  | .inr (some y) => (2, encodeBlockCursor old, y, env, store)

/-- Non-exit, non-clone overhead of the boundary region: `O(n + m + J)`. -/
def overhead (x : BoundaryInput Store) : ℕ :=
  6 * m x + 3 * n x +
    3 * x.1.2.1.2.length +
    3 * (x.1.2.2.2.1.length + x.1.2.2.2.2.1.length + x.1.2.2.2.2.2.length) + 200

private theorem batch_halve {d : ℕ} (v : Vector Fraction d) (k ell : ℕ) (hk : k < 8 * ell) :
    StageWords.Penalty.batchOutput ((k, ell),
      List.ofFn (fun i : Fin d => StageWords.encodeFraction v[i.val])) =
      List.ofFn (fun i : Fin d => StageWords.encodeFraction (v[i.val] / 2)) := by
  apply List.ext_getElem
  · simp [StageWords.Penalty.batchOutput]
  · intro i hi hj
    have he : i < d := by simpa using hj
    simp only [StageWords.Penalty.batchOutput, StageWords.Penalty.entry, Coordinates.read,
      List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getElem?_ofFn, dif_pos he,
      Option.getD_some, if_pos hk, StageWords.encodeFraction, Prod.mk.injEq]
    change v[i].num = v[i].num * 1 ∧ 2 * v[i].den = v[i].den * 2
    constructor <;> omega

private theorem batch_drop {d : ℕ} (v : Vector Fraction d) (k ell : ℕ) (hk : ¬ k < 8 * ell) :
    StageWords.Penalty.batchOutput ((k, ell),
      List.ofFn (fun i : Fin d => StageWords.encodeFraction v[i.val])) =
      List.ofFn (fun _ : Fin d => StageWords.encodeFraction (0 : Fraction)) := by
  apply List.ext_getElem
  · simp [StageWords.Penalty.batchOutput]
  · intro i hi hj
    have he : i < d := by simpa using hj
    simp only [StageWords.Penalty.batchOutput, StageWords.Penalty.entry,
      List.getElem_map, List.getElem_range, List.getElem_ofFn, if_neg hk,
      StageWords.encodeFraction, Prod.mk.injEq]
    constructor <;> rfl

theorem penaltyCursor_halve {I : BlockInstance} (ell k left : ℕ) (hk : k < 8 * ell)
    (p : PointData I.n I.m I.J) (s : BlockStage I.m I.J) :
    penaltyCursor ell (encodeBlockCursor ⟨.penalty k, left, p, s⟩) =
      encodeBlockCursor ⟨.penalty (k + 1), 169 * ell, p, s.halve.value⟩ := by
  unfold penaltyCursor encodeBlockCursor encodeBlockStage StageWords.phaseTag StageWords.phaseIndex
  simp only [hk, if_true]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  unfold BlockStage.halve
  simp only [Charged.thenDo_value, Charged.pay_value, tabulatePlan_value, Vector.getElem_ofFn]
  exact Prod.ext (batch_halve s.flow k ell hk)
    (Prod.ext (batch_halve s.slack k ell hk) (batch_halve s.load k ell hk))

theorem penaltyCursor_drop {I : BlockInstance} (ell k left : ℕ) (hk : ¬ k < 8 * ell)
    (p : PointData I.n I.m I.J) (s : BlockStage I.m I.J) :
    penaltyCursor ell (encodeBlockCursor ⟨.penalty k, left, p, s⟩) =
      encodeBlockCursor ⟨.objective 0, 169 * ell, p, s.drop.value⟩ := by
  unfold penaltyCursor encodeBlockCursor encodeBlockStage StageWords.phaseTag StageWords.phaseIndex
  simp only [hk, if_false]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  unfold BlockStage.drop
  simp only [Charged.thenDo_value, Charged.pay_value, Vector.getElem_replicate]
  exact Prod.ext (batch_drop s.flow k ell hk)
    (Prod.ext (batch_drop s.slack k ell hk) (batch_drop s.load k ell hk))

theorem doubleCursor_eq {I : BlockInstance} (ell k left : ℕ)
    (p : PointData I.n I.m I.J) (s : BlockStage I.m I.J) :
    doubleCursor ell (encodeBlockCursor ⟨.objective k, left, p, s⟩) =
      encodeBlockCursor
        ⟨.objective (k + 1), 169 * ell, p.doublePricesPlan.value, s.double.value⟩ := by
  have hp := StageWords.encode_doublePrices p
  unfold doubleCursor encodeBlockCursor encodeBlockStage StageWords.phaseTag StageWords.phaseIndex
  refine Prod.ext rfl (Prod.ext (Prod.ext hp.1 hp.2) ?_)
  unfold BlockStage.double StageWords.encodeFraction
  simp only [Charged.pay_value]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change 2 * s.tau.num = 2 * s.tau.num; rfl
  · change s.tau.den = 1 * s.tau.den; omega

theorem source_exitCall {I : BlockInstance} (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S : ℕ) (store : Store) (c : BlockCursor I) :
    exitCall (encodeBlockCursor c, ((ell, S), static, params), store) =
      Exit.mkCall static params S c.point c.stage := by
  have hflow : flowSlice (encodeBlockCursor c, ((ell, S), static, params), store) =
      c.point.flow.toList := by
    apply List.ext_getElem
    · simp [flowSlice, Boundary.m, Boundary.static, hm]
    · intro i hi hj
      have he : i < I.m := by simpa using hj
      let e : Fin I.m := ⟨i, he⟩
      simp only [flowSlice, Boundary.m, Boundary.static, hm, List.getElem_map, List.getElem_range,
        Vector.getElem_toList]
      change Coordinates.read (List.ofFn (primalRead c.point)) (Fin.castAdd (I.m + I.J) e).val =
        c.point.flow[e.val]
      rw [read_ofFn, primalRead, Fin.addCases_left]
  have hslack : slackSlice (encodeBlockCursor c, ((ell, S), static, params), store) =
      c.point.slack.toList := by
    apply List.ext_getElem
    · simp [slackSlice, Boundary.m, Boundary.static, hm]
    · intro i hi hj
      have he : i < I.m := by simpa using hj
      let e : Fin I.m := ⟨i, he⟩
      simp only [slackSlice, Boundary.m, Boundary.static, hm, List.getElem_map, List.getElem_range,
        Vector.getElem_toList]
      change Coordinates.read (List.ofFn (primalRead c.point))
        (Fin.natAdd I.m (Fin.castAdd I.J e)).val = c.point.slack[e.val]
      rw [read_ofFn, primalRead, Fin.addCases_right, Fin.addCases_left]
  have hyBal : yBalSlice (encodeBlockCursor c, ((ell, S), static, params), store) =
      c.point.yBal.toList := by
    apply List.ext_getElem
    · simp [yBalSlice, Boundary.n, Boundary.static, hn]
    · intro i hi hj
      have hv : i < I.n := by simpa using hj
      let v : Fin I.n := ⟨i, hv⟩
      simp only [yBalSlice, Boundary.n, Boundary.static, hn, List.getElem_map, List.getElem_range,
        Vector.getElem_toList]
      change Coordinates.read (List.ofFn (priceRead c.point)) (Fin.castAdd (I.m + I.J) v).val =
        c.point.yBal[v.val]
      rw [read_ofFn, priceRead, Fin.addCases_left]
  unfold exitCall Exit.mkCall
  rw [hflow, hslack, hyBal]
  rfl

/-- Exact replay of `Boundary.output E` against `boundaryPlan` (`Word/Controller.lean`) with
`Exit.blockExitWords`. -/
theorem source_output [Layout Store] [Formalgo.Code Store ℕ] {I : BlockInstance}
    (E : Evaluator Store) (store : Store) (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S A : ℕ) (T : ℕ → ℕ → ℕ) (c : BlockCursor I) :
    output E (encodeBlockCursor c, ((ell, S), static, params), store) =
      encodeMove ((ell, S), static, params) store c
        (boundaryPlan ell (Exit.blockExitWords E store static params S A T) c).value := by
  rcases c with ⟨phase, left, p, s⟩
  cases phase with
  | penalty k =>
    have htag : (encodeBlockCursor ⟨.penalty k, left, p, s⟩).1.1 = 0 := rfl
    unfold output
    rw [if_pos htag]
    unfold boundaryPlan
    by_cases hk : k < 8 * ell
    · simp only [hk, if_true, Charged.thenDo_value, Charged.pay_value, encodeMove, Boundary.ell]
      rw [penaltyCursor_halve ell k left hk p s]
    · simp only [hk, if_false, Charged.thenDo_value, Charged.pay_value, encodeMove, Boundary.ell]
      rw [penaltyCursor_drop ell k left hk p s]
  | objective k =>
    have htag : (encodeBlockCursor ⟨.objective k, left, p, s⟩).1.1 ≠ 0 := by
      change (1 : ℕ) ≠ 0; decide
    unfold output
    rw [if_neg htag, source_exitCall static params hn hm ell S store ⟨.objective k, left, p, s⟩]
    have hstore : (Exit.exitRun E (store, Exit.mkCall static params S p s)).1 = store := rfl
    unfold boundaryPlan Exit.blockExitWords
    simp only [Charged.thenDo_value, Charged.pay_value]
    rw [hstore]
    by_cases hf : Exit.flag (Exit.exitRun E (store, Exit.mkCall static params S p s)).2 = 1
    · rw [if_pos hf, if_pos hf]
      rfl
    · rw [if_neg hf, if_neg hf]
      have hidx : (encodeBlockCursor ⟨.objective k, left, p, s⟩).1.2.1 = k := rfl
      have hell : Boundary.ell
          (encodeBlockCursor ⟨.objective k, left, p, s⟩, ((ell, S), static, params), store) =
          ell := rfl
      rw [hidx, hell]
      by_cases hk : k < 12 * ell
      · rw [if_pos hk, if_pos hk]
        simp only [Charged.thenDo_value, Charged.pay_value, encodeMove]
        rw [doubleCursor_eq ell k left p s]
      · rw [if_neg hk, if_neg hk]
        rfl

/-- Explicit `O(n + m + J)` bound on `Boundary.overhead` at any encoded `BlockCursor I`. -/
theorem overhead_source {I : BlockInstance} (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S : ℕ) (store : Store) (c : BlockCursor I) :
    overhead (encodeBlockCursor c, ((ell, S), static, params), store) =
      6 * I.n + 15 * I.m + 6 * I.J + 200 := by
  unfold overhead Boundary.n Boundary.m Boundary.static encodeBlockCursor encodeBlockStage
    StageWords.encodePoint
  simp only [hn, hm, List.length_ofFn]
  omega

end Boundary

/-- Compiled completed-stage boundary `VerifiedRegion`, calling the frozen
`Word/Exit.exit_region` on objective stages and costing only `O(n + m + J)` on penalty stages. -/
theorem boundary_region {Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [Layout.MetricBound Store] (E : Evaluator Store) :
    ∃ (R : VerifiedRegion (Boundary.output E))
      (X : VerifiedRegion (Exit.exitRun E)) (A : ℕ),
      (∀ (I : BlockInstance) (d : Problem I) (F : Eval.Family) (V : Exit.BlockView I F)
        (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (x : Exit.Call),
        Exit.Ready d E F V κ W₀ T H store x → X.plan.cost (store, x) ≤ Exit.exitWork A T x) ∧
      ∀ x : BoundaryInput Store,
        R.plan.cost x ≤
          (if x.1.1.1 = 0 then 0
           else X.plan.cost (x.2.2, Boundary.exitCall x) + ClonePlan.work x.2.1.2) +
          Boundary.overhead x :=
  Impl.Boundary.boundary_region E

/-! ## 4. Rounded readout region -/

/-- Static graph words for readout: `((n, m, J), edges)` where `edges[e] = (tail e, head e)`. -/
abbrev ReadoutStatic := (ℕ × ℕ × ℕ) × List (ℕ × ℕ)

/-- Input to the rounded readout region:
static graph words, old `PointWords`, `cuts` in `Segments` form (`ends, flatMembers`),
`(S, N, alpha, h)`, primal response words, and price response words. -/
abbrev ReadoutInput :=
  ReadoutStatic × PointWords × (List ℕ × List ℕ) ×
    (ℕ × ℕ × FractionWords × FractionWords) × List Parts × List Parts

namespace Readout

def n (x : ReadoutInput) : ℕ := x.1.1.1
def m (x : ReadoutInput) : ℕ := x.1.1.2.1
def J (x : ReadoutInput) : ℕ := x.1.1.2.2
def edges (x : ReadoutInput) : List (ℕ × ℕ) := x.1.2
def point (x : ReadoutInput) : PointWords := x.2.1
def cuts (x : ReadoutInput) : List ℕ × List ℕ := x.2.2.1
def L (x : ReadoutInput) : ℕ := (cuts x).1.length
def S (x : ReadoutInput) : ℕ := x.2.2.2.1.1
def N (x : ReadoutInput) : ℕ := x.2.2.2.1.2.1
def alpha (x : ReadoutInput) : FractionWords := x.2.2.2.1.2.2.1
def h (x : ReadoutInput) : FractionWords := x.2.2.2.1.2.2.2
def primalWords (x : ReadoutInput) : List Parts := x.2.2.2.2.1
def priceWords (x : ReadoutInput) : List Parts := x.2.2.2.2.2

def splitEndpoint (x : ReadoutInput) (i : ℕ) : ℕ × ℕ :=
  if i < m x then
    ((Coordinates.read (edges x) i).1, n x + i)
  else
    let e := i - m x
    ((Coordinates.read (edges x) e).2, n x + e)

def splitGraphInput (x : ReadoutInput) : ArcRowsWords.Input :=
  (n x + m x, 2 * m x, (List.range (2 * m x)).map (splitEndpoint x))

def heads (x : ReadoutInput) : List ℕ :=
  (List.range (m x)).map fun e => (Coordinates.read (edges x) e).2

def splitNums (x : ReadoutInput) : List ℕ :=
  (List.range (2 * m x)).map (Coordinates.read (point x).1)

def loadDenoms (x : ReadoutInput) : List ℕ :=
  (List.range (J x)).map fun j => 4 * Coordinates.read (point x).1 (2 * m x + j)

/-- Assemble the `ReadoutWords.Input` for `Impl/Finite/ReadoutWords`. -/
def prepare (x : ReadoutInput) : ReadoutWords.Input :=
  (((n x, m x, L x), cuts x, NaturalIncidence.Endpoint.output (splitGraphInput x)),
   ((N x, (h x).1, (h x).2), (point x).1, primalWords x),
   (S x, N x, (alpha x).1 * (h x).1, (alpha x).2 * (h x).2),
   heads x, splitNums x, loadDenoms x, (point x).2, priceWords x)

/-- Source function of the rounded readout region. -/
def output (x : ReadoutInput) : PointWords := ReadoutWords.output (prepare x)

def sourceStatic {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K) : ReadoutStatic :=
  ((n, m, J), List.ofFn fun e : Fin m => ((x.tail e).val, (x.head e).val))

def sourceInput {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (α h : Fraction) (r : Fin (m + (m + J)) → Parts) (v : Fin (L + J) → Parts) :
    ReadoutInput :=
  (sourceStatic x, StageWords.encodePoint p,
   Segments.encode (CutEventsWords.sourceMembers x),
   (S, N, StageWords.encodeFraction α, StageWords.encodeFraction h),
   List.ofFn r, List.ofFn v)

/-- Preparation work (split incidence + four linear fills). -/
def prepareWork (x : ReadoutInput) : ℕ :=
  NaturalIncidence.Endpoint.work (n x + m x, 2 * m x, []) + 15 * m x + 3 * J x + 40

/-- Total all-input work bound of the rounded readout region. -/
def work (x : ReadoutInput) : ℕ :=
  prepareWork x + ReadoutWords.work (prepare x)

theorem prepare_source {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K)
    (p : PointData n m J) (S N : ℕ) (α h : Fraction)
    (r : Fin (m + (m + J)) → Parts) (v : Fin (L + J) → Parts) :
    prepare (sourceInput x p S N α h r v) = ReadoutWords.sourceInput x p S N α h r v := by
  have hsplit : splitGraphInput (sourceInput x p S N α h r v) =
      NaturalIncidence.Endpoint.finiteInput (Point.original x) (Point.midpoint (n := n)) := by
    unfold splitGraphInput NaturalIncidence.Endpoint.finiteInput
    have h2 : 2 * m = m + m := by omega
    refine Prod.ext rfl (Prod.ext h2 ?_)
    apply List.ext_getElem
    · simp [sourceInput, sourceStatic, Readout.m]; omega
    · intro i hi hj
      have hi' : i < m + m := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, splitEndpoint,
        sourceInput, sourceStatic, Readout.m, Readout.n, Readout.edges]
      by_cases him : i < m
      · rw [if_pos him]
        let e : Fin m := ⟨i, him⟩
        change ((Coordinates.read (List.ofFn fun e : Fin m => ((x.tail e).val, (x.head e).val))
            e.val).1, n + i) = _
        rw [read_ofFn]
        simp [Point.original, Point.midpoint, him, e]
      · rw [if_neg him]
        let e : Fin m := ⟨i - m, by omega⟩
        change ((Coordinates.read (List.ofFn fun e : Fin m => ((x.tail e).val, (x.head e).val))
            e.val).2, n + (i - m)) = _
        rw [read_ofFn]
        simp [Point.original, Point.midpoint, him, e]
  have hheads : heads (sourceInput x p S N α h r v) =
      List.ofFn (fun e : Fin m => (x.head e).val) := by
    apply List.ext_getElem
    · simp [heads, sourceInput, sourceStatic, Readout.m]
    · intro i hi hj
      have he : i < m := by simpa using hj
      let e : Fin m := ⟨i, he⟩
      simp only [heads, sourceInput, sourceStatic, Readout.m, Readout.edges,
        List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change (Coordinates.read (List.ofFn fun e : Fin m => ((x.tail e).val, (x.head e).val))
          e.val).2 = (x.head e).val
      rw [read_ofFn]
  have hsnums : splitNums (sourceInput x p S N α h r v) = List.ofFn p.splitNum := by
    apply List.ext_getElem
    · simp [splitNums, sourceInput, sourceStatic, Readout.m]; omega
    · intro i hi hj
      have hi' : i < m + m := by simpa using hj
      simp only [splitNums, sourceInput, sourceStatic, Readout.m, Readout.point,
        StageWords.encodePoint, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      by_cases him : i < m
      · let e : Fin m := ⟨i, him⟩
        change Coordinates.read (List.ofFn (primalRead p)) (Fin.castAdd (m + J) e).val =
          p.splitNum ⟨i, hi'⟩
        rw [read_ofFn, primalRead, Fin.addCases_left]
        simp [PointData.splitNum, him, e]
      · let e : Fin m := ⟨i - m, by omega⟩
        have hread : Coordinates.read (List.ofFn (primalRead p)) i =
            primalRead p (Fin.natAdd m (Fin.castAdd J e)) := by
          have hi_eq : i = (Fin.natAdd m (Fin.castAdd J e)).val := by simp [e]; omega
          conv_lhs => rw [hi_eq]
          exact read_ofFn (primalRead p) _
        change Coordinates.read (List.ofFn (primalRead p)) i = p.splitNum ⟨i, hi'⟩
        rw [hread, primalRead, Fin.addCases_right, Fin.addCases_left]
        simp [PointData.splitNum, him, e]
  have hloads : loadDenoms (sourceInput x p S N α h r v) =
      List.ofFn (fun j : Fin J => 4 * p.load[j.val]) := by
    apply List.ext_getElem
    · simp [loadDenoms, sourceInput, sourceStatic, Readout.J]
    · intro i hi hj
      have hj' : i < J := by simpa using hj
      let j : Fin J := ⟨i, hj'⟩
      simp only [loadDenoms, sourceInput, sourceStatic, Readout.m, Readout.J, Readout.point,
        StageWords.encodePoint, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change 4 * Coordinates.read (List.ofFn (primalRead p)) (2 * m + i) = 4 * p.load[j.val]
      rw [show 2 * m + i = (Fin.natAdd m (Fin.natAdd m j)).val by simp [j]; omega, read_ofFn,
        primalRead, Fin.addCases_right, Fin.addCases_right]
  have hL : Readout.L (sourceInput x p S N α h r v) = L := by
    simp [Readout.L, Readout.cuts, sourceInput, Segments.encode, CutEventsWords.sourceMembers]
  unfold prepare ReadoutWords.sourceInput CutEventsWords.sourceInput primalWordsInput
  rw [hsplit, hheads, hsnums, hloads, hL]
  rfl

/-- Exact equality of the rounded readout region with `updatePlan` (`OuterUpdate`),
generic in `(n, m, J, L, K)`. -/
theorem source_output {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K)
    (p : PointData n m J)
    (hi : ∀ u e, e ∈ x.inc u ↔ x.tail e = u ∨ x.head e = u)
    (S N : ℕ) (α h : Fraction) (r : Fin (m + (m + J)) → Parts) (v : Fin (L + J) → Parts) :
    output (sourceInput x p S N α h r v) =
      StageWords.encodePoint (updatePlan p x S N α h r v).value := by
  unfold output
  rw [prepare_source]
  exact StageWords.readout_encode x p hi S N α h r v

/-- Explicit sparse work bound of the rounded readout region on any represented call. -/
theorem work_source {n m J L K : ℕ} {V : Type} (x : IpmIn V n m J L K)
    (p : PointData n m J)
    (hi : ∀ u e, e ∈ x.inc u ↔ x.tail e = u ∨ x.head e = u)
    (S N : ℕ) (α h : Fraction) (r : Fin (m + (m + J)) → Parts) (v : Fin (L + J) → Parts)
    (W : ℕ) (hn : n ≤ 2 ^ W) (hm : m ≤ 2 ^ W) (hL : L ≤ 2 ^ W) :
    work (sourceInput x p S N α h r v) ≤
      NaturalIncidence.Endpoint.work (n + m, 2 * m, []) +
        (30 * W + 140) * Point.volume x + 20 * L + 4 * n + 25 * m + 12 * J + 72 * W + 329 := by
  unfold work prepareWork
  rw [prepare_source]
  have hw := ReadoutWords.source_work_le x p hi S N α h r v W hn hm hL
  change NaturalIncidence.Endpoint.work (n + m, 2 * m, []) + 15 * m + 3 * J + 40 +
    ReadoutWords.work (ReadoutWords.sourceInput x p S N α h r v) ≤ _
  omega

end Readout

/-- Compiled rounded readout `VerifiedRegion` wrapping `ReadoutWords.{plan,code}`,
with explicit work bound `Readout.work`. -/
theorem readout_region :
    ∃ R : VerifiedRegion Readout.output, ∀ x : ReadoutInput, R.plan.cost x ≤ Readout.work x :=
  ⟨Impl.Readout.region, Impl.Readout.region_cost⟩

/-! ## 5. Guarded stage loop region -/

/-- Persistent state carried across steps of the guarded stage loop.
`BlockCursorWords` comes first so `left` and `phaseTag` are probed before `Cfg × Store`,
and the polymorphic `(Cfg × Store)` sits at the tail. -/
abbrev LoopState (Cfg Store : Type) :=
  BlockCursorWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv × Cfg × Store

/-- Output of the open compiled refinement callback:
status flag (`1` = new point installed, `0` = reject) and updated loop state. -/
abbrev Refined (Cfg Store : Type) := ℕ × LoopState Cfg Store

/-- Open compiled refinement callback type. -/
abbrev RefineCall (Cfg Store : Type) := LoopState Cfg Store → Refined Cfg Store

/-- Output of one stage action:
status flag (`0` = continue, `1` = reject/exhausted, `2` = accept),
exit reply (`emptyReply` unless flag is `2`), and loop state. -/
abbrev LoopReply (Cfg Store : Type) := ℕ × Exit.Reply × LoopState Cfg Store

/-- Input to the guarded stage loop: `(fuel, metricCap)` and initial loop state. -/
abbrev LoopInput (Cfg Store : Type) := (ℕ × ℕ) × LoopState Cfg Store

/-- Loop frame of `Engine.GuardedCountdown`. -/
abbrev LoopFrame (Cfg Store : Type) := GuardedCountdown.Frame (LoopReply Cfg Store)

/-- Terminal decision of the guarded stage loop:
status (`2` = accepted with exit reply, `1` = rejected with `emptyReply`),
exit reply, and final tape offset. -/
abbrev Decision := ℕ × Exit.Reply × ℕ

/-- Concrete (non-polymorphic) portion of `LoopReply Cfg Store`, used for explicit copy and
metric-scan work bounds. -/
abbrev LoopConcrete :=
  ℕ × Exit.Reply × BlockCursorWords × (List ℕ × ℕ) × TrimStatic × BoundaryEnv

def loopConcrete {Cfg Store : Type} (r : LoopReply Cfg Store) : LoopConcrete :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)

namespace Loop

section Core

variable {Cfg Store : Type}

def withPoint (x : LoopState Cfg Store) (p : PointWords) : LoopState Cfg Store :=
  ((x.1.1, p, x.1.2.2), x.2)

def withLeft (x : LoopState Cfg Store) (left : ℕ) : LoopState Cfg Store :=
  (((x.1.1.1, x.1.1.2.1, left), x.1.2), x.2)

def withTrimStatic (x : LoopState Cfg Store) (t : TrimStatic) : LoopState Cfg Store :=
  (x.1, x.2.1, t, x.2.2.2)

def trimCallInput (x : LoopState Cfg Store) : TrimInput :=
  (x.2.2.1, (x.2.2.2.1.1.2, 75 * x.2.2.2.1.1.1 + 3), x.1.2.1)

def boundaryCallInput (x : LoopState Cfg Store) : BoundaryInput Store :=
  (x.1, x.2.2.2.1, x.2.2.2.2.2)

def boundaryReply [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  let r := Boundary.output E (boundaryCallInput x)
  (r.1, r.2.2.1, (r.2.1, x.2.1, x.2.2.1, r.2.2.2.1, x.2.2.2.2.1, r.2.2.2.2))

def afterRefine (z : Refined Cfg Store) : LoopReply Cfg Store :=
  if z.1 = 1 then
    (0, emptyReply, withLeft z.2 (z.2.1.1.2.2 - 1))
  else
    (1, emptyReply, z.2)

def activeReply (call : RefineCall Cfg Store) (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  let t := Trim.output (trimCallInput x)
  let x' := withPoint (withTrimStatic x t.1) t.2.2
  if t.2.1 = 1 then afterRefine (call x') else (1, emptyReply, x')

/-- One complete action of the flat word controller: boundary if `left = 0`, else trim + refine. -/
def action [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (call : RefineCall Cfg Store) (x : LoopState Cfg Store) : LoopReply Cfg Store :=
  if x.1.1.2.2 = 0 then boundaryReply E x else activeReply call x

/-- Transition on `LoopReply` used by `Engine.GuardedCountdown`. -/
def step [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (call : RefineCall Cfg Store) (r : LoopReply Cfg Store) : LoopReply Cfg Store :=
  action E call r.2.2

/-- Stopping flag of `Engine.GuardedCountdown`: `0` to continue, nonzero to stop. -/
def flag (r : LoopReply Cfg Store) : ℕ := r.1

/-- Unbounded-metric fuel recursion on `LoopState`. -/
def runStages [Layout Store] [Formalgo.Code Store ℕ] (E : Evaluator Store)
    (call : RefineCall Cfg Store) : ℕ → LoopState Cfg Store → LoopReply Cfg Store
  | 0, x => (1, emptyReply, x)
  | k + 1, x =>
    let z := action E call x
    if z.1 = 0 then runStages E call k z.2.2 else z

def decision (r : LoopReply Cfg Store) : Decision :=
  if r.1 = 2 then (2, r.2.1, r.2.2.2.1.2) else (1, emptyReply, r.2.2.2.1.2)

def start (x : LoopInput Cfg Store) : LoopFrame Cfg Store :=
  ((x.1.1, x.1.2, 0), 0, emptyReply, x.2)

def terminal (z : LoopFrame Cfg Store) : Decision :=
  if z.1.2.2 = 0 ∧ z.2.1 = 2 then (2, z.2.2.1, z.2.2.2.2.1.2)
  else (1, emptyReply, z.2.2.2.2.1.2)

/-- Complete guarded stage loop via `Engine.GuardedCountdown.output`. -/
def run [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (x : LoopInput Cfg Store) :
    LoopFrame Cfg Store :=
  GuardedCountdown.output (step E call) flag (start x)

def output [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (x : LoopInput Cfg Store) :
    Decision :=
  terminal (run E call x)

/-- Metric-fitting trajectory predicate: every continuing step fits `inputMetric ≤ C`. -/
def Fits [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (C : ℕ) :
    ℕ → LoopState Cfg Store → Prop
  | 0, _ => True
  | k + 1, x =>
    let z := action E call x
    inputMetric z ≤ C ∧ (z.1 = 0 → Fits E call C k z.2.2)

/-- Every continuing action carries `emptyReply` in its reply slot. -/
theorem action_reply_of_cont [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (s : LoopState Cfg Store)
    (hc : (action E call s).1 = 0) :
    (action E call s).2.1 = emptyReply := by
  unfold action at hc ⊢
  by_cases h0 : s.1.1.2.2 = 0
  · rw [if_pos h0] at hc ⊢
    unfold boundaryReply Boundary.output at hc ⊢
    dsimp only at hc ⊢
    split_ifs at hc ⊢ <;> rfl
  · rw [if_neg h0] at hc ⊢
    unfold activeReply at hc ⊢
    dsimp only at hc ⊢
    split_ifs at hc ⊢ with ht
    · unfold afterRefine at hc ⊢
      split_ifs at hc ⊢
      rfl

private theorem stopped [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (k : ℕ) (z : LoopFrame Cfg Store)
    (h : GuardedCountdown.flag flag z ≠ 0) :
    Countdown.run (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call)) k z = z := by
  cases k <;> simp [Countdown.run, h]

theorem run_eq [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (k C : ℕ) (r : LoopReply Cfg Store)
    (hflag : flag r = 0) (hf : Fits E call C k r.2.2) :
    terminal (Countdown.run (GuardedCountdown.flag flag) (GuardedCountdown.next (step E call))
      k ((k, C, 0), r)) = decision (runStages E call k r.2.2) := by
  induction k generalizing r with
  | zero =>
    simp [Countdown.run, runStages, terminal, decision]
    change r.1 = 0 at hflag
    omega
  | succ k ih =>
    have hb : GuardedCountdown.flag flag ((k + 1, C, 0), r) = 0 := hflag
    rw [Countdown.run, if_pos hb]
    have hfit : GuardedCountdown.accepted (step E call) ((k + 1, C, 0), r) := hf.1
    unfold GuardedCountdown.next
    rw [if_pos hfit]
    let z := action E call r.2.2
    change terminal (Countdown.run (GuardedCountdown.flag flag)
      (GuardedCountdown.next (step E call)) k ((k, C, 0), z)) = _
    rw [runStages]
    change _ = decision (if z.1 = 0 then runStages E call k z.2.2 else z)
    by_cases hz : z.1 = 0
    · rw [if_pos hz]
      exact ih z hz (hf.2 hz)
    · rw [if_neg hz, stopped E call k _
        (show GuardedCountdown.flag flag ((k, C, 0), z) ≠ 0 from hz)]
      simp [terminal, decision]

/-- Exact replay of the guarded stage loop on every metric-fitting trajectory (`Fits`),
matching `runStages`. -/
theorem output_eq [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (call : RefineCall Cfg Store) (x : LoopInput Cfg Store)
    (h : Fits E call x.1.2 x.1.1 x.2) :
    output E call x = decision (runStages E call x.1.1 x.2) :=
  run_eq E call x.1.1 x.1.2 (0, emptyReply, x.2) rfl h

end Core

/-! ### Replay against `Word/Controller.blockStep` and `StageLoop` (`meterLoop`) -/

section Replay

variable {I : BlockInstance} {L : ℕ} {Cfg Store : Type}

def sourceState (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store) (c : BlockCursor I) (xs : List ℕ) (i : ℕ) :
    LoopState Cfg Store :=
  (encodeBlockCursor c, (xs, i), Trim.sourceStatic base, ((ell, S), static, params), cfg, store)

def sourceRefined (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store) (c : BlockCursor I) (q : PointData I.n I.m I.J)
    (xs : List ℕ) : Option (PointData I.n I.m I.J) × ℕ → Refined Cfg Store
  | (none, j) => (0, sourceState base static params ell S cfg store { c with point := q } xs j)
  | (some p, j) => (1, sourceState base static params ell S cfg store { c with point := p } xs j)

/-- Contract of the open compiled refinement callback on cursors satisfying `Inv`.
WP6 instantiates `Inv` with `Shape d τ` (or `fun _ => True`). -/
def RealizesOn (Inv : BlockCursor I → Prop)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store)
    (call : RefineCall Cfg Store) (provider : BlockRefine I StoredTape.Ret) : Prop :=
  ∀ (c : BlockCursor I) (q : PointData I.n I.m I.J) (r : ℕ),
    Inv c → c.left = r + 1 →
    (blockTrimPlan c.point base S (75 * ell + 3)).value = some q →
    ∀ (xs : List ℕ) (i : ℕ),
      call (sourceState base static params ell S cfg store { c with point := q } xs i) =
        sourceRefined base static params ell S cfg store c q xs
          (BinaryReplay.run xs ((fun z : FiniteMeter _ => z.value) <$> provider c q) i)

/-- Single-step correspondence between a flat `LoopReply` and a `BlockMove` with tape offset. -/
def Matches (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (cfg : Cfg) (store : Store) (xs : List ℕ)
    (r : LoopReply Cfg Store) (v : BlockMove I Exit.Reply × ℕ) : Prop :=
  r.2.2.2.1 = (xs, v.2) ∧
  match v.1 with
  | .inl c => r.1 = 0 ∧ r.2.1 = emptyReply ∧
      r.2.2 = sourceState base static params ell S cfg store c xs v.2
  | .inr none => r.1 = 1 ∧ r.2.1 = emptyReply
  | .inr (some y) => r.1 = 2 ∧ r.2.1 = y

/-- Encode the terminal `Option Exit.Reply × ℕ` of `meterLoop` into `Decision`. -/
def answerWords : Option Exit.Reply × ℕ → Decision
  | (none, j) => (1, emptyReply, j)
  | (some y, j) => (2, y, j)

@[local simp] private theorem run_pure {α : Type} (xs : List ℕ) (a : α) (i : ℕ) :
    BinaryReplay.run xs (pure a) i = (a, i) := rfl

/-- One flat controller action simulates one `blockStep` with its binary tape consumption. -/
theorem action_source [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (Inv : BlockCursor I → Prop)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S A : ℕ) (T : ℕ → ℕ → ℕ) (cfg : Cfg) (store : Store)
    (call : RefineCall Cfg Store) (provider : BlockRefine I StoredTape.Ret)
    (hcall : RealizesOn Inv base static params ell S cfg store call provider)
    (c : BlockCursor I) (hc : Inv c) (xs : List ℕ) (i : ℕ) :
    Matches base static params ell S cfg store xs
      (action E call (sourceState base static params ell S cfg store c xs i))
      (BinaryReplay.run xs ((fun z : FiniteMeter _ => z.value) <$>
        blockStep base S ell provider (Exit.blockExitWords E store static params S A T) c) i) := by
  cases hl : c.left with
  | zero =>
    have h0 : (sourceState base static params ell S cfg store c xs i).1.1.2.2 = 0 := hl
    rw [action, if_pos h0]
    simp only [blockStep, hl, BinaryReplay.run_map, run_pure]
    unfold boundaryReply boundaryCallInput
    have hb := Boundary.source_output E store static params hn hm ell S A T c
    change Matches base static params ell S cfg store xs
      (let r := Boundary.output E (encodeBlockCursor c, ((ell, S), static, params), store)
       (r.1, r.2.2.1, (r.2.1, (xs, i), Trim.sourceStatic base, r.2.2.2.1, cfg, r.2.2.2.2)))
      ((boundaryPlan ell (Exit.blockExitWords E store static params S A T) c).value, i)
    rw [hb]
    rcases (boundaryPlan ell (Exit.blockExitWords E store static params S A T) c).value with
      c' | (_ | y)
    all_goals simp [Matches, Boundary.encodeMove, sourceState]
  | succ r =>
    have h0 : (sourceState base static params ell S cfg store c xs i).1.1.2.2 ≠ 0 := by
      change c.left ≠ 0; omega
    rw [action, if_neg h0, activeReply]
    have htr : trimCallInput (sourceState base static params ell S cfg store c xs i) =
        Trim.sourceInput base S (75 * ell + 3) c.point := rfl
    rw [htr, Trim.source_output]
    cases ht : (blockTrimPlan c.point base S (75 * ell + 3)).value with
    | none =>
      simp [Trim.encodeReply, blockStep, hl, ht,
        Matches, withPoint, withTrimStatic, sourceState]
    | some q =>
      have hst : withPoint (withTrimStatic (sourceState base static params ell S cfg store c xs i)
          (Trim.sourceStatic base)) (Trim.encodeReply c.point (some q)).2 =
          sourceState base static params ell S cfg store { c with point := q } xs i := rfl
      rw [hst]
      simp only [Trim.encodeReply]
      rw [hcall c q r hc hl ht xs i]
      simp only [blockStep, hl, ht, BinaryReplay.run_map, BinaryReplay.run_bind]
      generalize hr : BinaryReplay.run xs (provider c q) i = z
      rcases z with ⟨z, j⟩
      cases hz : z.value with
      | none =>
        simp [hz, sourceRefined, afterRefine, Matches, sourceState,
          FiniteMeter.prepend, FiniteMeter.map]
      | some p =>
        simp [hz, sourceRefined, afterRefine, Matches, sourceState, withLeft, hl,
          FiniteMeter.prepend, FiniteMeter.map, BlockCursor.advance, encodeBlockCursor]

/-- Fuel recursion `runStages` exactly simulates `meterLoop` over `blockStep` on any cursor
satisfying a step-preserved invariant `Inv`. -/
theorem runStages_source [Layout Store] [Formalgo.Code Store ℕ]
    (E : Evaluator Store) (Inv : BlockCursor I → Prop)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S A : ℕ) (T : ℕ → ℕ → ℕ) (cfg : Cfg) (store : Store)
    (call : RefineCall Cfg Store) (provider : BlockRefine I StoredTape.Ret)
    (hInv : ∀ c, Inv c →
      (blockStep base S ell provider (Exit.blockExitWords E store static params S A T) c).Ensures
        (fun z => continues Inv z.value))
    (hcall : RealizesOn Inv base static params ell S cfg store call provider)
    (k : ℕ) (c : BlockCursor I) (hc : Inv c) (xs : List ℕ) (i : ℕ) :
    decision (runStages E call k (sourceState base static params ell S cfg store c xs i)) =
      answerWords (BinaryReplay.run xs ((fun z : FiniteMeter _ => z.value) <$>
        meterLoop (blockStep base S ell provider (Exit.blockExitWords E store static params S A T))
          none k c) i) := by
  induction k generalizing c i with
  | zero => rfl
  | succ k ih =>
    have hact := action_source E Inv base static params hn hm ell S A T cfg store
      call provider hcall c hc xs i
    have hcont := BinaryReplay.sound (hInv c hc) ((xs.drop i).map BinaryReplay.digit)
    rw [← BinaryReplay.run_value] at hcont
    rw [BinaryReplay.run_map] at hact
    simp only [runStages, meterLoop, BinaryReplay.run_map, BinaryReplay.run_bind]
    generalize hr : BinaryReplay.run xs
      (blockStep base S ell provider (Exit.blockExitWords E store static params S A T) c) i =
      z at hact hcont ⊢
    rcases z with ⟨z, j⟩
    rcases hact with ⟨hoff, hmove⟩
    let y := action E call (sourceState base static params ell S cfg store c xs i)
    change y.2.2.2.1 = (xs, j) at hoff
    cases hval : z.value with
    | inl c' =>
      rw [hval] at hmove hcont
      obtain ⟨h0, _, hst⟩ := hmove
      change decision (if y.1 = 0 then runStages E call k y.2.2 else y) = _
      rw [if_pos h0, hst, ih c' hcont j]
      simp only [BinaryReplay.run_bind, BinaryReplay.run_map, run_pure, FiniteMeter.prepend]
    | inr o =>
      cases o with
      | none =>
        rw [hval] at hmove
        obtain ⟨h1, _⟩ := hmove
        change y.1 = 1 at h1
        change decision (if y.1 = 0 then runStages E call k y.2.2 else y) = _
        rw [if_neg (by omega : y.1 ≠ 0)]
        simp [decision, h1, hoff, answerWords]
      | some w =>
        rw [hval] at hmove
        obtain ⟨h2, hw⟩ := hmove
        change y.1 = 2 at h2
        change y.2.1 = w at hw
        change decision (if y.1 = 0 then runStages E call k y.2.2 else y) = _
        rw [if_neg (by omega : y.1 ≠ 0)]
        simp [decision, h2, hw, hoff, answerWords]

/-- Complete replay theorem for the guarded stage loop: on every metric-fitting trajectory
(`Fits`), `Loop.output E call` agrees bit-for-bit with `meterLoop` over `blockStep`
(`Word/Controller.lean`), including the accepted `Exit.Reply` and consumed tape offset. -/
theorem output_source [Layout Store] [Formalgo.Code Store ℕ] [Formalgo.Code Cfg ℕ]
    [ClonePlan Cfg] [ClonePlan Store] [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (Inv : BlockCursor I → Prop)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (hn : static.1.1 = I.n) (hm : static.1.2.1 = I.m)
    (ell S A : ℕ) (T : ℕ → ℕ → ℕ) (cfg : Cfg) (store : Store)
    (call : RefineCall Cfg Store) (provider : BlockRefine I StoredTape.Ret)
    (hInv : ∀ c, Inv c →
      (blockStep base S ell provider (Exit.blockExitWords E store static params S A T) c).Ensures
        (fun z => continues Inv z.value))
    (hcall : RealizesOn Inv base static params ell S cfg store call provider)
    (k C : ℕ) (c : BlockCursor I) (hc : Inv c) (xs : List ℕ) (i : ℕ)
    (hfit : Fits E call C k (sourceState base static params ell S cfg store c xs i)) :
    output E call ((k, C), sourceState base static params ell S cfg store c xs i) =
      answerWords (BinaryReplay.run xs ((fun z : FiniteMeter _ => z.value) <$>
        meterLoop (blockStep base S ell provider (Exit.blockExitWords E store static params S A T))
          none k c) i) := by
  rw [output_eq E call _ hfit]
  exact runStages_source E Inv base static params hn hm ell S A T cfg store
    call provider hInv hcall k c hc xs i

end Replay

/-! ### Explicit per-step and all-path cost bounds -/

/-- Exact per-step action cost bound in terms of the compiled exit region `X` and the open
compiled refinement region `p`. -/
noncomputable def actionBound {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Layout Cfg] [Formalgo.Code Cfg ℕ]
    (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) (C_act : ℕ)
    (s : LoopState Cfg Store) : ℕ :=
  if s.1.1.2.2 = 0 then
    (if s.1.1.1 = 0 then 0
     else X.plan.cost (s.2.2.2.2.2, Boundary.exitCall (boundaryCallInput s)) +
       ClonePlan.work s.2.2.2.1.2) +
      Boundary.overhead (boundaryCallInput s) + C_act
  else
    let t := Trim.output (trimCallInput s)
    Trim.work (trimCallInput s) +
      (if t.2.1 = 1 then p.plan.cost (withPoint (withTrimStatic s t.1) t.2.2) else 0) +
      C_act

/-- Exact per-iteration body cost bound of `Engine.GuardedCountdown` on a continuing state `s`:
action cost + rollback copy + metric scan + constant framing. -/
noncomputable def stepBodyBound {Cfg Store : Type} [Layout Store] [Formalgo.Code Store ℕ]
    [Layout Cfg] [Formalgo.Code Cfg ℕ]
    [RawMetricPlan.Measure Cfg] [RawMetricPlan.Measure Store]
    (E : Evaluator Store) (X : VerifiedRegion (Exit.exitRun E))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call)
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (C_step : ℕ) (s : LoopState Cfg Store) : ℕ :=
  let r : LoopReply Cfg Store := (0, emptyReply, s)
  let y : LoopReply Cfg Store := action E call s
  actionBound E X call p C_step s +
    copyExtra.plan.cost s.2.2.2.2 + ClonePlan.work (loopConcrete r) +
    measureExtra.plan.cost y.2.2.2.2.2.2 + RawMetricPlan.work (loopConcrete y) + C_step

end Loop

/-- **Guarded stage loop region** via `Engine.GuardedCountdown.verified`, parameterized by an open
compiled refinement region `p : VerifiedRegion call` and an evaluator `E : Evaluator Store`
(together with copy and metric-scan regions for the polymorphic `Cfg × Store` tail).

The all-path cost bound holds for EVERY execution (early acceptance, early rejection, metric-cap
abort, or fuel exhaustion), whenever a step-preserved invariant `Inv` bounds each step's body work
by `B`. -/
theorem stageLoop_region {Cfg Store : Type}
    [Layout Cfg] [Formalgo.Code Cfg ℕ] [Loader Cfg] [Layout.MetricBound Cfg]
    [ClonePlan Cfg] [RawMetricPlan.Measure Cfg]
    [Layout Store] [Formalgo.Code Store ℕ] [Loader Store] [Layout.MetricBound Store]
    [ClonePlan Store] [RawMetricPlan.Measure Store]
    (E : Evaluator Store)
    (copyExtra : VerifiedRegion (fun z : Cfg × Store => (z, z)))
    (measureExtra : VerifiedRegion (fun z : Cfg × Store => (z, RawMetricPlan.measure z)))
    (call : RefineCall Cfg Store) (p : VerifiedRegion call) :
    ∃ (R : VerifiedRegion (Loop.output E call))
      (X : VerifiedRegion (Exit.exitRun E)) (A C_step : ℕ),
      (∀ (I : BlockInstance) (d : Problem I) (F : Eval.Family) (V : Exit.BlockView I F)
        (κ : ℝ) (W₀ : ℕ) (T H : ℕ → ℕ → ℕ) (store : Store) (x : Exit.Call),
        Exit.Ready d E F V κ W₀ T H store x → X.plan.cost (store, x) ≤ Exit.exitWork A T x) ∧
      ∀ (Inv : LoopState Cfg Store → Prop) (B : ℕ) (x : LoopInput Cfg Store),
        Inv x.2 →
        (∀ s, Inv s → (Loop.action E call s).1 = 0 → Inv (Loop.action E call s).2.2) →
        (∀ s, Inv s → Loop.stepBodyBound E X call p copyExtra measureExtra C_step s ≤ B) →
        R.plan.cost x ≤ x.1.1 * (B + 2) + C_step :=
  Impl.Loop.stageLoop_region E copyExtra measureExtra call p

/-! ## 6. Satisfiability and non-vacuity (Protocol Rule 7)

Demonstrate that:
1. `Eval.CircuitStore` (the rational-circuit evaluator store from `Word/Eval.lean`) and concrete
   configuration types like `Unit` synthesize all typeclasses required by `boundary_region` and
   `stageLoop_region`;
2. `copyExtra` and `measureExtra` exist for `Unit × Eval.CircuitStore`;
3. `Loop.RealizesOn`, `Loop.Fits`, and the `stageLoop_region` hypotheses are jointly satisfiable
   for any `BlockInstance`. -/

section Satisfiability

/-- `Eval.CircuitStore` meets every typeclass required by `boundary_region` and
`stageLoop_region`. -/
example : Layout CircuitStore := inferInstance
example : Formalgo.Code CircuitStore ℕ := inferInstance
example : Loader CircuitStore := inferInstance
example : Layout.MetricBound CircuitStore := inferInstance
example : ClonePlan CircuitStore := inferInstance
example : RawMetricPlan.Measure CircuitStore := inferInstance

/-- `ℕ` (or any concrete flat configuration type) meets every `Cfg` typeclass. -/
example : Layout ℕ := inferInstance
example : Formalgo.Code ℕ ℕ := inferInstance
example : Loader ℕ := inferInstance
example : Layout.MetricBound ℕ := inferInstance
example : ClonePlan ℕ := inferInstance
example : RawMetricPlan.Measure ℕ := inferInstance

/-- Concrete copy and metric-scan regions exist for `ℕ × CircuitStore`. -/
theorem circuitStore_extra_regions :
    ∃ (copyExtra : VerifiedRegion (fun z : ℕ × CircuitStore => (z, z)))
      (measureExtra : VerifiedRegion (fun z : ℕ × CircuitStore =>
        (z, RawMetricPlan.measure z))),
      (∀ z, copyExtra.plan.cost z ≤ ClonePlan.work z + 4) ∧
      (∀ z, measureExtra.plan.cost z ≤ RawMetricPlan.work z + 4) :=
  Impl.Extra.circuitStore_extra

/-- A concrete always-rejecting refinement callback satisfies `Loop.RealizesOn` against the
trivial rejecting `BlockRefine`, and has a metric cap `C` satisfying `Loop.Fits` for any
fuel `k`. -/
theorem exists_realizing_loop {I : BlockInstance} {L : ℕ}
    (E : Evaluator CircuitStore)
    (base : IpmIn ℕ I.n I.m I.J L I.K) (static : Exit.Static) (params : Exit.Params)
    (ell S : ℕ) (store : CircuitStore) (c : BlockCursor I) (xs : List ℕ) (i k : ℕ) :
    let call : RefineCall ℕ CircuitStore := fun s => (0, s)
    let provider : BlockRefine I StoredTape.Ret := fun _ _ => pure ⟨none, FiniteWork.zero⟩
    Loop.RealizesOn (fun _ => True) base static params ell S 0 store call provider ∧
    ∃ C : ℕ, Loop.Fits E call C k
      (Loop.sourceState base static params ell S 0 store c xs i) := by
  refine ⟨?_, ?_⟩
  · intro c' q r _ _ _ xs' i'
    rfl
  · suffices h : ∀ (n : ℕ) (s : LoopState ℕ CircuitStore),
        ∃ C : ℕ, Loop.Fits E (fun s => (0, s)) C n s from h k _
    intro n
    induction n with
    | zero => intro s; exact ⟨0, trivial⟩
    | succ n ih =>
      intro s
      obtain ⟨C', hC'⟩ := ih (Loop.action E (fun s => (0, s)) s).2.2
      refine ⟨max (inputMetric (Loop.action E (fun s => (0, s)) s)) C',
        le_max_left _ _, fun _ => ?_⟩
      have mono : ∀ (m C₁ C₂ : ℕ) (t : LoopState ℕ CircuitStore),
          C₁ ≤ C₂ → Loop.Fits E (fun s => (0, s)) C₁ m t →
            Loop.Fits E (fun s => (0, s)) C₂ m t := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _; trivial
        | succ m ihm =>
          intro C₁ C₂ t hle ht
          exact ⟨ht.1.trans hle, fun h0 => ihm C₁ C₂ _ hle (ht.2 h0)⟩
      exact mono n C' _ _ (le_max_right _ _) hC'

end Satisfiability

end BlockFlow.Word.StageRegion
