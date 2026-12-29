import BlockFlow.Word.Setup.Lift
import BlockFlow.Word.Setup.Arith
import BlockFlow.Word.Setup.Bucket
import BlockFlow.Word.Setup.Blocks
import MachineKit.VerifiedCountdown

/-!
# Setup Stage D1a: row residuals and sparse cut-column sweep

Computes in `O(n + m + J + L + ∑_k ∑_{u ∈ C_k} (1 + splitDegree u))` word operations:
1. Exact signed row residuals `splitRes` (length `n + m`) and `loadRes` (length `J`) over `S * D`.
2. Cut Pass 1 (with timestamp `mark` array, length `n + m`, never cleared between cuts):
   computes `cutDeg`, `cutW`, and `cutG` (length `L`).
3. Cut Pass 2: fills a flat `List ℕ` of length `4 * totalCutNnz` with
   `[coord, kk, val.1, val.2]` (one half-edge per inner step) and reinterprets it as
   `cutRaw : List Bucket.Tagged` in zero extra work via `Lift.liftRowsRegion`.
4. Double stable bucketing (`Bucket.bucketEntriesRegion`):
   - First bucket by `coord < 2*m` → `(cutRowCounts, cutRowEnds, cutRowFlat)` (cut entries per
     primal coordinate in strictly ascending `kk` order).
   - Expand tags in 1 linear pass (`2*m + totalCutNnz`) and bucket by `kk < L` →
     `(cutColCounts, cutColEnds, cutColFlat)` (cut entries per cut column in strictly ascending
     `coord` order).
   - Accumulate `cutColTotals` and `cutWeights = nG * cutColTotals` in 1 linear pass.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Cuts

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Word.Exit.Pass
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

abbrev CutWords := List ℕ × List ℕ

/-- Probe for `Countdown.more (fun x : ℕ × D => x.1) (fun _ => 0)`. -/
def headRemProbe (D : Type) [Layout D] :
    CheckedProbe (Countdown.more (fun x : ℕ × D => x.1) (fun _ => 0)) where
  limit := 0
  code :=
    { stmt := .skip
      formed := trivial
      expr := .var 0
      factor := 1
      range := .stable
      sound := by
        intro W x st hr
        refine ⟨st, 1, x.1, ⟨by omega, ?_⟩, hr, ?_, ?_, le_rfl⟩
        · intro V t _ _ view _
          exact ⟨t, 1, .skip _, view, by omega, le_rfl⟩
        · have h0 : st.env 0 = x.1 := by
            have := hr.values 0 (by change 0 < (x.1 :: Layout.fields x.2).length; simp)
            simpa [Layout.fields] using this
          have hlt : x.1 < W := hr.fits x.1 (by change x.1 ∈ x.1 :: Layout.fields x.2; simp)
          simp [evalExpr, h0, hlt]
        · unfold Countdown.more
          simp only [true_and, and_true]
          omega }

/-- Polynomial envelope `m + i + C * (m + i + 2) ^ d`. -/
def polyCap (C d : ℕ) : Envelope where
  eval m i := m + i + C * (m + i + 2) ^ d
  mono hm hi := Nat.add_le_add (Nat.add_le_add hm hi)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))
  covers _ _ := by omega
  small hf hg := by
    letI := hf
    letI := hg
    exact Growth.add (f := fun x => _ + _) (g := fun x => C * (_ + _ + 2) ^ d)

/-! ## Step 1: Row residuals `splitRes` (length `n + m`) and `loadRes` (length `J`) -/

abbrev SplitInitIn := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List Parts × List Parts)
-- ((n, m, D, S), (flows, slacks), (demand, cap))

def splitInitEntry (x : SplitInitIn) (u : ℕ) : Parts :=
  let n := x.1.1
  let D := x.1.2.2.1
  let S := x.1.2.2.2
  if u < n then
    let dm := Coordinates.read x.2.2.1 u
    (S * dm.2, S * dm.1)
  else
    let e := u - n
    let fl := Coordinates.read x.2.1.1 e
    let sl := Coordinates.read x.2.1.2 e
    let cp := Coordinates.read x.2.2.2 e
    (D * (fl + sl) + S * cp.2, S * cp.1)

def splitInit (x : SplitInitIn) : List Parts :=
  (List.range (x.1.1 + x.1.2.1)).map (splitInitEntry x)

abbrev SplitFoldCtx := (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List Parts
-- ((D, S), edges, (flows, slacks), cap)

def splitFoldStep (ctx : SplitFoldCtx) (res : List Parts) (e : ℕ) : List Parts :=
  let D := ctx.1.1
  let S := ctx.1.2
  let ed := Coordinates.read ctx.2.1 e
  let fl := Coordinates.read ctx.2.2.1.1 e
  let sl := Coordinates.read ctx.2.2.1.2 e
  let cp := Coordinates.read ctx.2.2.2 e
  let rt := Coordinates.read res ed.1
  let res1 := res.set ed.1 (rt.1, rt.2 + D * fl)
  let rh := Coordinates.read res1 ed.2.1
  res1.set ed.2.1 (rh.1 + S * cp.1, rh.2 + D * sl + S * cp.2)

def buildSplitRes (n m D S : ℕ) (edges : List (ℕ × ℕ × ℕ)) (flows slacks : List ℕ)
    (demand cap : List Parts) : List Parts :=
  let init := splitInit ((n, m, D, S), (flows, slacks), (demand, cap))
  (List.range edges.length).foldl (splitFoldStep ((D, S), edges, (flows, slacks), cap)) init

abbrev LoadInitIn := (ℕ × ℕ) × List ℕ
-- ((J, D), loads)

def loadInitEntry (x : LoadInitIn) (l : ℕ) : Parts := (x.1.2 * Coordinates.read x.2 l, 0)

def loadInit (x : LoadInitIn) : List Parts := (List.range x.1.1).map (loadInitEntry x)

abbrev LoadFoldCtx := List (ℕ × ℕ × ℕ) × List ℕ × List Parts
-- (edges, flows, coeff)

def loadFoldStep (ctx : LoadFoldCtx) (lres : List Parts) (e : ℕ) : List Parts :=
  let g := (Coordinates.read ctx.1 e).2.2
  let fl := Coordinates.read ctx.2.1 e
  let cf := Coordinates.read ctx.2.2 e
  let cur := Coordinates.read lres g
  lres.set g (cur.1 + cf.2 * fl, cur.2 + cf.1 * fl)

def buildLoadRes (J D : ℕ) (edges : List (ℕ × ℕ × ℕ)) (flows loads : List ℕ)
    (coeff : List Parts) : List Parts :=
  let init := loadInit ((J, D), loads)
  (List.range edges.length).foldl (loadFoldStep (edges, flows, coeff)) init

def splitInitWork (x : SplitInitIn) : ℕ := 3 * (x.1.1 + x.1.2.1) + 4
instance : Growth splitInitWork := by unfold splitInitWork; infer_instance

noncomputable def splitInitRegion :
    VerifiedRegion (fun x : SplitInitIn => (x, splitInit x)) :=
  verified_bounded(Algorithm.fillRows (fun x : SplitInitIn => x.1.1 + x.1.2.1) splitInitEntry,
    splitInitWork, fill_cost (fun x : SplitInitIn => x.1.1 + x.1.2.1) splitInitEntry)

def splitFoldWork (x : SplitFoldCtx × List Parts) : ℕ := 4 * x.1.2.1.length + 3
instance : Growth splitFoldWork := by unfold splitFoldWork; infer_instance

noncomputable def splitFoldRegion :
    VerifiedRegion (fun x : SplitFoldCtx × List Parts =>
      (x.1, (List.range x.1.2.1.length).foldl (splitFoldStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : SplitFoldCtx => ctx.2.1.length) splitFoldStep,
    splitFoldWork, foldPlan_cost (fun ctx : SplitFoldCtx => ctx.2.1.length) splitFoldStep)

def loadInitWork (x : LoadInitIn) : ℕ := 3 * x.1.1 + 4
instance : Growth loadInitWork := by unfold loadInitWork; infer_instance

noncomputable def loadInitRegion :
    VerifiedRegion (fun x : LoadInitIn => (x, loadInit x)) :=
  verified_bounded(Algorithm.fillRows (fun x : LoadInitIn => x.1.1) loadInitEntry,
    loadInitWork, fill_cost (fun x : LoadInitIn => x.1.1) loadInitEntry)

def loadFoldWork (x : LoadFoldCtx × List Parts) : ℕ := 4 * x.1.1.length + 3
instance : Growth loadFoldWork := by unfold loadFoldWork; infer_instance

noncomputable def loadFoldRegion :
    VerifiedRegion (fun x : LoadFoldCtx × List Parts =>
      (x.1, (List.range x.1.1.length).foldl (loadFoldStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : LoadFoldCtx => ctx.1.length) loadFoldStep,
    loadFoldWork, foldPlan_cost (fun ctx : LoadFoldCtx => ctx.1.length) loadFoldStep)

/-! ## Step 2: Cut Pass 1 (`cutDeg`, `cutW`, `cutG`) -/

/-- Read-only graph/cut data for Cut Pass 1. -/
abbrev CutRO1 :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ) × List Parts
-- ((n, m, D, nG, hN, hD), edges, (incEnds, incFlat), (flows, slacks),
--  (cutEnds, cutVerts), splitRes)

def segStart (ends : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else Coordinates.read ends (i - 1)

def segLen (ends : List ℕ) (i : ℕ) : ℕ :=
  Coordinates.read ends i - segStart ends i

/-- Safe segment length clamped to `flat.length - segStart ends i`, matching `(Segments.slice (ends, flat) i).length`. -/
def rowLen (ends flat : List ℕ) (i : ℕ) : ℕ :=
  let s := segStart ends i
  let d := Coordinates.read ends i - s
  let r := flat.length - s
  if d ≤ r then d else r

theorem rowLen_le_segLen (ends flat : List ℕ) (i : ℕ) :
    rowLen ends flat i ≤ segLen ends i := by
  unfold rowLen segLen
  dsimp only
  split_ifs <;> omega

abbrev MarkCtx := (ℕ × ℕ × ℕ) × List ℕ × List Parts
-- ((start, len, tag), cutVerts, splitRes)

def markCutStep (ctx : MarkCtx) (st : List ℕ × Parts) (t : ℕ) : List ℕ × Parts :=
  let u := Coordinates.read ctx.2.1 (ctx.1.1 + t)
  let sr := Coordinates.read ctx.2.2 u
  (st.1.set u ctx.1.2.2, (st.2.1 + sr.1, st.2.2 + sr.2))

def markCutWork (x : MarkCtx × (List ℕ × Parts)) : ℕ := 4 * x.1.1.2.1 + 3
instance : Growth markCutWork := by unfold markCutWork; infer_instance

noncomputable def markCutRegion :
    VerifiedRegion (fun x : MarkCtx × (List ℕ × Parts) =>
      (x.1, (List.range x.1.1.2.1).foldl (markCutStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : MarkCtx => ctx.1.2.1) markCutStep,
    markCutWork, foldPlan_cost (fun ctx : MarkCtx => ctx.1.2.1) markCutStep)

/-- Inner vertex scan for Pass 1: count crossing half-edges and accumulate `W` at vertex `u`. -/
abbrev VertCountCtx :=
  (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ
-- ((n, u, tag), edges, (incEnds, incFlat), (flows, slacks), mark)

def vertScanLen (ctx : VertCountCtx) : ℕ :=
  if ctx.1.2.1 < ctx.1.1 then rowLen ctx.2.2.1.1 ctx.2.2.1.2 ctx.1.2.1 else 1

def vertCountStep (ctx : VertCountCtx) (st : ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  let n := ctx.1.1
  let u := ctx.1.2.1
  let tag := ctx.1.2.2
  let edges := ctx.2.1
  let incEnds := ctx.2.2.1.1
  let incFlat := ctx.2.2.1.2
  let flows := ctx.2.2.2.1.1
  let slacks := ctx.2.2.2.1.2
  let mark := ctx.2.2.2.2
  if u < n then
    let e := Coordinates.read incFlat (segStart incEnds u + r)
    let ed := Coordinates.read edges e
    let mOut := Coordinates.read mark (n + e)
    let c1 := if ed.1 = u ∧ mOut ≠ tag then 1 else 0
    let w1 := if ed.1 = u ∧ mOut ≠ tag then Coordinates.read flows e else 0
    let c2 := if ed.2.1 = u ∧ mOut ≠ tag then 1 else 0
    let w2 := if ed.2.1 = u ∧ mOut ≠ tag then Coordinates.read slacks e else 0
    (st.1 + c1 + c2, st.2 + w1 + w2)
  else
    let e := u - n
    let ed := Coordinates.read edges e
    let c1 := if Coordinates.read mark ed.1 ≠ tag then 1 else 0
    let w1 := if Coordinates.read mark ed.1 ≠ tag then Coordinates.read flows e else 0
    let c2 := if Coordinates.read mark ed.2.1 ≠ tag then 1 else 0
    let w2 := if Coordinates.read mark ed.2.1 ≠ tag then Coordinates.read slacks e else 0
    (st.1 + c1 + c2, st.2 + w1 + w2)

private theorem read_le_inputMetric (l : List ℕ) (i : ℕ) :
    Coordinates.read l i ≤ inputMetric l := by
  unfold Coordinates.read
  cases h : l[i]? with
  | none => exact Nat.zero_le _
  | some v =>
    refine le_inputMetric l (n := v) ?_
    change v ∈ l.length :: l.flatMap Code.encode
    exact List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨v, List.mem_of_getElem? h, by change v ∈ [v]; simp⟩)

def vertCountWork (x : VertCountCtx × (ℕ × ℕ)) : ℕ := 4 * vertScanLen x.1 + 3

instance : Growth vertCountWork where
  bound := ⟨8, 1, fun x => by
    have hle : Coordinates.read x.1.2.2.1.1 x.1.1.2.1 ≤ inputMetric x :=
      (read_le_inputMetric _ _).trans
        (Growth.MetricPath.le (u := fun z : VertCountCtx × (ℕ × ℕ) => z.1.2.2.1.1) x)
    have hrl := rowLen_le_segLen x.1.2.2.1.1 x.1.2.2.1.2 x.1.1.2.1
    unfold vertCountWork vertScanLen
    unfold segLen at hrl
    simp only [pow_one]
    split_ifs <;> omega⟩

noncomputable def vertCountFoldRegion :
    VerifiedRegion (fun x : VertCountCtx × (ℕ × ℕ) =>
      (x.1, (List.range (vertScanLen x.1)).foldl (vertCountStep x.1) x.2)) :=
  verified_bounded(foldPlan vertScanLen vertCountStep,
    vertCountWork, foldPlan_cost vertScanLen vertCountStep)

/-- Inner countdown state for scanning all vertices of cut `kk` in Pass 1. -/
abbrev Scan1RO :=
  ℕ × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ × List ℕ
-- (n, edges, inc, (flows, slacks), cutVerts, mark)

abbrev Scan1State := ℕ × (ℕ × ℕ × ℕ × ℕ) × Scan1RO
-- (rem, (pos, tag, deg, W), (n, edges, inc, (flows, slacks), cutVerts, mark))

def scan1Step (x : Scan1State) : Scan1State :=
  let rem := x.1
  let pos := x.2.1.1
  let tag := x.2.1.2.1
  let deg := x.2.1.2.2.1
  let W := x.2.1.2.2.2
  let ro := x.2.2
  let u := Coordinates.read ro.2.2.2.2.1 pos
  let ctx : VertCountCtx := ((ro.1, u, tag), ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.2)
  let out := (List.range (vertScanLen ctx)).foldl (vertCountStep ctx) (deg, W)
  (rem - 1, (pos + 1, tag, out.1, out.2), ro)

noncomputable def scan1StepRegion : VerifiedRegion scan1Step :=
  let s1 := verified_action(fun x : Scan1State =>
    let ro := x.2.2
    let u := Coordinates.read ro.2.2.2.2.1 x.2.1.1
    ((((ro.1, u, x.2.1.2.1), ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.2),
      (x.2.1.2.2.1, x.2.1.2.2.2)),
     (x.1, x.2.1.1, ro.2.2.2.2.1)))
  let s2 := s1.thenDo (vertCountFoldRegion.first (ℕ × ℕ × List ℕ))
  (s2.thenDo (verified_action(fun y : (VertCountCtx × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) =>
    let ctx := y.1.1
    (y.2.1 - 1, (y.2.2.1 + 1, ctx.1.2.2, y.1.2.1, y.1.2.2),
      (ctx.1.1, ctx.2.1, ctx.2.2.1, ctx.2.2.2.1, y.2.2.2, ctx.2.2.2.2))))).congr (fun _ => rfl)

theorem scan1StepRegion_cost (x : Scan1State) :
    let u := Coordinates.read x.2.2.2.2.2.2.1 x.2.1.1
    let len := if u < x.2.2.1 then rowLen x.2.2.2.2.1.1 x.2.2.2.2.1.2 u else 1
    scan1StepRegion.plan.cost x = 4 * len + 5 := by
  change 1 + (4 * _ + 3) + 1 = _
  unfold vertScanLen
  dsimp only
  omega

private theorem vertCountStep_le (M : ℕ) (ctx : VertCountCtx)
    (hfl : SizeOK M ctx.2.2.2.1.1) (hsl : SizeOK M ctx.2.2.2.1.2)
    (st : ℕ × ℕ) (k : ℕ) :
    let out := (List.range k).foldl (vertCountStep ctx) st
    out.1 ≤ st.1 + 2 * k ∧ out.2 ≤ st.2 + 2 * M * k := by
  have hread : ∀ (l : List ℕ), SizeOK M l → ∀ i, Coordinates.read l i ≤ M := by
    intro l hl i
    unfold Coordinates.read
    cases h : l[i]? with
    | none => exact Nat.zero_le M
    | some v =>
      have hv : v < M := (SizeOK.list_iff.mp hl).2 v (List.mem_of_getElem? h)
      simpa using hv.le
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    dsimp only
    rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (vertCountStep ctx) st
    unfold vertCountStep
    dsimp only
    by_cases hu : ctx.1.2.1 < ctx.1.1
    · rw [if_pos hu]
      set e := Coordinates.read ctx.2.2.1.2 (segStart ctx.2.2.1.1 ctx.1.2.1 + k)
      have hf := hread _ hfl e
      have hs := hread _ hsl e
      have hmul : 2 * M * (k + 1) = 2 * M * k + 2 * M := by ring
      dsimp only
      have hc1 : (if (Coordinates.read ctx.2.1 e).1 = ctx.1.2.1 ∧
          Coordinates.read ctx.2.2.2.2 (ctx.1.1 + e) ≠ ctx.1.2.2 then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hc2 : (if (Coordinates.read ctx.2.1 e).2.1 = ctx.1.2.1 ∧
          Coordinates.read ctx.2.2.2.2 (ctx.1.1 + e) ≠ ctx.1.2.2 then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hw1 : (if (Coordinates.read ctx.2.1 e).1 = ctx.1.2.1 ∧
          Coordinates.read ctx.2.2.2.2 (ctx.1.1 + e) ≠ ctx.1.2.2 then
            Coordinates.read ctx.2.2.2.1.1 e else 0) ≤ M := by
        split_ifs <;> omega
      have hw2 : (if (Coordinates.read ctx.2.1 e).2.1 = ctx.1.2.1 ∧
          Coordinates.read ctx.2.2.2.2 (ctx.1.1 + e) ≠ ctx.1.2.2 then
            Coordinates.read ctx.2.2.2.1.2 e else 0) ≤ M := by
        split_ifs <;> omega
      exact ⟨by omega, by omega⟩
    · rw [if_neg hu]
      set e := ctx.1.2.1 - ctx.1.1
      have hf := hread _ hfl e
      have hs := hread _ hsl e
      have hmul : 2 * M * (k + 1) = 2 * M * k + 2 * M := by ring
      dsimp only
      have hc1 : (if Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).1 ≠ ctx.1.2.2
          then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hc2 : (if Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).2.1 ≠ ctx.1.2.2
          then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hw1 : (if Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).1 ≠ ctx.1.2.2
          then Coordinates.read ctx.2.2.2.1.1 e else 0) ≤ M := by split_ifs <;> omega
      have hw2 : (if Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).2.1 ≠ ctx.1.2.2
          then Coordinates.read ctx.2.2.2.1.2 e else 0) ≤ M := by split_ifs <;> omega
      exact ⟨by omega, by omega⟩

/-- `IterationBound` for `scan1StepRegion` countdown. -/
noncomputable def scan1Bound :
    IterationBound (Kernel.call scan1Step scan1StepRegion.plan.cost) where
  cap :=
    { eval := fun m i => m + (2 * m * m + 2) * i + 2 * m
      mono := fun hm hi => Nat.add_le_add
        (Nat.add_le_add hm (Nat.mul_le_mul (by nlinarith) hi)) (by omega)
      covers := fun _ _ => by omega
      small := fun hf hg => by
        letI := hf; letI := hg
        exact Growth.add (f := fun x => _ + (2 * _ * _ + 2) * _) (g := fun x => 2 * _) }
  inv M i x :=
    x.1 < M ∧ x.2.1.1 < M + i ∧ x.2.1.2.1 < M ∧
    x.2.1.2.2.1 < M + 2 * M * i ∧
    x.2.1.2.2.2 < M + 2 * M * M * i ∧
    SizeOK M x.2.2
  start := by
    intro M x hx
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hp, h21b⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨ht, h21c⟩ := SizeOK.pair_iff.mp h21b
    obtain ⟨hd, hW⟩ := SizeOK.pair_iff.mp h21c
    exact ⟨SizeOK.nat_iff.mp h1, by simpa using SizeOK.nat_iff.mp hp, SizeOK.nat_iff.mp ht,
      by simpa using SizeOK.nat_iff.mp hd, by simpa using SizeOK.nat_iff.mp hW, h22⟩
  step := by
    intro M i x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hrem, hpos, htag, hdeg, hW, hro⟩ := hx
    have hM1 : 1 ≤ M := by omega
    have h2 := (SizeOK.pair_iff.mp hro).2
    have h22 := (SizeOK.pair_iff.mp h2).2
    have hinc := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h22).1).1
    have hfs := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h22).2).1
    have hfl := (SizeOK.pair_iff.mp hfs).1
    have hsl := (SizeOK.pair_iff.mp hfs).2
    unfold scan1Step
    dsimp only
    set u := Coordinates.read x.2.2.2.2.2.2.1 x.2.1.1
    set ctx : VertCountCtx := ((x.2.2.1, u, x.2.1.2.1), x.2.2.2.1, x.2.2.2.2.1,
      x.2.2.2.2.2.1, x.2.2.2.2.2.2.2)
    have hlen_le : vertScanLen ctx ≤ M := by
      unfold vertScanLen
      split_ifs
      · have hrl := rowLen_le_segLen x.2.2.2.2.1.1 x.2.2.2.2.1.2 u
        unfold segLen at hrl
        have hr1 : Coordinates.read x.2.2.2.2.1.1 u ≤ M := by
          unfold Coordinates.read
          cases h : x.2.2.2.2.1.1[u]? with
          | none => exact Nat.zero_le M
          | some v => exact ((SizeOK.list_iff.mp hinc).2 v (List.mem_of_getElem? h)).le
        exact hrl.trans (Nat.le_trans (Nat.sub_le _ _) hr1)
      · exact hM1
    obtain ⟨h1, h2'⟩ := vertCountStep_le M ctx hfl hsl (x.2.1.2.2.1, x.2.1.2.2.2)
      (vertScanLen ctx)
    dsimp only at h1 h2'
    refine ⟨by omega, by omega, htag, ?_, ?_, hro⟩
    · have hmul1 : 2 * vertScanLen ctx ≤ 2 * M := by omega
      have hmul2 : 2 * M * (i + 1) = 2 * M * i + 2 * M := by ring
      change (List.foldl (vertCountStep ctx) (x.2.1.2.2.1, x.2.1.2.2.2)
        (List.range (vertScanLen ctx))).1 < M + 2 * M * (i + 1)
      omega
    · have hmul1 : 2 * M * vertScanLen ctx ≤ 2 * M * M := Nat.mul_le_mul_left (2 * M) hlen_le
      have hmul2 : 2 * M * M * (i + 1) = 2 * M * M * i + 2 * M * M := by ring
      change (List.foldl (vertCountStep ctx) (x.2.1.2.2.1, x.2.1.2.2.2)
        (List.range (vertScanLen ctx))).2 < M + 2 * M * M * (i + 1)
      omega
  fits := by
    intro M i x _ hx
    obtain ⟨hrem, hpos, htag, hdeg, hW, hro⟩ := hx
    set C := M + (2 * M * M + 2) * i + 2 * M
    have hMC : M ≤ C := by omega
    have h1 : M + i ≤ C := by
      have : i ≤ (2 * M * M + 2) * i := Nat.le_mul_of_pos_left i (by omega)
      omega
    have h2 : M + 2 * M * i ≤ C := by
      have hM1 : 1 ≤ M := by omega
      have : 2 * M ≤ 2 * M * M + 2 := by nlinarith
      have : 2 * M * i ≤ (2 * M * M + 2) * i := Nat.mul_le_mul_right i this
      omega
    have h3 : M + 2 * M * M * i ≤ C := by
      have : 2 * M * M * i ≤ (2 * M * M + 2) * i :=
        Nat.mul_le_mul_right i (by omega)
      omega
    exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hrem hMC),
      SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hpos h1),
        SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le htag hMC),
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hdeg h2),
            SizeOK.nat_iff.mpr (lt_of_lt_of_le hW h3)⟩⟩⟩, hro.widen hMC⟩⟩

noncomputable def scan1Region :
    VerifiedRegion (Countdown.output (fun x : Scan1State => x.1) (fun _ => 0) scan1Step) :=
  VerifiedRegion.countdown (fun x : Scan1State => x.1) (fun _ => 0) scan1Step scan1StepRegion
    (headRemProbe _) (fun x _ => by unfold scan1Step; rfl) scan1Bound

/-- Outer state for Cut Pass 1: iterate `kk = 0 .. L - 1`. -/
abbrev Pass1State :=
  ℕ × (ℕ × List ℕ × List ℕ × List ℕ × List Parts) × CutRO1
-- (rem, (kk, mark, cutDeg, cutW, cutG), ro)

def pass1Step (x : Pass1State) : Pass1State :=
  let rem := x.1
  let kk := x.2.1.1
  let mark := x.2.1.2.1
  let cutDeg := x.2.1.2.2.1
  let cutW := x.2.1.2.2.2.1
  let cutG := x.2.1.2.2.2.2
  let ro := x.2.2
  let n := ro.1.1
  let D := ro.1.2.2.1
  let nG := ro.1.2.2.2.1
  let hN := ro.1.2.2.2.2.1
  let hD := ro.1.2.2.2.2.2
  let cutEnds := ro.2.2.2.2.1.1
  let cutVerts := ro.2.2.2.2.1.2
  let splitRes := ro.2.2.2.2.2
  let start := segStart cutEnds kk
  let len := rowLen cutEnds cutVerts kk
  let tag := kk + 1
  let mOut := (List.range len).foldl
    (markCutStep ((start, len, tag), cutVerts, splitRes)) (mark, (0, 0))
  let sIn : Scan1State := (len, (start, tag, 0, 0),
    (n, ro.2.1, ro.2.2.1, ro.2.2.2.1, cutVerts, mOut.1))
  let sOut := Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step sIn
  let deg := sOut.2.1.2.2.1
  let W := sOut.2.1.2.2.2
  let g := truncSigned nG (mOut.2.1 * hD, mOut.2.2 * hD) (D * W * hN)
  (rem - 1, (kk + 1, sOut.2.2.2.2.2.2.2, cutDeg.set kk deg, cutW.set kk W, cutG.set kk g), ro)

private abbrev P1Mid :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ × List Parts)

private abbrev P1Mid2 :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × Parts ×
  (List ℕ × List Parts × List ℕ × List ℕ × List Parts)

private theorem scan1_ro_eq (x : Scan1State) :
    (Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step x).2.2 = x.2.2 := by
  have aux : ∀ k (y : Scan1State), (Countdown.run (fun _ => 0) scan1Step k y).2.2 = y.2.2 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp only [Countdown.run, ↓reduceIte]; exact ih (scan1Step y)
  exact aux x.1 x

set_option maxHeartbeats 800000 in
-- routing many read-only arrays without aliasing
noncomputable def pass1StepRegion : VerifiedRegion pass1Step :=
  let s1 := verified_action(fun x : Pass1State =>
    let kk := x.2.1.1
    let ro := x.2.2
    let start := segStart ro.2.2.2.2.1.1 kk
    let len := rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
    ((((start, len, kk + 1), ro.2.2.2.2.1.2, ro.2.2.2.2.2), (x.2.1.2.1, (0, 0))),
     ((x.1, kk, ro.1.1, ro.1.2.1, ro.1.2.2.1, ro.1.2.2.2.1, ro.1.2.2.2.2.1, ro.1.2.2.2.2.2),
       ro.2.1, ro.2.2.1, ro.2.2.2.1,
       (ro.2.2.2.2.1.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2))))
  let s2 := s1.thenDo (markCutRegion.first P1Mid)
  let s3 := s2.thenDo (verified_action(fun y : (MarkCtx × (List ℕ × Parts)) × P1Mid =>
    let mc := y.1.1
    let mOut := y.1.2
    let m1 := y.2
    let sc := m1.1
    ((mc.1.2.1, (mc.1.1, mc.1.2.2, 0, 0),
       (sc.2.2.1, m1.2.1, m1.2.2.1, m1.2.2.2.1, mc.2.1, mOut.1)),
     ((sc.1, sc.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1, sc.2.2.2.2.2.2.2),
       mOut.2,
       (m1.2.2.2.2.1, mc.2.2, m1.2.2.2.2.2.1, m1.2.2.2.2.2.2.1, m1.2.2.2.2.2.2.2)))))
  let s4 := s3.thenDo (scan1Region.first P1Mid2)
  (s4.thenDo (verified_action(fun y : Scan1State × P1Mid2 =>
    let sOut := y.1
    let m2 := y.2
    let sc := m2.1
    let rem := sc.1
    let kk := sc.2.1
    let m := sc.2.2.1
    let D := sc.2.2.2.1
    let nG := sc.2.2.2.2.1
    let hN := sc.2.2.2.2.2.1
    let hD := sc.2.2.2.2.2.2
    let sumRes := m2.2.1
    let deg := sOut.2.1.2.2.1
    let W := sOut.2.1.2.2.2
    let g := truncSigned nG (sumRes.1 * hD, sumRes.2 * hD) (D * W * hN)
    let ro := ((sOut.2.2.1, m, D, nG, hN, hD),
      sOut.2.2.2.1, sOut.2.2.2.2.1, sOut.2.2.2.2.2.1,
      (m2.2.2.1, sOut.2.2.2.2.2.2.1), m2.2.2.2.1)
    (rem - 1,
      (kk + 1, sOut.2.2.2.2.2.2.2, m2.2.2.2.2.1.set kk deg,
        m2.2.2.2.2.2.1.set kk W, m2.2.2.2.2.2.2.set kk g), ro)))).congr (by
    intro x
    unfold pass1Step
    dsimp only
    rw [scan1_ro_eq])

private theorem mem_set_or {A : Type} (l : List A) (i : ℕ) (v a : A) (h : a ∈ l.set i v) :
    a ∈ l ∨ a = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hkl : k < l.length := by simpa using hk
  by_cases hik : i = k
  · right; subst hik; simp [List.getElem_set_self hk]
  · left; rw [List.getElem_set_ne hik]; exact List.getElem_mem hkl

private theorem sizeOK_list_parts_elem {M : ℕ} {l : List Parts} (hl : SizeOK M l)
    {p : Parts} (hp : p ∈ l) : p.1 < M ∧ p.2 < M := by
  have hl' : SizeOK M (MachineKit.Control.rows l) := ⟨hl.fits, hl.bounded⟩
  have hraw := (SizeOK.pair_iff.mp hl').2
  have hmem : ∀ a ∈ (MachineKit.Control.rows l).2, a < M := (SizeOK.list_iff.mp hraw).2
  have h1 : p.1 ∈ (MachineKit.Control.rows l).2 := by
    unfold MachineKit.Control.rows
    refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
    change p.1 ∈ [p.1, p.2]; simp
  have h2 : p.2 ∈ (MachineKit.Control.rows l).2 := by
    unfold MachineKit.Control.rows
    refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
    change p.2 ∈ [p.1, p.2]; simp
  exact ⟨hmem _ h1, hmem _ h2⟩

private theorem sizeOK_list_parts_mk {M : ℕ} {l : List Parts}
    (hlen : l.length < M) (h2len : 2 * l.length < M)
    (helem : ∀ p ∈ l, p.1 < M ∧ p.2 < M) : SizeOK M l := by
  have hraw : SizeOK M (MachineKit.Control.rows l) := by
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hlen, SizeOK.list_iff.mpr ⟨?_, ?_⟩⟩
    · have hpl : (MachineKit.Control.rows l).2.length = 2 * l.length := by
        unfold MachineKit.Control.rows
        rw [List.length_flatMap]
        have h2 : ∀ p : Parts, (MachineKit.Control.words p).length = 2 := fun _ => rfl
        simp [h2, Nat.mul_comm]
      exact hpl.symm ▸ h2len
    · intro a ha
      obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
      change a ∈ [p.1, p.2] at hap
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
      rcases hap with rfl | rfl
      · exact (helem p hp).1
      · exact (helem p hp).2
  exact ⟨hraw.fits, hraw.bounded⟩

private theorem truncSigned_le (nG : ℕ) (p : Parts) (d : ℕ) :
    (truncSigned nG p d).1 ≤ nG * (p.1 + p.2) ∧
    (truncSigned nG p d).2 ≤ nG * (p.1 + p.2) := by
  unfold truncSigned
  split_ifs with h
  · constructor
    · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left nG (by omega))
    · exact Nat.zero_le _
  · constructor
    · exact Nat.zero_le _
    · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left nG (by omega))

private theorem scan1_output_le (M : ℕ) (x : Scan1State)
    (hx : scan1Bound.inv M 0 x) :
    let out := Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step x
    out.2.1.2.2.1 < M + 2 * M * x.1 ∧
    out.2.1.2.2.2 < M + 2 * M * M * x.1 ∧
    out.2.2 = x.2.2 := by
  have aux : ∀ k (i : ℕ) (y : Scan1State), y.1 = k → scan1Bound.inv M i y →
      let out := Countdown.run (fun _ => 0) scan1Step k y
      out.2.1.2.2.1 < M + 2 * M * (i + k) ∧
      out.2.1.2.2.2 < M + 2 * M * M * (i + k) ∧
      out.2.2 = y.2.2 := by
    intro k
    induction k with
    | zero =>
      intro i y _ hy
      exact ⟨hy.2.2.2.1, hy.2.2.2.2.1, rfl⟩
    | succ k ih =>
      intro i y hk hy
      simp only [Countdown.run, ↓reduceIte]
      have hnext := scan1Bound.step (j := scan1StepRegion.plan.cost y + 1) hy
        (Kernel.call_run scan1Step scan1StepRegion.plan.cost y)
      have hrem : (scan1Step y).1 = k := by
        change y.1 - 1 = k; omega
      have hro : (scan1Step y).2.2 = y.2.2 := rfl
      have hrec := ih (i + 1) (scan1Step y) hrem hnext
      have heq : i + 1 + k = i + (k + 1) := by omega
      rw [heq, hro] at hrec
      exact hrec
  have := aux x.1 0 x rfl hx
  simpa [Countdown.output] using this

/-- `IterationBound` for Pass 1 outer countdown over `kk = 0 .. L - 1`. -/
noncomputable def pass1Bound :
    IterationBound (Kernel.call pass1Step pass1StepRegion.plan.cost) where
  cap := polyCap 8 5
  inv M i x :=
    x.1 < M ∧ x.2.1.1 < M + i ∧
    SizeOK (M + i + 1) x.2.1.2.1 ∧
    x.2.1.2.2.1.length < M ∧ (∀ a ∈ x.2.1.2.2.1, a < 4 * (M + i + 2) ^ 5) ∧
    x.2.1.2.2.2.1.length < M ∧ (∀ a ∈ x.2.1.2.2.2.1, a < 4 * (M + i + 2) ^ 5) ∧
    x.2.1.2.2.2.2.length < M ∧ 2 * x.2.1.2.2.2.2.length < M + i + 8 * (M + i + 2) ^ 5 ∧
    (∀ p ∈ x.2.1.2.2.2.2, p.1 < 4 * (M + i + 2) ^ 5 ∧ p.2 < 4 * (M + i + 2) ^ 5) ∧
    SizeOK M x.2.2
  start := by
    intro M x hx
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨h21, hro⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hkk, h21b⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨hmk, h21c⟩ := SizeOK.pair_iff.mp h21b
    obtain ⟨hd, h21d⟩ := SizeOK.pair_iff.mp h21c
    obtain ⟨hW, hG⟩ := SizeOK.pair_iff.mp h21d
    have hdl := SizeOK.list_iff.mp hd
    have hWl := SizeOK.list_iff.mp hW
    have hGl : SizeOK M (MachineKit.Control.rows x.2.1.2.2.2.2) := ⟨hG.fits, hG.bounded⟩
    have hGlen := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hGl).1
    have hM5 : M ≤ 4 * (M + 0 + 2) ^ 5 := by
      have : M + 0 + 2 ≤ (M + 0 + 2) ^ 5 := Nat.le_self_pow (by decide) _
      omega
    refine ⟨SizeOK.nat_iff.mp h1, by simpa using SizeOK.nat_iff.mp hkk, hmk.widen (by omega),
      hdl.1, fun a ha => lt_of_lt_of_le (hdl.2 a ha) hM5,
      hWl.1, fun a ha => lt_of_lt_of_le (hWl.2 a ha) hM5,
      hGlen, by omega, fun p hp => ?_, hro⟩
    obtain ⟨hp1, hp2⟩ := sizeOK_list_parts_elem hG hp
    exact ⟨lt_of_lt_of_le hp1 hM5, lt_of_lt_of_le hp2 hM5⟩
  step := by
    intro M i x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hrem, hkk, hmk, hdl, hdm, hWl, hWm, hGl, hGl2, hGm, hro⟩ := hx
    have hM1 : 1 ≤ M := by omega
    set ro := x.2.2
    have hsc := (SizeOK.pair_iff.mp hro).1
    have hn_lt : ro.1.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc).1
    have hsc2 := (SizeOK.pair_iff.mp hsc).2
    have hsc22 := (SizeOK.pair_iff.mp hsc2).2
    have hsc222 := (SizeOK.pair_iff.mp hsc22).2
    have hnG_lt : ro.1.2.2.2.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc222).1
    have hhD_lt : ro.1.2.2.2.2.2 < M :=
      SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsc222).2).2
    have har := (SizeOK.pair_iff.mp hro).2
    have hed := (SizeOK.pair_iff.mp har).1
    have har2 := (SizeOK.pair_iff.mp har).2
    have hinc := (SizeOK.pair_iff.mp har2).1
    have har22 := (SizeOK.pair_iff.mp har2).2
    have hfs := (SizeOK.pair_iff.mp har22).1
    have har222 := (SizeOK.pair_iff.mp har22).2
    have hcuts := (SizeOK.pair_iff.mp har222).1
    have hcutEnds := (SizeOK.pair_iff.mp hcuts).1
    have hcutVerts := (SizeOK.pair_iff.mp hcuts).2
    have hsr := (SizeOK.pair_iff.mp har222).2
    set kk := x.2.1.1
    set start := segStart ro.2.2.2.2.1.1 kk
    set len := rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
    have hce_le : ∀ k, Coordinates.read ro.2.2.2.2.1.1 k < M := by
      intro k
      unfold Coordinates.read
      cases h : ro.2.2.2.2.1.1[k]? with
      | none => exact hM1
      | some v => simpa using (SizeOK.list_iff.mp hcutEnds).2 v (List.mem_of_getElem? h)
    have hstart_lt : start < M := by
      unfold start segStart
      split_ifs
      · omega
      · exact hce_le _
    have hlen_lt : len < M := by
      have hrl := rowLen_le_segLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
      unfold segLen at hrl
      have := hce_le kk
      change rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk < M
      omega
    have hmark_fold : ∀ t ≤ len,
        let out := (List.range t).foldl
          (markCutStep ((start, len, kk + 1), ro.2.2.2.2.1.2, ro.2.2.2.2.2))
          (x.2.1.2.1, (0, 0))
        SizeOK (M + (i + 1) + 1) out.1 ∧ out.2.1 ≤ t * M ∧ out.2.2 ≤ t * M := by
      intro t ht
      induction t with
      | zero => exact ⟨hmk.widen (by omega), by simp, by simp⟩
      | succ t ih =>
        obtain ⟨hm', h1', h2'⟩ := ih (Nat.le_of_succ_le ht)
        dsimp only
        rw [List.range_succ (n := t), List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold markCutStep
        dsimp only
        have hml := SizeOK.list_iff.mp hm'
        have hsr_le : ∀ u, (Coordinates.read ro.2.2.2.2.2 u).1 ≤ M ∧
            (Coordinates.read ro.2.2.2.2.2 u).2 ≤ M := by
          intro u
          unfold Coordinates.read
          cases h : ro.2.2.2.2.2[u]? with
          | none => exact ⟨Nat.zero_le M, Nat.zero_le M⟩
          | some p =>
            obtain ⟨hp1, hp2⟩ := sizeOK_list_parts_elem hsr (List.mem_of_getElem? h)
            simpa using ⟨hp1.le, hp2.le⟩
        obtain ⟨hp1, hp2⟩ := hsr_le (Coordinates.read ro.2.2.2.2.1.2 (start + t))
        refine ⟨SizeOK.list_iff.mpr ⟨by rw [List.length_set]; exact hml.1, fun a ha => ?_⟩, ?_, ?_⟩
        · rcases mem_set_or _ _ _ _ ha with hmem | rfl
          · exact hml.2 a hmem
          · omega
        · have hsucc : (t + 1) * M = t * M + M := Nat.succ_mul t M
          show (List.foldl (markCutStep ((start, len, kk + 1), ro.2.2.2.2.1.2, ro.2.2.2.2.2))
            (x.2.1.2.1, (0, 0)) (List.range t)).2.1 +
            (Coordinates.read ro.2.2.2.2.2 (Coordinates.read ro.2.2.2.2.1.2 (start + t))).1 ≤
            (t + 1) * M
          omega
        · have hsucc : (t + 1) * M = t * M + M := Nat.succ_mul t M
          show (List.foldl (markCutStep ((start, len, kk + 1), ro.2.2.2.2.1.2, ro.2.2.2.2.2))
            (x.2.1.2.1, (0, 0)) (List.range t)).2.2 +
            (Coordinates.read ro.2.2.2.2.2 (Coordinates.read ro.2.2.2.2.1.2 (start + t))).2 ≤
            (t + 1) * M
          omega
    obtain ⟨hmOut, hsr1, hsr2⟩ := hmark_fold len le_rfl
    set mOut := (List.range len).foldl
      (markCutStep ((start, len, kk + 1), ro.2.2.2.2.1.2, ro.2.2.2.2.2)) (x.2.1.2.1, (0, 0))
    set M' := M + (i + 1) + 1
    have hMM' : M ≤ M' := by omega
    set sIn : Scan1State := (len, (start, kk + 1, 0, 0),
      (ro.1.1, ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.1.2, mOut.1))
    have hsIn_inv : scan1Bound.inv M' 0 sIn := by
      show sIn.1 < M' ∧ sIn.2.1.1 < M' + 0 ∧ sIn.2.1.2.1 < M' ∧
        sIn.2.1.2.2.1 < M' + 2 * M' * 0 ∧ sIn.2.1.2.2.2 < M' + 2 * M' * M' * 0 ∧
        SizeOK M' sIn.2.2
      refine ⟨lt_of_lt_of_le hlen_lt hMM', by simpa using lt_of_lt_of_le hstart_lt hMM',
        by show kk + 1 < M'; omega, by show 0 < M' + 2 * M' * 0; omega,
        by show 0 < M' + 2 * M' * M' * 0; omega, ?_⟩
      exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hn_lt hMM'),
        SizeOK.pair_iff.mpr ⟨hed.widen hMM', SizeOK.pair_iff.mpr ⟨hinc.widen hMM',
          SizeOK.pair_iff.mpr ⟨hfs.widen hMM',
            SizeOK.pair_iff.mpr ⟨hcutVerts.widen hMM', hmOut⟩⟩⟩⟩⟩
    obtain ⟨hdeg_lt, hW_lt, hsOut_ro⟩ := scan1_output_le M' sIn hsIn_inv
    set sOut := Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step sIn
    set K := M + (i + 1) + 2
    have hM'K : M' ≤ K := by omega
    have hmono : 4 * (M + i + 2) ^ 5 ≤ 4 * K ^ 5 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 5)
    have hdeg_K : sOut.2.1.2.2.1 < 4 * K ^ 5 := by
      have h1 : M' + 2 * M' * len ≤ M' + 2 * M' * M' := by
        have hlm : 2 * M' * len ≤ 2 * M' * M' := Nat.mul_le_mul_left (2 * M') (le_trans hlen_lt.le hMM')
        omega
      have h2 : M' + 2 * M' * M' ≤ 3 * K ^ 5 := by
        have hp2 : M' * M' ≤ K ^ 5 := by
          have hkk2 : M' * M' ≤ K * K := Nat.mul_le_mul hM'K hM'K
          have hsq : K * K = K ^ 2 := by ring
          have hpow : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have hp1 : M' ≤ K ^ 5 := hM'K.trans (Nat.le_self_pow (by decide) K)
        have hmul2 : 2 * (M' * M') = 2 * M' * M' := by ring
        omega
      have hposK : 1 ≤ K ^ 5 := Nat.one_le_pow 5 K (by omega)
      have hdeg' : sOut.2.1.2.2.1 < M' + 2 * M' * len := hdeg_lt
      omega
    have hW_K : sOut.2.1.2.2.2 < 4 * K ^ 5 := by
      have h1 : M' + 2 * M' * M' * len ≤ M' + 2 * M' * M' * M' := by
        have hlm : 2 * M' * M' * len ≤ 2 * M' * M' * M' :=
          Nat.mul_le_mul_left (2 * M' * M') (le_trans hlen_lt.le hMM')
        omega
      have h2 : M' + 2 * M' * M' * M' ≤ 3 * K ^ 5 := by
        have hp3 : M' * M' * M' ≤ K ^ 5 := by
          have hsq : M' * M' ≤ K * K := Nat.mul_le_mul hM'K hM'K
          have hcu : M' * M' * M' ≤ K * K * K := Nat.mul_le_mul hsq hM'K
          have h3eq : K * K * K = K ^ 3 := by ring
          have hpow : K ^ 3 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
          omega
        have hp1 : M' ≤ K ^ 5 := hM'K.trans (Nat.le_self_pow (by decide) K)
        have hmul2 : 2 * (M' * M' * M') = 2 * M' * M' * M' := by ring
        omega
      have hposK : 1 ≤ K ^ 5 := Nat.one_le_pow 5 K (by omega)
      have hW' : sOut.2.1.2.2.2 < M' + 2 * M' * M' * len := hW_lt
      omega
    have hg_K :
        let g := truncSigned ro.1.2.2.2.1 (mOut.2.1 * ro.1.2.2.2.2.2, mOut.2.2 * ro.1.2.2.2.2.2)
          (ro.1.2.2.1 * sOut.2.1.2.2.2 * ro.1.2.2.2.2.1)
        g.1 < 4 * K ^ 5 ∧ g.2 < 4 * K ^ 5 := by
      obtain ⟨hg1, hg2⟩ := truncSigned_le ro.1.2.2.2.1
        (mOut.2.1 * ro.1.2.2.2.2.2, mOut.2.2 * ro.1.2.2.2.2.2)
        (ro.1.2.2.1 * sOut.2.1.2.2.2 * ro.1.2.2.2.2.1)
      have hsum : mOut.2.1 * ro.1.2.2.2.2.2 + mOut.2.2 * ro.1.2.2.2.2.2 ≤ 2 * M ^ 3 := by
        have hlM : len * M ≤ M * M := Nat.mul_le_mul_right M hlen_lt.le
        have h1 : mOut.2.1 * ro.1.2.2.2.2.2 ≤ (M * M) * M :=
          Nat.mul_le_mul (hsr1.trans hlM) hhD_lt.le
        have h2 : mOut.2.2 * ro.1.2.2.2.2.2 ≤ (M * M) * M :=
          Nat.mul_le_mul (hsr2.trans hlM) hhD_lt.le
        have : (M * M) * M = M ^ 3 := by ring
        omega
      have hprod : ro.1.2.2.2.1 * (mOut.2.1 * ro.1.2.2.2.2.2 + mOut.2.2 * ro.1.2.2.2.2.2) ≤
          2 * K ^ 5 := by
        have h1 : ro.1.2.2.2.1 * (mOut.2.1 * ro.1.2.2.2.2.2 + mOut.2.2 * ro.1.2.2.2.2.2) ≤
            M * (2 * M ^ 3) := Nat.mul_le_mul hnG_lt.le hsum
        have h2 : M * (2 * M ^ 3) = 2 * M ^ 4 := by ring
        have h3 : M ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have h4 : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hposK : 1 ≤ K ^ 5 := Nat.one_le_pow 5 K (by omega)
      exact ⟨lt_of_le_of_lt (hg1.trans hprod) (by omega),
        lt_of_le_of_lt (hg2.trans hprod) (by omega)⟩
    unfold pass1Step
    dsimp only
    have hmk_out : sOut.2.2.2.2.2.2.2 = mOut.1 := congrArg (fun z => z.2.2.2.2.2) hsOut_ro
    refine ⟨by omega, by omega, by rw [hmk_out]; exact hmOut,
      by simp [hdl], fun a ha => ?_,
      by simp [hWl], fun a ha => ?_,
      by simp [hGl], ?_, fun p hp => ?_, hro⟩
    · rcases mem_set_or _ _ _ _ ha with hmem | rfl
      · exact lt_of_lt_of_le (hdm a hmem) hmono
      · exact hdeg_K
    · rcases mem_set_or _ _ _ _ ha with hmem | rfl
      · exact lt_of_lt_of_le (hWm a hmem) hmono
      · exact hW_K
    · have hmono8 : 8 * (M + i + 2) ^ 5 ≤ 8 * K ^ 5 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 5)
      simp only [List.length_set]
      omega
    · rcases mem_set_or _ _ _ _ hp with hmem | rfl
      · exact ⟨lt_of_lt_of_le (hGm p hmem).1 hmono, lt_of_lt_of_le (hGm p hmem).2 hmono⟩
      · exact hg_K
  fits := by
    intro M i x _ hx
    obtain ⟨hrem, hkk, hmk, hdl, hdm, hWl, hWm, hGl, hGl2, hGm, hro⟩ := hx
    set C := M + i + 8 * (M + i + 2) ^ 5
    show SizeOK C x
    have hMC : M ≤ C := by omega
    have hMiC : M + i + 1 ≤ C := by
      have : M + i + 2 ≤ (M + i + 2) ^ 5 := Nat.le_self_pow (by decide) _
      omega
    have h4C : 4 * (M + i + 2) ^ 5 ≤ C := by omega
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hrem hMC),
      SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hkk (by omega)),
        SizeOK.pair_iff.mpr ⟨hmk.widen hMiC,
          SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hdl hMC,
              fun a ha => lt_of_lt_of_le (hdm a ha) h4C⟩,
            SizeOK.pair_iff.mpr ⟨SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hWl hMC,
                fun a ha => lt_of_lt_of_le (hWm a ha) h4C⟩,
              sizeOK_list_parts_mk (lt_of_lt_of_le hGl hMC) hGl2
                (fun p hp => ⟨lt_of_lt_of_le (hGm p hp).1 h4C,
                  lt_of_lt_of_le (hGm p hp).2 h4C⟩)⟩⟩⟩⟩, hro.widen hMC⟩⟩

noncomputable def pass1Region :
    VerifiedRegion (Countdown.output (fun x : Pass1State => x.1) (fun _ => 0) pass1Step) :=
  VerifiedRegion.countdown (fun x : Pass1State => x.1) (fun _ => 0) pass1Step pass1StepRegion
    (headRemProbe _) (fun x _ => by unfold pass1Step; rfl) pass1Bound

/-! ## Step 3: Cut Pass 2 (fill flat `raw : List ℕ` of width 4, lift to `List Tagged`) -/

abbrev MarkOnlyCtx := (ℕ × ℕ × ℕ) × List ℕ
-- ((start, len, tag), cutVerts)

def markOnlyStep (ctx : MarkOnlyCtx) (mark : List ℕ) (t : ℕ) : List ℕ :=
  mark.set (Coordinates.read ctx.2 (ctx.1.1 + t)) ctx.1.2.2

def markOnlyWork (x : MarkOnlyCtx × List ℕ) : ℕ := 4 * x.1.1.2.1 + 3
instance : Growth markOnlyWork := by unfold markOnlyWork; infer_instance

noncomputable def markOnlyRegion :
    VerifiedRegion (fun x : MarkOnlyCtx × List ℕ =>
      (x.1, (List.range x.1.1.2.1).foldl (markOnlyStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : MarkOnlyCtx => ctx.1.2.1) markOnlyStep,
    markOnlyWork, foldPlan_cost (fun ctx : MarkOnlyCtx => ctx.1.2.1) markOnlyStep)

abbrev VertFillCtx :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ
-- ((n, m, nG, u, kk, W), edges, (incEnds, incFlat), (flows, slacks), mark)

def vertFillLen (ctx : VertFillCtx) : ℕ :=
  2 * (if ctx.1.2.2.2.1 < ctx.1.1 then rowLen ctx.2.2.1.1 ctx.2.2.1.2 ctx.1.2.2.2.1 else 1)

/-- One half-edge per step (`r / 2` selects edge, `r % 2 = 0` flow / `= 1` slack), writing
directly into a flat `List ℕ` of stride 4 (`[coord, kk, val.1, val.2]`). -/
def vertFillStep (ctx : VertFillCtx) (st : ℕ × List ℕ) (r : ℕ) : ℕ × List ℕ :=
  let n := ctx.1.1
  let m := ctx.1.2.1
  let nG := ctx.1.2.2.1
  let u := ctx.1.2.2.2.1
  let kk := ctx.1.2.2.2.2.1
  let W := ctx.1.2.2.2.2.2
  let tag := kk + 1
  let edges := ctx.2.1
  let incEnds := ctx.2.2.1.1
  let incFlat := ctx.2.2.1.2
  let flows := ctx.2.2.2.1.1
  let slacks := ctx.2.2.2.1.2
  let mark := ctx.2.2.2.2
  let ptr := st.1
  let raw := st.2
  let idx := r / 2
  let isSlack := r % 2
  let e := if u < n then Coordinates.read incFlat (segStart incEnds u + idx) else u - n
  let ed := Coordinates.read edges e
  let crosses :=
    if u < n then
      (if isSlack = 0 then ed.1 = u else ed.2.1 = u) ∧ Coordinates.read mark (n + e) ≠ tag
    else
      if isSlack = 0 then Coordinates.read mark ed.1 ≠ tag else Coordinates.read mark ed.2.1 ≠ tag
  let coord := if isSlack = 0 then e else m + e
  let mag := if isSlack = 0 then Coordinates.read flows e else Coordinates.read slacks e
  let val := if u < n then truncSigned nG (0, mag) W else truncSigned nG (mag, 0) W
  let base := 4 * ptr
  if crosses then
    (ptr + 1, (((raw.set base coord).set (base + 1) kk).set (base + 2) val.1).set (base + 3) val.2)
  else
    (ptr, raw)

def vertFillWork (x : VertFillCtx × (ℕ × List ℕ)) : ℕ := 4 * vertFillLen x.1 + 3

instance : Growth vertFillWork where
  bound := ⟨16, 1, fun x => by
    have hle : Coordinates.read x.1.2.2.1.1 x.1.1.2.2.2.1 ≤ inputMetric x :=
      (read_le_inputMetric _ _).trans
        (Growth.MetricPath.le (u := fun z : VertFillCtx × (ℕ × List ℕ) => z.1.2.2.1.1) x)
    have hrl := rowLen_le_segLen x.1.2.2.1.1 x.1.2.2.1.2 x.1.1.2.2.2.1
    unfold vertFillWork vertFillLen
    unfold segLen at hrl
    simp only [pow_one]
    split_ifs <;> omega⟩

set_option maxHeartbeats 800000 in
-- single conditional 4-word flat write per half-edge
noncomputable def vertFillFoldRegion :
    VerifiedRegion (fun x : VertFillCtx × (ℕ × List ℕ) =>
      (x.1, (List.range (vertFillLen x.1)).foldl (vertFillStep x.1) x.2)) :=
  verified_bounded(foldPlan vertFillLen vertFillStep,
    vertFillWork, foldPlan_cost vertFillLen vertFillStep)

abbrev Scan2RO :=
  (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × List ℕ × List ℕ
-- ((n, m, nG), edges, inc, (flows, slacks), cutVerts, mark)

abbrev Scan2State := ℕ × (ℕ × ℕ × ℕ × ℕ × List ℕ) × Scan2RO
-- (rem, (pos, kk, W, ptr, raw), ro)

def scan2Step (x : Scan2State) : Scan2State :=
  let rem := x.1
  let pos := x.2.1.1
  let kk := x.2.1.2.1
  let W := x.2.1.2.2.1
  let ptr := x.2.1.2.2.2.1
  let raw := x.2.1.2.2.2.2
  let ro := x.2.2
  let u := Coordinates.read ro.2.2.2.2.1 pos
  let ctx : VertFillCtx := ((ro.1.1, ro.1.2.1, ro.1.2.2, u, kk, W),
    ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.2)
  let out := (List.range (vertFillLen ctx)).foldl (vertFillStep ctx) (ptr, raw)
  (rem - 1, (pos + 1, kk, W, out.1, out.2), ro)

set_option maxHeartbeats 800000 in
-- routing arrays around vertFillFoldRegion
noncomputable def scan2StepRegion : VerifiedRegion scan2Step :=
  let s1 := verified_action(fun x : Scan2State =>
    let ro := x.2.2
    let u := Coordinates.read ro.2.2.2.2.1 x.2.1.1
    ((((ro.1.1, ro.1.2.1, ro.1.2.2, u, x.2.1.2.1, x.2.1.2.2.1),
       ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.2),
      (x.2.1.2.2.2.1, x.2.1.2.2.2.2)),
     (x.1, x.2.1.1, ro.2.2.2.2.1)))
  let s2 := s1.thenDo (vertFillFoldRegion.first (ℕ × ℕ × List ℕ))
  (s2.thenDo (verified_action(fun y :
      (VertFillCtx × (ℕ × List ℕ)) × (ℕ × ℕ × List ℕ) =>
    let ctx := y.1.1
    (y.2.1 - 1, (y.2.2.1 + 1, ctx.1.2.2.2.2.1, ctx.1.2.2.2.2.2, y.1.2.1, y.1.2.2),
      ((ctx.1.1, ctx.1.2.1, ctx.1.2.2.1), ctx.2.1, ctx.2.2.1, ctx.2.2.2.1,
        y.2.2.2, ctx.2.2.2.2))))).congr (fun _ => rfl)

theorem scan2StepRegion_cost (x : Scan2State) :
    let u := Coordinates.read x.2.2.2.2.2.2.1 x.2.1.1
    let len := if u < x.2.2.1.1 then rowLen x.2.2.2.2.1.1 x.2.2.2.2.1.2 u else 1
    scan2StepRegion.plan.cost x = 8 * len + 5 := by
  change 1 + (4 * _ + 3) + 1 = _
  unfold vertFillLen
  dsimp only
  omega

private theorem vertFillStep_bounds (M B : ℕ) (ctx : VertFillCtx) (hM : 1 ≤ M)
    (hB : 2 * M * M + 1 ≤ B)
    (hm : ctx.1.2.1 < M) (hnG : ctx.1.2.2.1 < M) (hu : ctx.1.2.2.2.1 < M)
    (hkk : ctx.1.2.2.2.2.1 < B)
    (hinc : SizeOK M ctx.2.2.1.2) (hfl : SizeOK M ctx.2.2.2.1.1) (hsl : SizeOK M ctx.2.2.2.1.2)
    (st : ℕ × List ℕ) (hraw : ∀ a ∈ st.2, a < B) (k : ℕ) :
    let out := (List.range k).foldl (vertFillStep ctx) st
    out.1 ≤ st.1 + k ∧ out.2.length = st.2.length ∧ ∀ a ∈ out.2, a < B := by
  have hread : ∀ (l : List ℕ), SizeOK M l → ∀ i, Coordinates.read l i < M := by
    intro l hl i
    unfold Coordinates.read
    cases h : l[i]? with
    | none => exact hM
    | some v => simpa using (SizeOK.list_iff.mp hl).2 v (List.mem_of_getElem? h)
  have h2M : 2 * M < B := by nlinarith
  have hM2 : M * M < B := by nlinarith
  induction k with
  | zero => exact ⟨by simp, rfl, hraw⟩
  | succ k ih =>
    obtain ⟨hptr, hlen, hmem⟩ := ih
    dsimp only
    rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (vertFillStep ctx) st
    unfold vertFillStep
    dsimp only
    set e := if ctx.1.2.2.2.1 < ctx.1.1 then
      Coordinates.read ctx.2.2.1.2 (segStart ctx.2.2.1.1 ctx.1.2.2.2.1 + k / 2)
      else ctx.1.2.2.2.1 - ctx.1.1
    set coord := if k % 2 = 0 then e else ctx.1.2.1 + e
    set mag := if k % 2 = 0 then Coordinates.read ctx.2.2.2.1.1 e
      else Coordinates.read ctx.2.2.2.1.2 e
    set val := if ctx.1.2.2.2.1 < ctx.1.1 then truncSigned ctx.1.2.2.1 (0, mag) ctx.1.2.2.2.2.2
      else truncSigned ctx.1.2.2.1 (mag, 0) ctx.1.2.2.2.2.2
    have he : e < M := by
      unfold e
      split_ifs
      · exact hread _ hinc _
      · omega
    have hcoord : coord < B := by
      unfold coord
      split_ifs <;> omega
    have hmag : mag < M := by
      unfold mag
      split_ifs
      · exact hread _ hfl e
      · exact hread _ hsl e
    have hprod : ctx.1.2.2.1 * mag < B :=
      lt_trans (Nat.mul_lt_mul_of_lt_of_lt hnG hmag) hM2
    have hval : val.1 < B ∧ val.2 < B := by
      unfold val
      split_ifs
      · obtain ⟨h1, h2⟩ := truncSigned_le ctx.1.2.2.1 (0, mag) ctx.1.2.2.2.2.2
        simp only [Nat.zero_add] at h1 h2
        exact ⟨lt_of_le_of_lt h1 hprod, lt_of_le_of_lt h2 hprod⟩
      · obtain ⟨h1, h2⟩ := truncSigned_le ctx.1.2.2.1 (mag, 0) ctx.1.2.2.2.2.2
        simp only [Nat.add_zero] at h1 h2
        exact ⟨lt_of_le_of_lt h1 hprod, lt_of_le_of_lt h2 hprod⟩
    by_cases hc :
        (if ctx.1.2.2.2.1 < ctx.1.1 then
          (if k % 2 = 0 then (Coordinates.read ctx.2.1 e).1 = ctx.1.2.2.2.1
            else (Coordinates.read ctx.2.1 e).2.1 = ctx.1.2.2.2.1) ∧
          Coordinates.read ctx.2.2.2.2 (ctx.1.1 + e) ≠ ctx.1.2.2.2.2.1 + 1
        else
          if k % 2 = 0 then Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).1 ≠
              ctx.1.2.2.2.2.1 + 1
          else Coordinates.read ctx.2.2.2.2 (Coordinates.read ctx.2.1 e).2.1 ≠
              ctx.1.2.2.2.2.1 + 1)
    · rw [if_pos hc]
      refine ⟨by omega, by simp [hlen], fun a ha => ?_⟩
      rcases mem_set_or _ _ _ _ ha with ha3 | rfl
      · rcases mem_set_or _ _ _ _ ha3 with ha2 | rfl
        · rcases mem_set_or _ _ _ _ ha2 with ha1 | rfl
          · rcases mem_set_or _ _ _ _ ha1 with ha0 | rfl
            · exact hmem a ha0
            · exact hcoord
          · exact hkk
        · exact hval.1
      · exact hval.2
    · rw [if_neg hc]
      exact ⟨by omega, hlen, hmem⟩

/-- `IterationBound` for Pass 2 inner vertex scan countdown. -/
noncomputable def scan2Bound :
    IterationBound (Kernel.call scan2Step scan2StepRegion.plan.cost) where
  cap := polyCap 8 3
  inv M i x :=
    x.1 < M ∧ x.2.1.1 < M + i ∧ x.2.1.2.1 < M ∧ x.2.1.2.2.1 < M ∧
    x.2.1.2.2.2.1 < M + 2 * M * i ∧
    x.2.1.2.2.2.2.length < M ∧
    (∀ a ∈ x.2.1.2.2.2.2, a < 2 * M * M + 1) ∧
    SizeOK M x.2.2
  start := by
    intro M x hx
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨h21, hro⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hp, h21b⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨hkk, h21c⟩ := SizeOK.pair_iff.mp h21b
    obtain ⟨hW, h21d⟩ := SizeOK.pair_iff.mp h21c
    obtain ⟨hptr, hraw⟩ := SizeOK.pair_iff.mp h21d
    have hrl := SizeOK.list_iff.mp hraw
    have hM1 : 1 ≤ M := by have := SizeOK.nat_iff.mp h1; omega
    have hMM : M ≤ 2 * M * M + 1 := by nlinarith
    exact ⟨SizeOK.nat_iff.mp h1, by simpa using SizeOK.nat_iff.mp hp,
      SizeOK.nat_iff.mp hkk, SizeOK.nat_iff.mp hW,
      by simpa using SizeOK.nat_iff.mp hptr, hrl.1,
      fun a ha => lt_of_lt_of_le (hrl.2 a ha) hMM, hro⟩
  step := by
    intro M i x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hrem, hpos, hkk, hW, hptr, hrlen, hrmem, hro⟩ := hx
    have hM1 : 1 ≤ M := by omega
    set ro := x.2.2
    have hsc := (SizeOK.pair_iff.mp hro).1
    have hsc2 := (SizeOK.pair_iff.mp hsc).2
    have hm_lt : ro.1.2.1 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc2).1
    have hnG_lt : ro.1.2.2 < M := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hsc2).2
    have har := (SizeOK.pair_iff.mp hro).2
    have har2 := (SizeOK.pair_iff.mp har).2
    have hinc := (SizeOK.pair_iff.mp har2).1
    have hincE := (SizeOK.pair_iff.mp hinc).1
    have hincF := (SizeOK.pair_iff.mp hinc).2
    have har22 := (SizeOK.pair_iff.mp har2).2
    have hfs := (SizeOK.pair_iff.mp har22).1
    have hfl := (SizeOK.pair_iff.mp hfs).1
    have hsl := (SizeOK.pair_iff.mp hfs).2
    have hcv := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp har22).2).1
    set u := Coordinates.read ro.2.2.2.2.1 x.2.1.1
    have hu_lt : u < M := by
      unfold u Coordinates.read
      cases h : ro.2.2.2.2.1[x.2.1.1]? with
      | none => exact hM1
      | some v => simpa using (SizeOK.list_iff.mp hcv).2 v (List.mem_of_getElem? h)
    set ctx : VertFillCtx := ((ro.1.1, ro.1.2.1, ro.1.2.2, u, x.2.1.2.1, x.2.1.2.2.1),
      ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.2)
    have hlen_le : vertFillLen ctx ≤ 2 * M := by
      unfold vertFillLen
      split_ifs
      · have hrl := rowLen_le_segLen ro.2.2.1.1 ro.2.2.1.2 u
        unfold segLen at hrl
        have hr1 : Coordinates.read ro.2.2.1.1 u ≤ M := by
          unfold Coordinates.read
          cases h : ro.2.2.1.1[u]? with
          | none => exact Nat.zero_le M
          | some v => exact ((SizeOK.list_iff.mp hincE).2 v (List.mem_of_getElem? h)).le
        have hsub : rowLen ro.2.2.1.1 ro.2.2.1.2 u ≤ M :=
          hrl.trans (Nat.le_trans (Nat.sub_le _ _) hr1)
        exact Nat.mul_le_mul_left 2 hsub
      · omega
    have hkk_B : x.2.1.2.1 < 2 * M * M + 1 := by nlinarith
    obtain ⟨hptr', hlen', hmem'⟩ := vertFillStep_bounds M (2 * M * M + 1) ctx hM1 le_rfl
      hm_lt hnG_lt hu_lt hkk_B hincF hfl hsl (x.2.1.2.2.2.1, x.2.1.2.2.2.2) hrmem
      (vertFillLen ctx)
    dsimp only at hptr' hlen' hmem'
    unfold scan2Step
    dsimp only
    refine ⟨by omega, by omega, hkk, hW, ?_, by rw [hlen']; exact hrlen, hmem', hro⟩
    have hmul : 2 * M * (i + 1) = 2 * M * i + 2 * M := by ring
    change (List.foldl (vertFillStep ctx) (x.2.1.2.2.2.1, x.2.1.2.2.2.2)
      (List.range (vertFillLen ctx))).1 < M + 2 * M * (i + 1)
    omega
  fits := by
    intro M i x _ hx
    obtain ⟨hrem, hpos, hkk, hW, hptr, hrlen, hrmem, hro⟩ := hx
    set C := M + i + 8 * (M + i + 2) ^ 3
    show SizeOK C x
    have hMC : M ≤ C := by omega
    have hptr_C : M + 2 * M * i ≤ C := by
      have hsq : M * i ≤ (M + i + 2) ^ 2 := by nlinarith
      have hcu : (M + i + 2) ^ 2 ≤ (M + i + 2) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h2 : 2 * M * i ≤ 2 * (M + i + 2) ^ 3 := by nlinarith
      omega
    have hB_C : 2 * M * M + 1 ≤ C := by
      have hsq : M * M ≤ (M + i + 2) ^ 2 := by nlinarith
      have hcu : (M + i + 2) ^ 2 ≤ (M + i + 2) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h2 : 2 * M * M ≤ 2 * (M + i + 2) ^ 3 := by nlinarith
      have hpos : 1 ≤ (M + i + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hrem hMC),
      SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hpos (by omega)),
        SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hkk hMC),
          SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hW hMC),
            SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hptr hptr_C),
              SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hrlen hMC,
                fun a ha => lt_of_lt_of_le (hrmem a ha) hB_C⟩⟩⟩⟩⟩, hro.widen hMC⟩⟩

noncomputable def scan2Region :
    VerifiedRegion (Countdown.output (fun x : Scan2State => x.1) (fun _ => 0) scan2Step) :=
  VerifiedRegion.countdown (fun x : Scan2State => x.1) (fun _ => 0) scan2Step scan2StepRegion
    (headRemProbe _) (fun x _ => by unfold scan2Step; rfl) scan2Bound

private theorem scan2_output_bounds (M : ℕ) (x : Scan2State) (hx : scan2Bound.inv M 0 x) :
    let out := Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step x
    out.2.1.2.2.2.1 < M + 2 * M * x.1 ∧
    out.2.1.2.2.2.2.length = x.2.1.2.2.2.2.length ∧
    (∀ a ∈ out.2.1.2.2.2.2, a < 2 * M * M + 1) ∧
    out.2.2 = x.2.2 := by
  have aux : ∀ k (i : ℕ) (y : Scan2State), y.1 = k → scan2Bound.inv M i y →
      let out := Countdown.run (fun _ => 0) scan2Step k y
      out.2.1.2.2.2.1 < M + 2 * M * (i + k) ∧
      out.2.1.2.2.2.2.length = y.2.1.2.2.2.2.length ∧
      (∀ a ∈ out.2.1.2.2.2.2, a < 2 * M * M + 1) ∧
      out.2.2 = y.2.2 := by
    intro k
    induction k with
    | zero =>
      intro i y _ hy
      exact ⟨hy.2.2.2.2.1, rfl, hy.2.2.2.2.2.2.1, rfl⟩
    | succ k ih =>
      intro i y hk hy
      simp only [Countdown.run, ↓reduceIte]
      have hnext := scan2Bound.step (j := scan2StepRegion.plan.cost y + 1) hy
        (Kernel.call_run scan2Step scan2StepRegion.plan.cost y)
      have hrem : (scan2Step y).1 = k := by change y.1 - 1 = k; omega
      have hro : (scan2Step y).2.2 = y.2.2 := rfl
      have hlen_step : (scan2Step y).2.1.2.2.2.2.length = y.2.1.2.2.2.2.length := by
        unfold scan2Step
        dsimp only
        have hlen_aux : ∀ t (st : ℕ × List ℕ) (ctx : VertFillCtx),
            ((List.range t).foldl (vertFillStep ctx) st).2.length = st.2.length := by
          intro t
          induction t with
          | zero => intro st ctx; rfl
          | succ t iht =>
            intro st ctx
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            set cur := (List.range t).foldl (vertFillStep ctx) st
            have hcur : cur.2.length = st.2.length := iht st ctx
            unfold vertFillStep
            dsimp only
            split_ifs <;> simp only [List.length_set, hcur]
        exact hlen_aux _ _ _
      have hrec := ih (i + 1) (scan2Step y) hrem hnext
      have heq : i + 1 + k = i + (k + 1) := by omega
      rw [heq, hro, hlen_step] at hrec
      exact hrec
  have := aux x.1 0 x rfl hx
  simpa [Countdown.output] using this

/-- Read-only data for Cut Pass 2. -/
abbrev CutRO2 :=
  (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ) × (List ℕ × List ℕ)
-- ((n, m, nG), edges, inc, (flows, slacks), (cutEnds, cutVerts), (cutRawStarts, cutW))

abbrev Pass2State := ℕ × (ℕ × List ℕ × List ℕ) × CutRO2
-- (rem, (kk, mark, raw), ro)

def pass2Step (x : Pass2State) : Pass2State :=
  let rem := x.1
  let kk := x.2.1.1
  let mark := x.2.1.2.1
  let raw := x.2.1.2.2
  let ro := x.2.2
  let cutEnds := ro.2.2.2.2.1.1
  let cutVerts := ro.2.2.2.2.1.2
  let starts := ro.2.2.2.2.2.1
  let cutW := ro.2.2.2.2.2.2
  let start := segStart cutEnds kk
  let len := rowLen cutEnds cutVerts kk
  let tag := kk + 1
  let mark1 := (List.range len).foldl (markOnlyStep ((start, len, tag), cutVerts)) mark
  let ptr0 := Coordinates.read starts kk
  let W := Coordinates.read cutW kk
  let sIn : Scan2State := (len, (start, kk, W, ptr0, raw),
    (ro.1, ro.2.1, ro.2.2.1, ro.2.2.2.1, cutVerts, mark1))
  let sOut := Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step sIn
  (rem - 1, (kk + 1, sOut.2.2.2.2.2.2.2, sOut.2.1.2.2.2.2), ro)

private abbrev P2Mid1 :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ)

private abbrev P2Mid2 := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private theorem scan2_ro_eq (x : Scan2State) :
    (Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step x).2.2 = x.2.2 := by
  have aux : ∀ k (y : Scan2State), (Countdown.run (fun _ => 0) scan2Step k y).2.2 = y.2.2 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp only [Countdown.run, ↓reduceIte]; exact ih (scan2Step y)
  exact aux x.1 x

set_option maxHeartbeats 800000 in
-- routing arrays cleanly without aliasing
noncomputable def pass2StepRegion : VerifiedRegion pass2Step :=
  let s1 := verified_action(fun x : Pass2State =>
    let kk := x.2.1.1
    let ro := x.2.2
    let start := segStart ro.2.2.2.2.1.1 kk
    let len := rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
    ((((start, len, kk + 1), ro.2.2.2.2.1.2), x.2.1.2.1),
     ((x.1, kk, ro.1.1, ro.1.2.1, ro.1.2.2), ro.2.1, ro.2.2.1, ro.2.2.2.1,
       (ro.2.2.2.2.1.1, ro.2.2.2.2.2.1, ro.2.2.2.2.2.2, x.2.1.2.2))))
  let s2 := s1.thenDo (markOnlyRegion.first P2Mid1)
  let s3 := s2.thenDo (verified_action(fun y : (MarkOnlyCtx × List ℕ) × P2Mid1 =>
    let mc := y.1.1
    let mark1 := y.1.2
    let m1 := y.2
    let sc := m1.1
    let kk := sc.2.1
    let ptr0 := Coordinates.read m1.2.2.2.2.2.1 kk
    let W := Coordinates.read m1.2.2.2.2.2.2.1 kk
    ((mc.1.2.1, (mc.1.1, kk, W, ptr0, m1.2.2.2.2.2.2.2),
       ((sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2), m1.2.1, m1.2.2.1, m1.2.2.2.1,
         mc.2, mark1)),
     ((sc.1, kk), (m1.2.2.2.2.1, m1.2.2.2.2.2.1, m1.2.2.2.2.2.2.1)))))
  let s4 := s3.thenDo (scan2Region.first P2Mid2)
  (s4.thenDo (verified_action(fun y : Scan2State × P2Mid2 =>
    let sOut := y.1
    let m2 := y.2
    let ro := (sOut.2.2.1, sOut.2.2.2.1, sOut.2.2.2.2.1, sOut.2.2.2.2.2.1,
      (m2.2.1, sOut.2.2.2.2.2.2.1), (m2.2.2.1, m2.2.2.2))
    (m2.1.1 - 1, (m2.1.2 + 1, sOut.2.2.2.2.2.2.2, sOut.2.1.2.2.2.2), ro)))).congr (by
    intro x
    unfold pass2Step
    dsimp only
    rw [scan2_ro_eq])

/-- `IterationBound` for Pass 2 outer countdown over `kk = 0 .. L - 1`. -/
noncomputable def pass2Bound :
    IterationBound (Kernel.call pass2Step pass2StepRegion.plan.cost) where
  cap := polyCap 8 3
  inv M i x :=
    x.1 < M ∧ x.2.1.1 < M + i ∧
    SizeOK (M + i + 1) x.2.1.2.1 ∧
    x.2.1.2.2.length < M ∧
    (∀ a ∈ x.2.1.2.2, a < 2 * (M + i + 1) ^ 2 + 1) ∧
    SizeOK M x.2.2
  start := by
    intro M x hx
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hx
    obtain ⟨h21, hro⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hkk, h21b⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨hmk, hraw⟩ := SizeOK.pair_iff.mp h21b
    have hrl := SizeOK.list_iff.mp hraw
    have hM2 : M ≤ 2 * (M + 0 + 1) ^ 2 + 1 := by nlinarith
    exact ⟨SizeOK.nat_iff.mp h1, by simpa using SizeOK.nat_iff.mp hkk, hmk.widen (by omega),
      hrl.1, fun a ha => lt_of_lt_of_le (hrl.2 a ha) hM2, hro⟩
  step := by
    intro M i x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨hrem, hkk, hmk, hrlen, hrmem, hro⟩ := hx
    have hM1 : 1 ≤ M := by omega
    set ro := x.2.2
    have hsc := (SizeOK.pair_iff.mp hro).1
    have har := (SizeOK.pair_iff.mp hro).2
    have hed := (SizeOK.pair_iff.mp har).1
    have har2 := (SizeOK.pair_iff.mp har).2
    have hinc := (SizeOK.pair_iff.mp har2).1
    have har22 := (SizeOK.pair_iff.mp har2).2
    have hfs := (SizeOK.pair_iff.mp har22).1
    have har222 := (SizeOK.pair_iff.mp har22).2
    have hcuts := (SizeOK.pair_iff.mp har222).1
    have hcutEnds := (SizeOK.pair_iff.mp hcuts).1
    have hcutVerts := (SizeOK.pair_iff.mp hcuts).2
    have hsw := (SizeOK.pair_iff.mp har222).2
    have hstarts := (SizeOK.pair_iff.mp hsw).1
    have hcutW := (SizeOK.pair_iff.mp hsw).2
    set kk := x.2.1.1
    set start := segStart ro.2.2.2.2.1.1 kk
    set len := rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
    have hread_lt : ∀ (l : List ℕ), SizeOK M l → ∀ k, Coordinates.read l k < M := by
      intro l hl k
      unfold Coordinates.read
      cases h : l[k]? with
      | none => exact hM1
      | some v => simpa using (SizeOK.list_iff.mp hl).2 v (List.mem_of_getElem? h)
    have hstart_lt : start < M := by
      unfold start segStart; split_ifs; exact hM1; exact hread_lt _ hcutEnds _
    have hlen_lt : len < M := by
      have hrl := rowLen_le_segLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk
      unfold segLen at hrl
      have hce : Coordinates.read ro.2.2.2.2.1.1 kk < M := hread_lt _ hcutEnds kk
      change rowLen ro.2.2.2.2.1.1 ro.2.2.2.2.1.2 kk < M
      omega
    have hptr0_lt : Coordinates.read ro.2.2.2.2.2.1 kk < M := hread_lt _ hstarts kk
    have hW_lt : Coordinates.read ro.2.2.2.2.2.2 kk < M := hread_lt _ hcutW kk
    have hmark_fold : ∀ t, SizeOK (M + (i + 1) + 1)
        ((List.range t).foldl (markOnlyStep ((start, len, kk + 1), ro.2.2.2.2.1.2)) x.2.1.2.1) := by
      intro t
      induction t with
      | zero => exact hmk.widen (by omega)
      | succ t ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        unfold markOnlyStep
        have hml := SizeOK.list_iff.mp ih
        refine SizeOK.list_iff.mpr ⟨by rw [List.length_set]; exact hml.1, fun a ha => ?_⟩
        rcases mem_set_or _ _ _ _ ha with h1 | rfl
        · exact hml.2 a h1
        · change kk + 1 < M + (i + 1) + 1; omega
    set mark1 := (List.range len).foldl
      (markOnlyStep ((start, len, kk + 1), ro.2.2.2.2.1.2)) x.2.1.2.1
    have hm1 := hmark_fold len
    set M' := M + (i + 1) + 1
    have hMM' : M ≤ M' := by omega
    set sIn : Scan2State := (len, (start, kk, Coordinates.read ro.2.2.2.2.2.2 kk,
      Coordinates.read ro.2.2.2.2.2.1 kk, x.2.1.2.2),
      (ro.1, ro.2.1, ro.2.2.1, ro.2.2.2.1, ro.2.2.2.2.1.2, mark1))
    have hB_mono : 2 * (M + i + 1) ^ 2 + 1 ≤ 2 * M' * M' + 1 := by
      have hsq : (M + i + 1) ^ 2 ≤ M' * M' := by
        have h1 : M + i + 1 ≤ M' := by omega
        have h2 : (M + i + 1) ^ 2 = (M + i + 1) * (M + i + 1) := by ring
        rw [h2]
        exact Nat.mul_le_mul h1 h1
      have h2 : 2 * (M + i + 1) ^ 2 ≤ 2 * (M' * M') := Nat.mul_le_mul_left 2 hsq
      have hassoc : 2 * (M' * M') = 2 * M' * M' := by ring
      omega
    have hsIn_inv : scan2Bound.inv M' 0 sIn := by
      show sIn.1 < M' ∧ sIn.2.1.1 < M' + 0 ∧ sIn.2.1.2.1 < M' ∧ sIn.2.1.2.2.1 < M' ∧
        sIn.2.1.2.2.2.1 < M' + 2 * M' * 0 ∧ sIn.2.1.2.2.2.2.length < M' ∧
        (∀ a ∈ sIn.2.1.2.2.2.2, a < 2 * M' * M' + 1) ∧ SizeOK M' sIn.2.2
      refine ⟨lt_of_lt_of_le hlen_lt hMM', by simpa using lt_of_lt_of_le hstart_lt hMM',
        by show kk < M'; omega, lt_of_lt_of_le hW_lt hMM',
        by simpa using lt_of_lt_of_le hptr0_lt hMM',
        lt_of_lt_of_le hrlen hMM', fun a ha => lt_of_lt_of_le (hrmem a ha) hB_mono, ?_⟩
      exact SizeOK.pair_iff.mpr ⟨hsc.widen hMM', SizeOK.pair_iff.mpr ⟨hed.widen hMM',
        SizeOK.pair_iff.mpr ⟨hinc.widen hMM', SizeOK.pair_iff.mpr ⟨hfs.widen hMM',
          SizeOK.pair_iff.mpr ⟨hcutVerts.widen hMM', hm1⟩⟩⟩⟩⟩
    obtain ⟨_, hlen_out, hmem_out, hsOut_ro⟩ := scan2_output_bounds M' sIn hsIn_inv
    set sOut := Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step sIn
    have hmk_out : sOut.2.2.2.2.2.2.2 = mark1 := congrArg (fun z => z.2.2.2.2.2) hsOut_ro
    have hM'sq : 2 * M' * M' + 1 = 2 * (M + (i + 1) + 1) ^ 2 + 1 := by ring
    unfold pass2Step
    dsimp only
    refine ⟨by omega, by omega, by rw [hmk_out]; exact hm1, by rw [hlen_out]; exact hrlen,
      fun a ha => by rw [← hM'sq]; exact hmem_out a ha, hro⟩
  fits := by
    intro M i x _ hx
    obtain ⟨hrem, hkk, hmk, hrlen, hrmem, hro⟩ := hx
    set C := M + i + 8 * (M + i + 2) ^ 3
    show SizeOK C x
    have hMC : M ≤ C := by omega
    have hMiC : M + i + 1 ≤ C := by
      have : M + i + 2 ≤ (M + i + 2) ^ 3 := Nat.le_self_pow (by decide) _
      omega
    have hB_C : 2 * (M + i + 1) ^ 2 + 1 ≤ C := by
      have h1 : (M + i + 1) ^ 2 ≤ (M + i + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (M + i + 2) ^ 2 ≤ (M + i + 2) ^ 3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have hpos : 1 ≤ (M + i + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hrem hMC),
      SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (lt_of_lt_of_le hkk (by omega)),
        SizeOK.pair_iff.mpr ⟨hmk.widen hMiC,
          SizeOK.list_iff.mpr ⟨lt_of_lt_of_le hrlen hMC,
            fun a ha => lt_of_lt_of_le (hrmem a ha) hB_C⟩⟩⟩, hro.widen hMC⟩⟩

noncomputable def pass2Region :
    VerifiedRegion (Countdown.output (fun x : Pass2State => x.1) (fun _ => 0) pass2Step) :=
  VerifiedRegion.countdown (fun x : Pass2State => x.1) (fun _ => 0) pass2Step pass2StepRegion
    (headRemProbe _) (fun x _ => by unfold pass2Step; rfl) pass2Bound

/-- Decode a flat stride-4 `List ℕ` of length `4 * N` into `List Bucket.Tagged`. -/
def unpackTagged (N : ℕ) (raw : List ℕ) : List Bucket.Tagged :=
  (List.range N).map fun i =>
    (Coordinates.read raw (4 * i),
      (Coordinates.read raw (4 * i + 1),
        (Coordinates.read raw (4 * i + 2), Coordinates.read raw (4 * i + 3))))

private theorem rows_unpackTagged (N : ℕ) (raw : List ℕ) (hlen : raw.length = 4 * N) :
    MachineKit.Control.rows (unpackTagged N raw) = (N, raw) := by
  unfold MachineKit.Control.rows unpackTagged
  refine Prod.ext (by simp) ?_
  have hfm : ((List.range N).map fun i =>
      (Coordinates.read raw (4 * i),
        (Coordinates.read raw (4 * i + 1),
          (Coordinates.read raw (4 * i + 2), Coordinates.read raw (4 * i + 3))))).flatMap
      (MachineKit.Control.words (A := Bucket.Tagged)) =
      (List.range (4 * N)).map (fun k => raw.getD k 0) := by
    have hread : ∀ k, Coordinates.read raw k = raw.getD k 0 := fun k => by
      unfold Coordinates.read List.getD; rfl
    have h4 : ∀ t : Bucket.Tagged,
        MachineKit.Control.words t = [t.1, t.2.1, t.2.2.1, t.2.2.2] := fun _ => rfl
    rw [List.flatMap_map]
    simp_rw [h4, hread]
    clear hlen
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have h4s : 4 * (N + 1) = 4 * N + 4 := by omega
      rw [h4s]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
  rw [hfm]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2]
    rfl

/-! ## Step 4: Linear tag expansion & cut column stats (for double bucketing) -/

/-- Exact magnitude `|decode p|` of signed `Parts`. -/
def valMag (p : Parts) : ℕ := if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1

abbrev ExpandRowCtx := ℕ × List ℕ × List (ℕ × Parts)
-- (twoM, cutRowEnds, cutRowFlat)

def expandRowStep (ctx : ExpandRowCtx) (st : ℕ × ℕ × List ℕ) (_ : ℕ) :
    ℕ × ℕ × List ℕ :=
  let a := st.1
  let pos := st.2.1
  let out := st.2.2
  if a < ctx.1 ∧ pos = Coordinates.read ctx.2.1 a then
    (a + 1, pos, out)
  else
    let entry := Coordinates.read ctx.2.2 pos
    let base := 4 * pos
    (a, pos + 1,
      (((out.set base entry.1).set (base + 1) a).set (base + 2) entry.2.1).set
        (base + 3) entry.2.2)

def expandRowWork (x : ExpandRowCtx × (ℕ × ℕ × List ℕ)) : ℕ :=
  4 * (x.1.1 + x.1.2.2.length) + 3
instance : Growth expandRowWork := by unfold expandRowWork; infer_instance

noncomputable def expandRowFoldRegion :
    VerifiedRegion (fun x : ExpandRowCtx × (ℕ × ℕ × List ℕ) =>
      (x.1, (List.range (x.1.1 + x.1.2.2.length)).foldl (expandRowStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : ExpandRowCtx => ctx.1 + ctx.2.2.length) expandRowStep,
    expandRowWork, foldPlan_cost (fun ctx : ExpandRowCtx => ctx.1 + ctx.2.2.length) expandRowStep)

def zeroPartsList (len : ℕ) : List Parts :=
  (List.range len).map (fun _ => (0, 0))

def zeroPartsWork (len : ℕ) : ℕ := 3 * len + 4
instance : Growth zeroPartsWork := by unfold zeroPartsWork; infer_instance

noncomputable def zeroPartsRegion :
    VerifiedRegion (fun len : ℕ => (len, zeroPartsList len)) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun _ _ => ((0, 0) : Parts)),
    zeroPartsWork, fill_cost (fun len : ℕ => len) (fun _ _ => ((0, 0) : Parts)))

def zeroNatList (len : ℕ) : List ℕ :=
  (List.range len).map (fun _ => 0)

def zeroNatWork (len : ℕ) : ℕ := 3 * len + 4
instance : Growth zeroNatWork := by unfold zeroNatWork; infer_instance

noncomputable def zeroNatRegion :
    VerifiedRegion (fun len : ℕ => (len, zeroNatList len)) :=
  verified_bounded(Algorithm.fillRows (fun len : ℕ => len) (fun _ _ => 0),
    zeroNatWork, fill_cost (fun len : ℕ => len) (fun _ _ => 0))

abbrev CutStatsCtx := (ℕ × ℕ) × List ℕ × List (ℕ × Parts)
-- ((L, nG), cutColEnds, cutColFlat)

def cutStatsStep (ctx : CutStatsCtx) (st : ℕ × ℕ × ℕ × List ℕ × List ℕ) (_ : ℕ) :
    ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  let kk := st.1
  let pos := st.2.1
  let acc := st.2.2.1
  let totals := st.2.2.2.1
  let weights := st.2.2.2.2
  if kk < ctx.1.1 ∧ pos = Coordinates.read ctx.2.1 kk then
    (kk + 1, pos, 0, totals.set kk acc, weights.set kk (ctx.1.2 * acc))
  else
    let entry := Coordinates.read ctx.2.2 pos
    (kk, pos + 1, acc + valMag entry.2, totals, weights)

def cutStatsWork (x : CutStatsCtx × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) : ℕ :=
  4 * (x.1.1.1 + x.1.2.2.length) + 3
instance : Growth cutStatsWork := by unfold cutStatsWork; infer_instance

noncomputable def cutStatsFoldRegion :
    VerifiedRegion (fun x : CutStatsCtx × (ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      (x.1, (List.range (x.1.1.1 + x.1.2.2.length)).foldl (cutStatsStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : CutStatsCtx => ctx.1.1 + ctx.2.2.length) cutStatsStep,
    cutStatsWork, foldPlan_cost (fun ctx : CutStatsCtx => ctx.1.1 + ctx.2.2.length) cutStatsStep)

/-! ## Step 5: Combined `buildCuts` and `buildCutsRegion` -/

/-- Input to `buildCuts`. -/
abbrev CutsIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) ×
  (List Parts × List Parts × List Parts) × (List ℕ × List ℕ)
-- ((n, m, J, D, S, nG, hN, hD), edges, (incEnds, incFlat), (flows, slacks, loads),
--  (demand, cap, coeff), (cutEnds, cutVerts))

/-- Output of `buildCuts`:
`(loadRes, (cutG, cutColCounts, cutColEnds, cutColFlat, cutColTotals, cutWeights),
 (cutRowEnds, cutRowFlat))`. -/
abbrev CutsOut :=
  List Parts ×
  (List Parts × List ℕ × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ) ×
  (List ℕ × List (ℕ × Parts))

private theorem pass1_ro_eq (x : Pass1State) :
    (Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step x).2.2 = x.2.2 := by
  have aux : ∀ k (y : Pass1State), (Countdown.run (fun _ => 0) pass1Step k y).2.2 = y.2.2 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp only [Countdown.run, ↓reduceIte]; exact ih (pass1Step y)
  exact aux x.1 x

private theorem pass1_deg_len (x : Pass1State) :
    (Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step x).2.1.2.2.1.length =
      x.2.1.2.2.1.length := by
  have aux : ∀ k (y : Pass1State),
      (Countdown.run (fun _ => 0) pass1Step k y).2.1.2.2.1.length = y.2.1.2.2.1.length := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      simp only [Countdown.run, ↓reduceIte]
      rw [ih (pass1Step y)]
      simp [pass1Step]
  exact aux x.1 x

private theorem pass2_ro_eq (x : Pass2State) :
    (Countdown.output (fun z : Pass2State => z.1) (fun _ => 0) pass2Step x).2.2 = x.2.2 := by
  have aux : ∀ k (y : Pass2State), (Countdown.run (fun _ => 0) pass2Step k y).2.2 = y.2.2 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; simp only [Countdown.run, ↓reduceIte]; exact ih (pass2Step y)
  exact aux x.1 x

private theorem pass2_raw_len (x : Pass2State) :
    (Countdown.output (fun z : Pass2State => z.1) (fun _ => 0) pass2Step x).2.1.2.2.length =
      x.2.1.2.2.length := by
  have hfold : ∀ t (st : ℕ × List ℕ) (ctx : VertFillCtx),
      ((List.range t).foldl (vertFillStep ctx) st).2.length = st.2.length := by
    intro t
    induction t with
    | zero => intro st ctx; rfl
    | succ t ih =>
      intro st ctx
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (vertFillStep ctx) st
      have hcur : cur.2.length = st.2.length := ih st ctx
      unfold vertFillStep
      dsimp only
      split_ifs <;> simp only [List.length_set, hcur]
  have hscan : ∀ k (y : Scan2State),
      (Countdown.run (fun _ => 0) scan2Step k y).2.1.2.2.2.2.length = y.2.1.2.2.2.2.length := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      simp only [Countdown.run, ↓reduceIte]
      rw [ih (scan2Step y)]
      exact hfold _ _ _
  have aux : ∀ k (y : Pass2State),
      (Countdown.run (fun _ => 0) pass2Step k y).2.1.2.2.length = y.2.1.2.2.length := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      simp only [Countdown.run, ↓reduceIte]
      rw [ih (pass2Step y)]
      exact hscan _ _
  exact aux x.1 x

private theorem expandRow_out_len (ctx : ExpandRowCtx) (st : ℕ × ℕ × List ℕ) (k : ℕ) :
    ((List.range k).foldl (expandRowStep ctx) st).2.2.length = st.2.2.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (expandRowStep ctx) st
    have hcur : cur.2.2.length = st.2.2.length := ih
    unfold expandRowStep
    dsimp only
    split_ifs
    · exact hcur
    · simp only [List.length_set, hcur]

/-! ### Compiled sub-regions for `buildCutsRegion` -/

private abbrev ResOut :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ) × List Parts × List Parts

private abbrev R1Keep :=
  (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ × List Parts × (List ℕ × List ℕ)

private abbrev R2Keep :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ × List Parts × (List ℕ × List ℕ)

private abbrev R3Keep :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ) × List Parts × (List ℕ × List ℕ) × List Parts

private abbrev R4Keep :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ × (List ℕ × List ℕ) × List Parts

def buildResiduals (x : CutsIn) : ResOut :=
  let n := x.1.1; let m := x.1.2.1; let J := x.1.2.2.1
  let D := x.1.2.2.2.1; let S := x.1.2.2.2.2.1
  let nG := x.1.2.2.2.2.2.1; let hN := x.1.2.2.2.2.2.2.1; let hD := x.1.2.2.2.2.2.2.2
  let edges := x.2.1; let inc := x.2.2.1
  let flows := x.2.2.2.1.1; let slacks := x.2.2.2.1.2.1; let loads := x.2.2.2.1.2.2
  let demand := x.2.2.2.2.1.1; let cap := x.2.2.2.2.1.2.1; let coeff := x.2.2.2.2.1.2.2
  let cuts := x.2.2.2.2.2
  ((n, m, D, nG, hN, hD, cuts.1.length), edges, inc, (flows, slacks), cuts,
    buildSplitRes n m D S edges flows slacks demand cap,
    buildLoadRes J D edges flows loads coeff)

set_option maxHeartbeats 800000 in
-- routing residual arrays without aliasing
noncomputable def buildResidualsRegion : VerifiedRegion buildResiduals :=
  let s1 := verified_action(fun x : CutsIn =>
    (((x.1.1, x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1),
       (x.2.2.2.1.1, x.2.2.2.1.2.1), (x.2.2.2.2.1.1, x.2.2.2.2.1.2.1)),
     ((x.1.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2),
       x.2.1, x.2.2.1, x.2.2.2.1.2.2, x.2.2.2.2.1.2.2, x.2.2.2.2.2)))
  let s2 := s1.thenDo (splitInitRegion.first R1Keep)
  let s3 := s2.thenDo (verified_action(fun y : (SplitInitIn × List Parts) × R1Keep =>
    let si := y.1.1; let k1 := y.2
    ((((si.1.2.2.1, si.1.2.2.2), k1.2.1, si.2.1, si.2.2.2), y.1.2),
     ((si.1.1, si.1.2.1, k1.1.1, k1.1.2.1, k1.1.2.2.1, k1.1.2.2.2),
       k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2))))
  let s4 := s3.thenDo (splitFoldRegion.first R2Keep)
  let s5 := s4.thenDo (verified_action(fun y : (SplitFoldCtx × List Parts) × R2Keep =>
    let sf := y.1.1; let k2 := y.2
    (((k2.1.2.2.1, sf.1.1), k2.2.2.1),
     ((k2.1.1, k2.1.2.1, sf.1.1, k2.1.2.2.2.1, k2.1.2.2.2.2.1, k2.1.2.2.2.2.2),
       sf.2.1, k2.2.1, sf.2.2.1, k2.2.2.2.1, k2.2.2.2.2, y.1.2))))
  let s6 := s5.thenDo (loadInitRegion.first R3Keep)
  let s7 := s6.thenDo (verified_action(fun y : (LoadInitIn × List Parts) × R3Keep =>
    let k3 := y.2
    (((k3.2.1, k3.2.2.2.1.1, k3.2.2.2.2.1), y.1.2),
     (k3.1, k3.2.2.1, k3.2.2.2.1.2, k3.2.2.2.2.2.1, k3.2.2.2.2.2.2))))
  let s8 := s7.thenDo (loadFoldRegion.first R4Keep)
  (s8.thenDo (verified_action(fun y : (LoadFoldCtx × List Parts) × R4Keep =>
    let lf := y.1.1; let k4 := y.2
    let sc := k4.1
    ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2, k4.2.2.2.1.1.length),
      lf.1, k4.2.1, (lf.2.1, k4.2.2.1), k4.2.2.2.1, k4.2.2.2.2, y.1.2)))).congr (by
    intro x
    unfold buildResiduals buildSplitRes buildLoadRes
    rfl)

abbrev IncCuts := (List ℕ × List ℕ) × CutWords

private abbrev P12Out :=
  (ℕ × ℕ × ℕ) × List Parts × List Parts × List Bucket.Tagged

def runPassesRaw (r : ResOut) :
    (ℕ × List ℕ) × (((ℕ × ℕ × ℕ) × List Parts × List Parts) × IncCuts) :=
  let n := r.1.1; let m := r.1.2.1; let D := r.1.2.2.1
  let nG := r.1.2.2.2.1; let hN := r.1.2.2.2.2.1; let hD := r.1.2.2.2.2.2.1
  let L := r.1.2.2.2.2.2.2
  let edges := r.2.1; let inc := r.2.2.1; let fs := r.2.2.2.1
  let cuts := r.2.2.2.2.1; let splitRes := r.2.2.2.2.2.1; let loadRes := r.2.2.2.2.2.2
  let ro1 : CutRO1 := ((n, m, D, nG, hN, hD), edges, inc, fs, cuts, splitRes)
  let p1In : Pass1State :=
    (L, (0, zeroNatList (n + m), zeroNatList L, zeroNatList L, zeroPartsList L), ro1)
  let p1Out := Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step p1In
  let cutDeg := p1Out.2.1.2.2.1
  let cutW := p1Out.2.1.2.2.2.1
  let cutG := p1Out.2.1.2.2.2.2
  let pref := Bucket.prefixStartsEnds cutDeg
  let totalCutNnz := Coordinates.read pref.2 (L - 1)
  let ro2 : CutRO2 := ((n, m, nG), edges, inc, fs, cuts, (pref.1, cutW))
  let p2In : Pass2State := (L, (0, zeroNatList (n + m), zeroNatList (4 * totalCutNnz)), ro2)
  let p2Out := Countdown.output (fun z : Pass2State => z.1) (fun _ => 0) pass2Step p2In
  ((totalCutNnz, p2Out.2.1.2.2), (((m, L, nG), loadRes, cutG), (inc, cuts)))

def runPassesKeep (r : ResOut) : P12Out × IncCuts :=
  let out := runPassesRaw r
  ((out.2.1.1, out.2.1.2.1, out.2.1.2.2, unpackTagged out.1.1 out.1.2), out.2.2)

def runPasses (r : ResOut) : P12Out := (runPassesKeep r).1

private abbrev P1Keep :=
  (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
  (List ℕ × List ℕ) × List ℕ × List Parts × List Parts

set_option maxHeartbeats 1200000 in
-- routing arrays across Pass 1, prefix sum, and Pass 2
noncomputable def runPassesRawRegion : VerifiedRegion runPassesRaw :=
  let s1 := verified_action(fun r : ResOut => (r.1.1 + r.1.2.1, r))
  let s2 := s1.thenDo (zeroNatRegion.first ResOut)
  let s3 := s2.thenDo (verified_action(fun y : (ℕ × List ℕ) × ResOut =>
    (y.2.1.2.2.2.2.2.2, (y.1.2, y.2))))
  let s4 := s3.thenDo (zeroNatRegion.first (List ℕ × ResOut))
  let s5 := s4.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × ResOut) =>
    (y.1.1, (y.1.2, y.2))))
  let s6 := s5.thenDo (zeroNatRegion.first (List ℕ × List ℕ × ResOut))
  let s7 := s6.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × List ℕ × ResOut) =>
    (y.1.1, (y.1.2, y.2))))
  let s8 := s7.thenDo (zeroPartsRegion.first (List ℕ × List ℕ × List ℕ × ResOut))
  let s9 := s8.thenDo (verified_action(fun y :
      (ℕ × List Parts) × (List ℕ × List ℕ × List ℕ × ResOut) =>
    let r := y.2.2.2.2
    let sc := r.1
    let ro1 := ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1),
      r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
    ((y.1.1, (0, y.2.2.2.1, y.2.2.1, y.2.1, y.1.2), ro1), r.2.2.2.2.2.2)))
  let s10 := s9.thenDo (pass1Region.first (List Parts))
  let s11 := s10.thenDo (verified_action(fun y : Pass1State × List Parts =>
    let p1 := y.1
    let ro1 := p1.2.2
    (p1.2.1.2.2.1,
     ((ro1.1.1, ro1.1.2.1, ro1.1.2.2.2.1), ro1.2.1, ro1.2.2.1, ro1.2.2.2.1,
       ro1.2.2.2.2.1, p1.2.1.2.2.2.1, p1.2.1.2.2.2.2, y.2))))
  let s12 := s11.thenDo (Bucket.prefixRegion.first P1Keep)
  let s13 := s12.thenDo (verified_action(fun y : (List ℕ × (List ℕ × List ℕ)) × P1Keep =>
    let k := y.2
    let L := y.1.1.length
    let tot := Coordinates.read y.1.2.2 (L - 1)
    (k.1.1 + k.1.2.1, ((L, tot), y.1.2.1, k))))
  let s14 := s13.thenDo (zeroNatRegion.first ((ℕ × ℕ) × List ℕ × P1Keep))
  let s15 := s14.thenDo (verified_action(fun y : (ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ × P1Keep) =>
    (4 * y.2.1.2, ((y.2.1.1, y.2.1.2), y.1.2, y.2.2.1, y.2.2.2))))
  let s16 := s15.thenDo (zeroNatRegion.first ((ℕ × ℕ) × List ℕ × List ℕ × P1Keep))
  let s17 := s16.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ × List ℕ × P1Keep) =>
    let k := y.2.2.2.2
    let ro2 := (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, (y.2.2.2.1, k.2.2.2.2.2.1))
    ((y.2.1.1, (0, y.2.2.1, y.1.2), ro2),
     ((y.2.1.1, y.2.1.2), k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2))))
  let s18 := s17.thenDo (pass2Region.first ((ℕ × ℕ) × List Parts × List Parts))
  (s18.thenDo (verified_action(fun y : Pass2State × ((ℕ × ℕ) × List Parts × List Parts) =>
    let p2 := y.1
    ((y.2.1.2, p2.2.1.2.2),
      (((p2.2.2.1.2.1, y.2.1.1, p2.2.2.1.2.2), y.2.2.2, y.2.2.1),
        (p2.2.2.2.2.1, p2.2.2.2.2.2.2.1)))))).congr (by
    intro r
    unfold runPassesRaw
    dsimp only
    simp only [pass1_ro_eq, pass1_deg_len, pass2_ro_eq, zeroNatList, List.length_map,
      List.length_range])

noncomputable def runPassesKeepRegion : VerifiedRegion runPassesKeep :=
  let lift : VerifiedRegion (fun r : ResOut =>
      (unpackTagged (runPassesRaw r).1.1 (runPassesRaw r).1.2, (runPassesRaw r).2)) :=
    Lift.castRowsRegion runPassesRawRegion
      (fun r => unpackTagged (runPassesRaw r).1.1 (runPassesRaw r).1.2)
      (fun r => by
        apply rows_unpackTagged
        unfold runPassesRaw
        dsimp only
        rw [pass2_raw_len]
        simp [zeroNatList])
  (lift.thenDo (verified_action(fun y :
      List Bucket.Tagged × (((ℕ × ℕ × ℕ) × List Parts × List Parts) × IncCuts) =>
    ((y.2.1.1, y.2.1.2.1, y.2.1.2.2, y.1), y.2.2)))).congr (fun _ => rfl)

private abbrev Bkt1Keep :=
  (ℕ × ℕ × ℕ) × List Parts × List Parts × List ℕ × List (ℕ × Parts)

def expandRowRaw (x : P12Out) : (ℕ × List ℕ) × Bkt1Keep :=
  let m := x.1.1; let L := x.1.2.1; let nG := x.1.2.2
  let loadRes := x.2.1; let cutG := x.2.2.1; let cutRaw := x.2.2.2
  let rowBkt := Bucket.bucketEntries (2 * m) cutRaw
  let cutRowEnds := rowBkt.2.1
  let cutRowFlat := rowBkt.2.2
  let taggedRaw := ((List.range (2 * m + cutRowFlat.length)).foldl
    (expandRowStep (2 * m, cutRowEnds, cutRowFlat))
    (0, 0, zeroNatList (4 * cutRowFlat.length))).2.2
  ((cutRowFlat.length, taggedRaw), ((m, L, nG), loadRes, cutG, cutRowEnds, cutRowFlat))

set_option maxHeartbeats 800000 in
-- routing arrays through row bucketing and flat tag expansion
noncomputable def expandRowRawRegion : VerifiedRegion expandRowRaw :=
  let s1 := verified_action(fun x : P12Out =>
    ((2 * x.1.1, x.2.2.2), (x.1, x.2.1, x.2.2.1)))
  let s2 := s1.thenDo (Bucket.bucketEntriesRegion.first ((ℕ × ℕ × ℕ) × List Parts × List Parts))
  let s3 := s2.thenDo (verified_action(fun y :
      ((ℕ × List Bucket.Tagged) × (List ℕ × List ℕ × List (ℕ × Parts))) ×
      ((ℕ × ℕ × ℕ) × List Parts × List Parts) =>
    (4 * y.1.2.2.2.length, (y.1.2.2.1, y.1.2.2.2, y.2))))
  let s4 := s3.thenDo (zeroNatRegion.first
    (List ℕ × List (ℕ × Parts) × ((ℕ × ℕ × ℕ) × List Parts × List Parts)))
  let s5 := s4.thenDo (verified_action(fun y :
      (ℕ × List ℕ) ×
      (List ℕ × List (ℕ × Parts) × ((ℕ × ℕ × ℕ) × List Parts × List Parts)) =>
    let k := y.2.2.2
    (((2 * k.1.1, y.2.1, y.2.2.1), (0, 0, y.1.2)), k)))
  let s6 := s5.thenDo (expandRowFoldRegion.first ((ℕ × ℕ × ℕ) × List Parts × List Parts))
  (s6.thenDo (verified_action(fun y :
      (ExpandRowCtx × (ℕ × ℕ × List ℕ)) × ((ℕ × ℕ × ℕ) × List Parts × List Parts) =>
    let k := y.2
    ((y.1.1.2.2.length, y.1.2.2.2),
      (k.1, k.2.1, k.2.2, y.1.1.2.1, y.1.1.2.2))))).congr (fun _ => rfl)

def bucketColsAndStats (y : List Bucket.Tagged × Bkt1Keep) : CutsOut :=
  let tagged := y.1
  let k := y.2
  let L := k.1.2.1; let nG := k.1.2.2
  let loadRes := k.2.1; let cutG := k.2.2.1
  let cutRowEnds := k.2.2.2.1; let cutRowFlat := k.2.2.2.2
  let colBkt := Bucket.bucketEntries L tagged
  let cutColCounts := colBkt.1
  let cutColEnds := colBkt.2.1
  let cutColFlat := colBkt.2.2
  let stats := (List.range (L + cutColFlat.length)).foldl
    (cutStatsStep ((L, nG), cutColEnds, cutColFlat))
    (0, 0, 0, zeroNatList L, zeroNatList L)
  (loadRes,
    (cutG, cutColCounts, cutColEnds, cutColFlat, stats.2.2.2.1, stats.2.2.2.2),
    (cutRowEnds, cutRowFlat))

set_option maxHeartbeats 800000 in
-- routing arrays through column bucketing and stats accumulation
noncomputable def bucketColsAndStatsRegion : VerifiedRegion bucketColsAndStats :=
  let s1 := verified_action(fun y : List Bucket.Tagged × Bkt1Keep =>
    let k := y.2
    ((k.1.2.1, y.1), (k.1.2.1, k.1.2.2, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2)))
  let s2 := s1.thenDo (Bucket.bucketEntriesRegion.first
    (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts)))
  let s3 := s2.thenDo (verified_action(fun y :
      ((ℕ × List Bucket.Tagged) × (List ℕ × List ℕ × List (ℕ × Parts))) ×
      (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts)) =>
    (y.2.1, (y.1.2, y.2))))
  let s4 := s3.thenDo (zeroNatRegion.first
    ((List ℕ × List ℕ × List (ℕ × Parts)) ×
      (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts))))
  let s5 := s4.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × ((List ℕ × List ℕ × List (ℕ × Parts)) ×
      (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts))) =>
    (y.1.1, (y.1.2, y.2))))
  let s6 := s5.thenDo (zeroNatRegion.first
    (List ℕ × (List ℕ × List ℕ × List (ℕ × Parts)) ×
      (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts))))
  let s7 := s6.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × (List ℕ × (List ℕ × List ℕ × List (ℕ × Parts)) ×
      (ℕ × ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts))) =>
    let bkt := y.2.2.1
    let k := y.2.2.2
    ((((k.1, k.2.1), bkt.2.1, bkt.2.2), (0, 0, 0, y.2.1, y.1.2)),
     (bkt.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2))))
  let s8 := s7.thenDo (cutStatsFoldRegion.first
    (List ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts)))
  (s8.thenDo (verified_action(fun y :
      (CutStatsCtx × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) ×
      (List ℕ × List Parts × List Parts × List ℕ × List (ℕ × Parts)) =>
    let k := y.2
    (k.2.1,
     (k.2.2.1, k.1, y.1.1.2.1, y.1.1.2.2, y.1.2.2.2.2.1, y.1.2.2.2.2.2),
     (k.2.2.2.1, k.2.2.2.2))))).congr (fun _ => rfl)

def bucketAndStats (x : P12Out) : CutsOut :=
  bucketColsAndStats (unpackTagged (expandRowRaw x).1.1 (expandRowRaw x).1.2, (expandRowRaw x).2)

noncomputable def bucketAndStatsRegion : VerifiedRegion bucketAndStats :=
  (Lift.castRowsRegion expandRowRawRegion
    (fun x => unpackTagged (expandRowRaw x).1.1 (expandRowRaw x).1.2)
    (fun x => by
      apply rows_unpackTagged
      unfold expandRowRaw
      dsimp only
      rw [expandRow_out_len]
      simp [zeroNatList])).thenDo bucketColsAndStatsRegion

def buildCutsKeep (x : CutsIn) : CutsOut × IncCuts :=
  let p := runPassesKeep (buildResiduals x)
  (bucketAndStats p.1, p.2)

theorem buildCutsKeep_snd (x : CutsIn) :
    (buildCutsKeep x).2 = (x.2.2.1, x.2.2.2.2.2) := rfl

noncomputable def buildCutsKeepRegion : VerifiedRegion buildCutsKeep :=
  ((buildResidualsRegion.thenDo runPassesKeepRegion).thenDo
    (bucketAndStatsRegion.first IncCuts)).congr (fun _ => rfl)

def buildCuts (x : CutsIn) : CutsOut :=
  (buildCutsKeep x).1

/-! ## Step 6: Cost bound for `buildCutsRegion` -/

private theorem scan1_cost_le (x : Scan1State) :
    let uAt := fun t => Coordinates.read x.2.2.2.2.2.2.1 (x.2.1.1 + t)
    let degSum := ((List.range x.1).map (fun t =>
      if uAt t < x.2.2.1 then rowLen x.2.2.2.2.1.1 x.2.2.2.2.1.2 (uAt t) else 1)).sum
    scan1Region.plan.cost x ≤ 4 * degSum + 8 * x.1 + 1 := by
  have aux : ∀ k (y : Scan1State), y.1 = k →
      let uAt := fun t => Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t)
      let degSum := ((List.range k).map (fun t =>
        if uAt t < y.2.2.1 then rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (uAt t) else 1)).sum
      Countdown.charge (fun _ => 0) scan1Step scan1StepRegion.plan.cost k y ≤
        4 * degSum + 8 * k + 1 := by
    intro k
    induction k with
    | zero =>
      intro y _
      simp [Countdown.charge]
    | succ k ih =>
      intro y hk
      simp only [Countdown.charge, ↓reduceIte]
      have hrem : (scan1Step y).1 = k := by change y.1 - 1 = k; omega
      have hih := ih (scan1Step y) hrem
      have hstep := scan1StepRegion_cost y
      have hsum : ((List.range (k + 1)).map (fun t =>
          if Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t) < y.2.2.1 then
            rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t))
          else 1)).sum =
        (if Coordinates.read y.2.2.2.2.2.2.1 y.2.1.1 < y.2.2.1 then
          rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 y.2.1.1) else 1) +
        ((List.range k).map (fun t =>
          if Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + 1 + t) < y.2.2.1 then
            rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + 1 + t))
          else 1)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        have : y.2.1.1 + (t + 1) = y.2.1.1 + 1 + t := by omega
        rw [this]
      have hro_eq : (scan1Step y).2.2 = y.2.2 := rfl
      have hpos_eq : (scan1Step y).2.1.1 = y.2.1.1 + 1 := rfl
      dsimp only at hih hstep
      rw [hro_eq, hpos_eq] at hih
      rw [hsum]
      omega
  have := aux x.1 x rfl
  simpa [scan1Region, VerifiedRegion.countdown, Countdown.metered] using this

private theorem scan2_cost_le (x : Scan2State) :
    let uAt := fun t => Coordinates.read x.2.2.2.2.2.2.1 (x.2.1.1 + t)
    let degSum := ((List.range x.1).map (fun t =>
      if uAt t < x.2.2.1.1 then rowLen x.2.2.2.2.1.1 x.2.2.2.2.1.2 (uAt t) else 1)).sum
    scan2Region.plan.cost x ≤ 8 * degSum + 8 * x.1 + 1 := by
  have aux : ∀ k (y : Scan2State), y.1 = k →
      let uAt := fun t => Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t)
      let degSum := ((List.range k).map (fun t =>
        if uAt t < y.2.2.1.1 then rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (uAt t) else 1)).sum
      Countdown.charge (fun _ => 0) scan2Step scan2StepRegion.plan.cost k y ≤
        8 * degSum + 8 * k + 1 := by
    intro k
    induction k with
    | zero =>
      intro y _
      simp [Countdown.charge]
    | succ k ih =>
      intro y hk
      simp only [Countdown.charge, ↓reduceIte]
      have hrem : (scan2Step y).1 = k := by change y.1 - 1 = k; omega
      have hih := ih (scan2Step y) hrem
      have hstep := scan2StepRegion_cost y
      have hsum : ((List.range (k + 1)).map (fun t =>
          if Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t) < y.2.2.1.1 then
            rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + t))
          else 1)).sum =
        (if Coordinates.read y.2.2.2.2.2.2.1 y.2.1.1 < y.2.2.1.1 then
          rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 y.2.1.1) else 1) +
        ((List.range k).map (fun t =>
          if Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + 1 + t) < y.2.2.1.1 then
            rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2 (Coordinates.read y.2.2.2.2.2.2.1 (y.2.1.1 + 1 + t))
          else 1)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply]
        have : y.2.1.1 + (t + 1) = y.2.1.1 + 1 + t := by omega
        rw [this]
      have hro_eq : (scan2Step y).2.2 = y.2.2 := rfl
      have hpos_eq : (scan2Step y).2.1.1 = y.2.1.1 + 1 := rfl
      dsimp only at hih hstep
      rw [hro_eq, hpos_eq] at hih
      rw [hsum]
      omega
  have := aux x.1 x rfl
  simpa [scan2Region, VerifiedRegion.countdown, Countdown.metered] using this

/-- Total vertex+degree work over cuts `0 .. L - 1`. -/
def cutWorkSum (n : ℕ) (incEnds incFlat cutEnds cutVerts : List ℕ) : ℕ :=
  ((List.range cutEnds.length).map fun kk =>
    let start := segStart cutEnds kk
    let len := rowLen cutEnds cutVerts kk
    len + ((List.range len).map fun t =>
      let u := Coordinates.read cutVerts (start + t)
      if u < n then rowLen incEnds incFlat u else 1).sum).sum

private theorem pass1_cost_le (x : Pass1State) (hkk : x.2.1.1 = 0)
    (hrem : x.1 = x.2.2.2.2.2.2.1.1.length) :
    pass1Region.plan.cost x ≤
      12 * cutWorkSum x.2.2.1.1 x.2.2.2.2.1.1 x.2.2.2.2.1.2
        x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2 +
      10 * x.1 + 1 := by
  have aux : ∀ k (y : Pass1State), y.1 = k →
      let n := y.2.2.1.1
      let incEnds := y.2.2.2.2.1.1
      let incFlat := y.2.2.2.2.1.2
      let cutEnds := y.2.2.2.2.2.2.1.1
      let cutVerts := y.2.2.2.2.2.2.1.2
      let w := ((List.range k).map fun r =>
        let kk := y.2.1.1 + r
        let start := segStart cutEnds kk
        let len := rowLen cutEnds cutVerts kk
        len + ((List.range len).map fun t =>
          let u := Coordinates.read cutVerts (start + t)
          if u < n then rowLen incEnds incFlat u else 1).sum).sum
      Countdown.charge (fun _ => 0) pass1Step pass1StepRegion.plan.cost k y ≤
        12 * w + 10 * k + 1 := by
    intro k
    induction k with
    | zero => intro y _; simp [Countdown.charge]
    | succ k ih =>
      intro y hk
      simp only [Countdown.charge, ↓reduceIte]
      have hrem' : (pass1Step y).1 = k := by change y.1 - 1 = k; omega
      have hih := ih (pass1Step y) hrem'
      have hstep : pass1StepRegion.plan.cost y ≤
          12 * (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 +
            ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1)).map fun t =>
              if Coordinates.read y.2.2.2.2.2.2.1.2
                  (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t) < y.2.2.1.1 then
                rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                  (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t))
              else 1).sum) + 8 := by
        change 1 + (4 * rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 + 3) + 1 +
          scan1Region.plan.cost _ + 1 ≤ _
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (scan1_cost_le _) _) _) ?_
        dsimp only
        omega
      have hro_eq : (pass1Step y).2.2 = y.2.2 := rfl
      have hkk_eq : (pass1Step y).2.1.1 = y.2.1.1 + 1 := rfl
      dsimp only at hih
      rw [hro_eq, hkk_eq] at hih
      have hsum : ((List.range (k + 1)).map fun r =>
          rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + r) +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + r))).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + r) + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + r) + t))
            else 1).sum).sum =
        (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1)).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t))
            else 1).sum) +
        ((List.range k).map fun r =>
          rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + 1 + r) +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + 1 + r))).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + 1 + r) + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2
                  (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + 1 + r) + t))
            else 1).sum).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        have : y.2.1.1 + (r + 1) = y.2.1.1 + 1 + r := by omega
        rw [this]
      rw [hsum]
      omega
  have := aux x.1 x rfl
  unfold cutWorkSum
  simp only [pass1Region, VerifiedRegion.countdown, Countdown.metered, hkk, Nat.zero_add, ← hrem] at this ⊢
  exact this

private theorem pass2_cost_le (x : Pass2State) (hkk : x.2.1.1 = 0)
    (hrem : x.1 = x.2.2.2.2.2.2.1.1.length) :
    pass2Region.plan.cost x ≤
      12 * cutWorkSum x.2.2.1.1 x.2.2.2.2.1.1 x.2.2.2.2.1.2
        x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2 +
      10 * x.1 + 1 := by
  have aux : ∀ k (y : Pass2State), y.1 = k →
      let n := y.2.2.1.1
      let incEnds := y.2.2.2.2.1.1
      let incFlat := y.2.2.2.2.1.2
      let cutEnds := y.2.2.2.2.2.2.1.1
      let cutVerts := y.2.2.2.2.2.2.1.2
      let w := ((List.range k).map fun r =>
        let kk := y.2.1.1 + r
        let start := segStart cutEnds kk
        let len := rowLen cutEnds cutVerts kk
        len + ((List.range len).map fun t =>
          let u := Coordinates.read cutVerts (start + t)
          if u < n then rowLen incEnds incFlat u else 1).sum).sum
      Countdown.charge (fun _ => 0) pass2Step pass2StepRegion.plan.cost k y ≤
        12 * w + 10 * k + 1 := by
    intro k
    induction k with
    | zero => intro y _; simp [Countdown.charge]
    | succ k ih =>
      intro y hk
      simp only [Countdown.charge, ↓reduceIte]
      have hrem' : (pass2Step y).1 = k := by change y.1 - 1 = k; omega
      have hih := ih (pass2Step y) hrem'
      have hstep : pass2StepRegion.plan.cost y ≤
          12 * (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 +
            ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1)).map fun t =>
              if Coordinates.read y.2.2.2.2.2.2.1.2
                  (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t) < y.2.2.1.1 then
                rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                  (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t))
              else 1).sum) + 8 := by
        change 1 + (4 * rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 + 3) + 1 +
          scan2Region.plan.cost _ + 1 ≤ _
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (scan2_cost_le _) _) _) ?_
        dsimp only
        omega
      have hro_eq : (pass2Step y).2.2 = y.2.2 := rfl
      have hkk_eq : (pass2Step y).2.1.1 = y.2.1.1 + 1 := rfl
      dsimp only at hih
      rw [hro_eq, hkk_eq] at hih
      have hsum : ((List.range (k + 1)).map fun r =>
          rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + r) +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + r))).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + r) + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + r) + t))
            else 1).sum).sum =
        (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1 +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 y.2.1.1)).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2 (segStart y.2.2.2.2.2.2.1.1 y.2.1.1 + t))
            else 1).sum) +
        ((List.range k).map fun r =>
          rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + 1 + r) +
          ((List.range (rowLen y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 (y.2.1.1 + 1 + r))).map fun t =>
            if Coordinates.read y.2.2.2.2.2.2.1.2
                (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + 1 + r) + t) < y.2.2.1.1 then
              rowLen y.2.2.2.2.1.1 y.2.2.2.2.1.2
                (Coordinates.read y.2.2.2.2.2.2.1.2
                  (segStart y.2.2.2.2.2.2.1.1 (y.2.1.1 + 1 + r) + t))
            else 1).sum).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        congr 1
        apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        have : y.2.1.1 + (r + 1) = y.2.1.1 + 1 + r := by omega
        rw [this]
      rw [hsum]
      omega
  have := aux x.1 x rfl
  unfold cutWorkSum
  simp only [pass2Region, VerifiedRegion.countdown, Countdown.metered, hkk, Nat.zero_add, ← hrem] at this ⊢
  exact this

private theorem bucketEntries_flat_len (B : ℕ) (xs : List Bucket.Tagged) :
    (Bucket.bucketEntries B xs).2.2.length = xs.length := by
  have aux : ∀ k (st : List ℕ × List Bucket.Entry),
      ((List.range k).foldl (Bucket.scatterTagStep xs) st).2.length = st.2.length := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (Bucket.scatterTagStep xs) st
      have hcur : cur.2.length = st.2.length := ih st
      unfold Bucket.scatterTagStep
      simp only [List.length_set, hcur]
  unfold Bucket.bucketEntries
  dsimp only
  rw [aux]
  simp

private theorem bucketAndStatsRegion_cost (p12 : P12Out) :
    bucketAndStatsRegion.plan.cost p12 ≤
      34 * p12.1.1 + 24 * p12.1.2.1 + 42 * p12.2.2.2.length + 110 := by
  set m := p12.1.1
  set L := p12.1.2.1
  set nnz := p12.2.2.2.length
  set er := expandRowRaw p12
  have hrow_len : er.1.1 = nnz := by
    unfold er expandRowRaw
    dsimp only
    exact bucketEntries_flat_len (2 * m) p12.2.2.2
  have hb1 := Bucket.bucketEntriesRegion_cost (2 * m) p12.2.2.2
  have htag_len : (unpackTagged er.1.1 er.1.2).length = nnz := by
    simp only [unpackTagged, List.length_map, List.length_range, hrow_len]
  have hb2 := Bucket.bucketEntriesRegion_cost L (unpackTagged er.1.1 er.1.2)
  rw [htag_len] at hb2
  have her_cost : expandRowRawRegion.plan.cost p12 =
      1 + Bucket.bucketEntriesRegion.plan.cost (2 * m, p12.2.2.2) + 1 +
      (3 * (4 * er.1.1) + 4) + 1 + (4 * (2 * m + er.1.1) + 3) + 1 := rfl
  have hbs_cost : bucketColsAndStatsRegion.plan.cost
        (unpackTagged er.1.1 er.1.2, er.2) =
      1 + Bucket.bucketEntriesRegion.plan.cost (L, unpackTagged er.1.1 er.1.2) + 1 +
      (3 * L + 4) + 1 + (3 * L + 4) + 1 + (4 * (L + nnz) + 3) + 1 := by
    have hcl : (Bucket.bucketEntries L (unpackTagged er.1.1 er.1.2)).2.2.length = nnz := by
      rw [bucketEntries_flat_len, htag_len]
    change 1 + Bucket.bucketEntriesRegion.plan.cost (L, unpackTagged er.1.1 er.1.2) + 1 +
      (3 * L + 4) + 1 + (3 * L + 4) + 1 +
      (4 * (L + (Bucket.bucketEntries L (unpackTagged er.1.1 er.1.2)).2.2.length) + 3) + 1 = _
    rw [hcl]
  change (expandRowRawRegion.plan.cost p12 + 1) +
    bucketColsAndStatsRegion.plan.cost (unpackTagged er.1.1 er.1.2, er.2) ≤ _
  rw [her_cost, hbs_cost]
  omega

set_option maxHeartbeats 600000 in
-- unfolding 19-step sequential composition cost of runPassesRawRegion
private theorem runPassesKeepRegion_cost (r : ResOut) (hL : r.1.2.2.2.2.2.2 = r.2.2.2.2.1.1.length) :
    let n := r.1.1
    let m := r.1.2.1
    let L := r.1.2.2.2.2.2.2
    let nnz := (runPassesRaw r).1.1
    runPassesKeepRegion.plan.cost r ≤
      6 * n + 6 * m + 40 * L +
      24 * cutWorkSum n r.2.2.1.1 r.2.2.1.2 r.2.2.2.2.1.1 r.2.2.2.2.1.2 + 12 * nnz + 60 := by
  intro n m L nnz
  change (runPassesRawRegion.plan.cost r + 1) + 1 ≤ _
  set ro1 : CutRO1 := ((n, m, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, r.1.2.2.2.2.2.1),
    r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
  set p1In : Pass1State :=
    (L, (0, zeroNatList (n + m), zeroNatList L, zeroNatList L, zeroPartsList L), ro1)
  set p1Out := Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step p1In
  have hdeg_len : p1Out.2.1.2.2.1.length = L := by
    rw [pass1_deg_len]; simp [p1In, zeroNatList]
  have hp1 := pass1_cost_le p1In rfl hL
  have hp1_1 : p1In.1 = L := rfl
  have hp1_w : cutWorkSum p1In.2.2.1.1 p1In.2.2.2.2.1.1 p1In.2.2.2.2.1.2
      p1In.2.2.2.2.2.2.1.1 p1In.2.2.2.2.2.2.1.2 =
      cutWorkSum n r.2.2.1.1 r.2.2.1.2 r.2.2.2.2.1.1 r.2.2.2.2.1.2 := rfl
  rw [hp1_1, hp1_w] at hp1
  have hpref := Bucket.prefixRegion_cost p1Out.2.1.2.2.1
  rw [hdeg_len] at hpref
  set tot := Coordinates.read (Bucket.prefixStartsEnds p1Out.2.1.2.2.1).2 (L - 1)
  have htot : tot = nnz := rfl
  set ro2 : CutRO2 := ((n, m, r.1.2.2.2.1), r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
    ((Bucket.prefixStartsEnds p1Out.2.1.2.2.1).1, p1Out.2.1.2.2.2.1))
  set p2In : Pass2State := (L, (0, zeroNatList (n + m), zeroNatList (4 * tot)), ro2)
  have hp2 := pass2_cost_le p2In rfl hL
  have hp2_1 : p2In.1 = L := rfl
  have hp2_w : cutWorkSum p2In.2.2.1.1 p2In.2.2.2.2.1.1 p2In.2.2.2.2.1.2
      p2In.2.2.2.2.2.2.1.1 p2In.2.2.2.2.2.2.1.2 =
      cutWorkSum n r.2.2.1.1 r.2.2.1.2 r.2.2.2.2.1.1 r.2.2.2.2.1.2 := rfl
  rw [hp2_1, hp2_w] at hp2
  have hraw_cost : runPassesRawRegion.plan.cost r =
      1 + (3 * (n + m) + 4) + 1 + (3 * L + 4) + 1 + (3 * L + 4) + 1 + (3 * L + 4) + 1 +
      pass1Region.plan.cost p1In + 1 + Bucket.prefixRegion.plan.cost p1Out.2.1.2.2.1 +
      1 + (3 * (n + m) + 4) + 1 + (3 * (4 * tot) + 4) + 1 +
      pass2Region.plan.cost p2In + 1 := by
    change 1 + (3 * (n + m) + 4) + 1 + (3 * L + 4) + 1 + (3 * L + 4) + 1 + (3 * L + 4) + 1 +
      pass1Region.plan.cost p1In + 1 + Bucket.prefixRegion.plan.cost p1Out.2.1.2.2.1 +
      1 + (3 * (p1Out.2.2.1.1 + p1Out.2.2.1.2.1) + 4) + 1 +
      (3 * (4 * Coordinates.read (Bucket.prefixStartsEnds p1Out.2.1.2.2.1).2
        (p1Out.2.1.2.2.1.length - 1)) + 4) + 1 +
      pass2Region.plan.cost (p1Out.2.1.2.2.1.length, (0, zeroNatList (p1Out.2.2.1.1 + p1Out.2.2.1.2.1),
        zeroNatList (4 * Coordinates.read (Bucket.prefixStartsEnds p1Out.2.1.2.2.1).2
          (p1Out.2.1.2.2.1.length - 1))),
        ((p1Out.2.2.1.1, p1Out.2.2.1.2.1, p1Out.2.2.1.2.2.2.1), p1Out.2.2.2.1,
          p1Out.2.2.2.2.1, p1Out.2.2.2.2.2.1, p1Out.2.2.2.2.2.2.1,
          ((Bucket.prefixStartsEnds p1Out.2.1.2.2.1).1, p1Out.2.1.2.2.2.1))) + 1 = _
    have hro1 : p1Out.2.2 = p1In.2.2 := pass1_ro_eq p1In
    rw [hro1, hdeg_len]
  rw [hraw_cost, htot]
  omega

private theorem runPasses_fst (r : ResOut) :
    (runPasses r).1 = (r.1.2.1, r.1.2.2.2.2.2.2, r.1.2.2.2.1) := by
  unfold runPasses runPassesKeep runPassesRaw
  rfl

private theorem runPasses_raw_len (r : ResOut) :
    (runPasses r).2.2.2.length = (runPassesRaw r).1.1 := by
  unfold runPasses runPassesKeep
  simp only [unpackTagged, List.length_map, List.length_range]

private theorem bucketAndStats_row_len (p12 : P12Out) :
    (bucketAndStats p12).2.2.2.length = p12.2.2.2.length := by
  unfold bucketAndStats bucketColsAndStats expandRowRaw
  dsimp only
  exact bucketEntries_flat_len (2 * p12.1.1) p12.2.2.2

private theorem thenDo_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Loader A] [MetricBound B]
    {f : A → B} {g : B → C} (a : VerifiedRegion f) (b : VerifiedRegion g) (x : A) :
    (a.thenDo b).plan.cost x = a.plan.cost x + b.plan.cost (f x) := rfl

private theorem first_cost {A B C : Type} [Layout A] [Layout B] [Layout C]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Formalgo.Code C ℕ]
    {f : A → B} (a : VerifiedRegion f) (x : A × C) :
    (a.first C).plan.cost x = a.plan.cost x.1 := rfl

private theorem congr_cost {A B : Type} [Layout A] [Layout B]
    [Formalgo.Code A ℕ] [Formalgo.Code B ℕ]
    {f g : A → B} (a : VerifiedRegion f) (h : ∀ x, f x = g x) (x : A) :
    (a.congr h).plan.cost x = a.plan.cost x := rfl

/-- Cost of `buildCutsKeepRegion` is linear in `n + m + J + L + cutWorkSum + totalCutNnz`. -/
theorem buildCutsKeepRegion_cost (x : CutsIn) (hm : x.2.1.length = x.1.2.1) :
    let n := x.1.1
    let m := x.1.2.1
    let J := x.1.2.2.1
    let L := x.2.2.2.2.2.1.length
    let nnz := (buildCuts x).2.2.2.length
    buildCutsKeepRegion.plan.cost x ≤
      10 * n + 52 * m + 4 * J + 64 * L +
      24 * cutWorkSum n x.2.2.1.1 x.2.2.1.2 x.2.2.2.2.2.1 x.2.2.2.2.2.2 + 55 * nnz + 200 := by
  intro n m J L nnz
  have hnnz : nnz = (runPassesRaw (buildResiduals x)).1.1 := by
    unfold nnz buildCuts buildCutsKeep
    rw [bucketAndStats_row_len]
    exact runPasses_raw_len (buildResiduals x)
  have hres : buildResidualsRegion.plan.cost x ≤ 3 * n + 11 * m + 3 * J + 20 := by
    change 1 + (3 * (n + m) + 4) + 1 + (4 * x.2.1.length + 3) + 1 +
      (3 * J + 4) + 1 + (4 * x.2.1.length + 3) + 1 ≤ _
    rw [hm]
    omega
  have hp12 := runPassesKeepRegion_cost (buildResiduals x) (by unfold buildResiduals; rfl)
  dsimp only at hp12
  rw [← hnnz] at hp12
  have hp12_n : (buildResiduals x).1.1 = n := by unfold buildResiduals; rfl
  have hp12_m' : (buildResiduals x).1.2.1 = m := by unfold buildResiduals; rfl
  have hp12_L' : (buildResiduals x).1.2.2.2.2.2.2 = L := by unfold buildResiduals; rfl
  have hp12_w : cutWorkSum (buildResiduals x).1.1 (buildResiduals x).2.2.1.1
      (buildResiduals x).2.2.1.2 (buildResiduals x).2.2.2.2.1.1 (buildResiduals x).2.2.2.2.1.2 =
      cutWorkSum n x.2.2.1.1 x.2.2.1.2 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
    unfold buildResiduals; rfl
  rw [hp12_w, hp12_n, hp12_m', hp12_L'] at hp12
  have hbkt := bucketAndStatsRegion_cost (runPasses (buildResiduals x))
  have hp12_fst := runPasses_fst (buildResiduals x)
  have hp12_m : (runPasses (buildResiduals x)).1.1 = m := by
    rw [hp12_fst, hp12_m']
  have hp12_L : (runPasses (buildResiduals x)).1.2.1 = L := by
    rw [hp12_fst, hp12_L']
  have hp12_len : (runPasses (buildResiduals x)).2.2.2.length = nnz := by
    rw [runPasses_raw_len, hnnz]
  rw [hp12_m, hp12_L, hp12_len] at hbkt
  have hkeep_cost : buildCutsKeepRegion.plan.cost x =
      buildResidualsRegion.plan.cost x + runPassesKeepRegion.plan.cost (buildResiduals x) +
      bucketAndStatsRegion.plan.cost (runPasses (buildResiduals x)) := by
    unfold buildCutsKeepRegion
    rw [congr_cost, thenDo_cost, thenDo_cost, first_cost]
    dsimp only [Function.comp_apply, runPasses]
  rw [hkeep_cost]
  generalize buildResidualsRegion.plan.cost x = cRes at hres ⊢
  generalize runPassesKeepRegion.plan.cost (buildResiduals x) = cP12 at hp12 ⊢
  generalize bucketAndStatsRegion.plan.cost (runPasses (buildResiduals x)) = cBkt at hbkt ⊢
  omega

end BlockFlow.Word.Setup.Cuts
