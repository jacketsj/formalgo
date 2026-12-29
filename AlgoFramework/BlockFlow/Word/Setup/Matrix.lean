import BlockFlow.Word.Setup.Cuts

/-!
# Setup Stage D1b: load columns and full sparse matrix tables

From `CutsOut` (cut columns and cut rows) and `Blocks` group/block tables, computes in
`O(m + J + L + totalCutNnz)` word operations:
- `priceCols : List Storage.Column` (length `L + J`): `(truncateReal nG (g j), colTotal j)`
- `weights : List ℕ` (length `L + J`): initial column cache weights `Seed.weight`
- `(colLens, flatKeys, flatMasses)`: `Sampler.ColumnMasses.canonicalGrid.words` payload
- `(cutRowEnds, cutRowFlat, flowLoadVals)`: inputs for `PrimalTable` and `GlobalBlockTable`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Matrix

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Word.Exit.Pass
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

/-! ## Step 1: Load column right-hand sides `loadG` (length `J`) -/

abbrev LoadGIn := (ℕ × ℕ × ℕ × ℕ × ℕ) × List Parts × List ℕ
-- ((J, D, nG, hN, hD), loadRes, loads)

def loadGEntry (x : LoadGIn) (l : ℕ) : Parts :=
  let D := x.1.2.1
  let nG := x.1.2.2.1
  let hN := x.1.2.2.2.1
  let hD := x.1.2.2.2.2
  let lr := Coordinates.read x.2.1 l
  let ld := Coordinates.read x.2.2 l
  truncSigned nG (lr.1 * hD, lr.2 * hD) (4 * D * ld * hN)

def buildLoadG (x : LoadGIn) : List Parts :=
  (List.range x.1.1).map (loadGEntry x)

def loadGWork (x : LoadGIn) : ℕ := 3 * x.1.1 + 4
instance : Growth loadGWork := by unfold loadGWork; infer_instance

noncomputable def loadGRegion : VerifiedRegion (fun x : LoadGIn => (x, buildLoadG x)) :=
  verified_bounded(Algorithm.fillRows (fun x : LoadGIn => x.1.1) loadGEntry,
    loadGWork, fill_cost (fun x : LoadGIn => x.1.1) loadGEntry)

/-! ## Step 2: Single linear pass over load columns (`J + m` steps) -/

abbrev LoadColCtx :=
  (ℕ × ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List Parts)
-- ((m, J, D, nG), (groupEnds, groupEdges, blockOf, blockSize), (flows, loads, coeff))

abbrev LoadColState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
-- ((l, edgePos, outPos, acc), (keys, masses, totals, weights, flowLoadValsRaw))

def loadColStep (ctx : LoadColCtx) (st : LoadColState) (_ : ℕ) : LoadColState :=
  let m := ctx.1.1
  let J := ctx.1.2.1
  let D := ctx.1.2.2.1
  let nG := ctx.1.2.2.2
  let l := st.1.1
  let edgePos := st.1.2.1
  let outPos := st.1.2.2.1
  let acc := st.1.2.2.2
  let keys := st.2.1
  let masses := st.2.2.1
  let totals := st.2.2.2.1
  let weights := st.2.2.2.2.1
  let flv := st.2.2.2.2.2
  if l < J ∧ edgePos = Coordinates.read ctx.2.1.1 l then
    let B := Coordinates.read ctx.2.1.2.2.1 l
    let bsz := Coordinates.read ctx.2.1.2.2.2 B
    let q4 := nG / 4
    ((l + 1, edgePos, outPos + 1, 0),
      (keys.set outPos (2 * m + B), masses.set outPos q4,
        totals.set l (acc + q4), weights.set l (nG * (acc + q4 * bsz)), flv))
  else
    let e := Coordinates.read ctx.2.1.2.1 edgePos
    let fl := Coordinates.read ctx.2.2.1 e
    let ld := Coordinates.read ctx.2.2.2.1 l
    let cf := Coordinates.read ctx.2.2.2.2 e
    let val := truncSigned nG (fl * cf.2, fl * cf.1) (4 * D * ld)
    let mag := valMag val
    ((l, edgePos + 1, outPos + 1, acc + mag),
      (keys.set outPos e, masses.set outPos mag, totals, weights,
        (flv.set (2 * e) val.1).set (2 * e + 1) val.2))

def loadColWork (x : LoadColCtx × LoadColState) : ℕ := 4 * (x.1.1.2.1 + x.1.1.1) + 3
instance : Growth loadColWork := by unfold loadColWork; infer_instance

set_option maxHeartbeats 1200000 in
-- compiled single-pass fold updating 5 flat Nat arrays
noncomputable def loadColFoldRegion :
    VerifiedRegion (fun x : LoadColCtx × LoadColState =>
      (x.1, (List.range (x.1.1.2.1 + x.1.1.1)).foldl (loadColStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : LoadColCtx => ctx.1.2.1 + ctx.1.1) loadColStep,
    loadColWork, foldPlan_cost (fun ctx : LoadColCtx => ctx.1.2.1 + ctx.1.1) loadColStep)

private theorem loadColStep_flv_len (ctx : LoadColCtx) (st : LoadColState) (k : ℕ) :
    ((List.range k).foldl (loadColStep ctx) st).2.2.2.2.2.length = st.2.2.2.2.2.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (loadColStep ctx) st
    have hcur : cur.2.2.2.2.2.length = st.2.2.2.2.2.length := ih
    unfold loadColStep
    dsimp only
    split_ifs
    · exact hcur
    · simp only [List.length_set, hcur]

/-- Unpack flat stride-2 `List ℕ` of length `2 * m` into `List Parts`. -/
def unpackParts (m : ℕ) (raw : List ℕ) : List Parts :=
  (List.range m).map fun i => (Coordinates.read raw (2 * i), Coordinates.read raw (2 * i + 1))

private theorem rows_unpackParts (m : ℕ) (raw : List ℕ) (hlen : raw.length = 2 * m) :
    MachineKit.Control.rows (unpackParts m raw) = (m, raw) := by
  unfold MachineKit.Control.rows unpackParts
  refine Prod.ext (by simp) ?_
  have hfm : ((List.range m).map fun i =>
      (Coordinates.read raw (2 * i), Coordinates.read raw (2 * i + 1))).flatMap
      (MachineKit.Control.words (A := Parts)) =
      (List.range (2 * m)).map (fun k => raw.getD k 0) := by
    have hread : ∀ k, Coordinates.read raw k = raw.getD k 0 := fun k => by
      unfold Coordinates.read List.getD; rfl
    have h2 : ∀ p : Parts, MachineKit.Control.words p = [p.1, p.2] := fun _ => rfl
    rw [List.flatMap_map]
    simp_rw [h2, hread]
    clear hlen
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have h2s : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2s]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
  rw [hfm]
  apply List.ext_getElem
  · simp [hlen]
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2]
    rfl

/-! ## Step 3: Concatenation of cut and load columns -/

abbrev PriceColsIn := (ℕ × ℕ) × (List Parts × List Parts) × (List ℕ × List ℕ)
-- ((L, J), (cutG, loadG), (cutColTotals, loadColTotals))

def priceColEntry (x : PriceColsIn) (i : ℕ) : Storage.Column :=
  let L := x.1.1
  if i < L then (Coordinates.read x.2.1.1 i, Coordinates.read x.2.2.1 i)
  else (Coordinates.read x.2.1.2 (i - L), Coordinates.read x.2.2.2 (i - L))

def priceColsList (x : PriceColsIn) : List Storage.Column :=
  (List.range (x.1.1 + x.1.2)).map (priceColEntry x)

def priceColWord (x : PriceColsIn) (k : ℕ) : ℕ :=
  let c := priceColEntry x (k / 3)
  let r := k % 3
  if r = 0 then c.1.1 else if r = 1 then c.1.2 else c.2

def priceColsRawWork (x : PriceColsIn) : ℕ := 3 * (3 * (x.1.1 + x.1.2)) + 4
instance : Growth priceColsRawWork := by unfold priceColsRawWork; infer_instance

noncomputable def priceColsRawRegion :
    VerifiedRegion (fun x : PriceColsIn =>
      (x, (List.range (3 * (x.1.1 + x.1.2))).map (priceColWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : PriceColsIn => 3 * (x.1.1 + x.1.2)) priceColWord,
    priceColsRawWork, fill_cost (fun x : PriceColsIn => 3 * (x.1.1 + x.1.2)) priceColWord)

noncomputable def priceColsRegion :
    VerifiedRegion (fun x : PriceColsIn => (x, priceColsList x)) :=
  Lift.liftRowsRegion priceColsList
    ((priceColsRawRegion.thenDo (verified_action(fun y : PriceColsIn × List ℕ =>
      (y.1, (y.1.1.1 + y.1.1.2, y.2))))).congr (by
      intro x
      refine Prod.ext rfl ?_
      unfold MachineKit.Control.rows priceColsList
      refine Prod.ext (by simp) ?_
      exact Lift.flatMap_words_eq_range 3 (x.1.1 + x.1.2) (by decide)
        (priceColEntry x) (priceColWord x)
        (fun _ _ => rfl)
        (fun i _ s hs => by
          have hdiv : (3 * i + s) / 3 = i := by omega
          have hmod : (3 * i + s) % 3 = s := by omega
          unfold priceColWord
          rw [hdiv, hmod]
          interval_cases s <;> rfl)))

abbrev ConcatNatIn := (ℕ × ℕ) × List ℕ × List ℕ
-- ((len1, len2), xs, ys)

def concatNatEntry (x : ConcatNatIn) (i : ℕ) : ℕ :=
  if i < x.1.1 then Coordinates.read x.2.1 i else Coordinates.read x.2.2 (i - x.1.1)

def concatNat (x : ConcatNatIn) : List ℕ :=
  (List.range (x.1.1 + x.1.2)).map (concatNatEntry x)

def concatNatWork (x : ConcatNatIn) : ℕ := 3 * (x.1.1 + x.1.2) + 4
instance : Growth concatNatWork := by unfold concatNatWork; infer_instance

noncomputable def concatNatRegion : VerifiedRegion (fun x : ConcatNatIn => (x, concatNat x)) :=
  verified_bounded(Algorithm.fillRows (fun x : ConcatNatIn => x.1.1 + x.1.2) concatNatEntry,
    concatNatWork, fill_cost (fun x : ConcatNatIn => x.1.1 + x.1.2) concatNatEntry)

def colLensEntry (x : ConcatNatIn) (i : ℕ) : ℕ :=
  if i < x.1.1 then Coordinates.read x.2.1 i else Coordinates.read x.2.2 (i - x.1.1) + 1

def concatColLens (x : ConcatNatIn) : List ℕ :=
  (List.range (x.1.1 + x.1.2)).map (colLensEntry x)

noncomputable def colLensRegion : VerifiedRegion (fun x : ConcatNatIn => (x, concatColLens x)) :=
  verified_bounded(Algorithm.fillRows (fun x : ConcatNatIn => x.1.1 + x.1.2) colLensEntry,
    concatNatWork, fill_cost (fun x : ConcatNatIn => x.1.1 + x.1.2) colLensEntry)

abbrev FlatEntriesIn := (ℕ × ℕ) × List (ℕ × Parts) × List ℕ
-- ((cutNnz, loadNnz), cutColFlat, loadArr)

def flatKeyEntry (x : FlatEntriesIn) (i : ℕ) : ℕ :=
  if i < x.1.1 then (Coordinates.read x.2.1 i).1 else Coordinates.read x.2.2 (i - x.1.1)

def flatKeysList (x : FlatEntriesIn) : List ℕ :=
  (List.range (x.1.1 + x.1.2)).map (flatKeyEntry x)

def flatMassEntry (x : FlatEntriesIn) (i : ℕ) : ℕ :=
  if i < x.1.1 then valMag (Coordinates.read x.2.1 i).2 else Coordinates.read x.2.2 (i - x.1.1)

def flatMassesList (x : FlatEntriesIn) : List ℕ :=
  (List.range (x.1.1 + x.1.2)).map (flatMassEntry x)

def flatEntriesWork (x : FlatEntriesIn) : ℕ := 3 * (x.1.1 + x.1.2) + 4
instance : Growth flatEntriesWork := by unfold flatEntriesWork; infer_instance

noncomputable def flatKeysRegion : VerifiedRegion (fun x : FlatEntriesIn => (x, flatKeysList x)) :=
  verified_bounded(Algorithm.fillRows (fun x : FlatEntriesIn => x.1.1 + x.1.2) flatKeyEntry,
    flatEntriesWork, fill_cost (fun x : FlatEntriesIn => x.1.1 + x.1.2) flatKeyEntry)

noncomputable def flatMassesRegion :
    VerifiedRegion (fun x : FlatEntriesIn => (x, flatMassesList x)) :=
  verified_bounded(Algorithm.fillRows (fun x : FlatEntriesIn => x.1.1 + x.1.2) flatMassEntry,
    flatEntriesWork, fill_cost (fun x : FlatEntriesIn => x.1.1 + x.1.2) flatMassEntry)

/-! ## Step 4: Combined `buildMatrix` and `buildMatrixRegion` -/

abbrev MatrixIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List ℕ × List Parts) ×
  CutsOut
-- ((m, J, D, nG, hN, hD, L),
--  (groupSize, groupEnds, groupEdges, blockOf, blockSize),
--  (flows, loads, coeff),
--  cutsOut)

abbrev MatrixOut :=
  (List Storage.Column × List ℕ) ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List (ℕ × Parts) × List Parts)
-- ((priceCols, weights), (colLens, flatKeys, flatMasses), (cutRowEnds, cutRowFlat, flowLoadVals))

private abbrev M1Out :=
  (ℕ × List ℕ) ×
  ((ℕ × ℕ × ℕ) ×
   (List Parts × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ × List ℕ) ×
   (List Parts × List ℕ × List ℕ × List ℕ × List ℕ) ×
   (List ℕ × List (ℕ × Parts)))

def buildMatrixPass1 (x : MatrixIn) : M1Out :=
  let m := x.1.1; let J := x.1.2.1; let D := x.1.2.2.1; let nG := x.1.2.2.2.1
  let hN := x.1.2.2.2.2.1; let hD := x.1.2.2.2.2.2.1; let L := x.1.2.2.2.2.2.2
  let gs := x.2.1.1; let gEnds := x.2.1.2.1; let gEdges := x.2.1.2.2.1
  let bOf := x.2.1.2.2.2.1; let bSz := x.2.1.2.2.2.2
  let flows := x.2.2.1.1; let loads := x.2.2.1.2.1; let coeff := x.2.2.1.2.2
  let cuts := x.2.2.2
  let loadRes := cuts.1
  let cutG := cuts.2.1.1; let cutColCounts := cuts.2.1.2.1
  let cutColFlat := cuts.2.1.2.2.2.1; let cutColTotals := cuts.2.1.2.2.2.2.1
  let cutWeights := cuts.2.1.2.2.2.2.2
  let cutRowEnds := cuts.2.2.1; let cutRowFlat := cuts.2.2.2
  let loadG := buildLoadG ((J, D, nG, hN, hD), loadRes, loads)
  let ctx : LoadColCtx := ((m, J, D, nG), (gEnds, gEdges, bOf, bSz), (flows, loads, coeff))
  let st0 : LoadColState := ((0, 0, 0, 0),
    (Cuts.zeroNatList (m + J), Cuts.zeroNatList (m + J), Cuts.zeroNatList J,
     Cuts.zeroNatList J, Cuts.zeroNatList (2 * m)))
  let stOut := (List.range (J + m)).foldl (loadColStep ctx) st0
  ((m, stOut.2.2.2.2.2),
    ((m, J, L),
     (cutG, cutColCounts, cutColFlat, cutColTotals, cutWeights, gs),
     (loadG, stOut.2.1, stOut.2.2.1, stOut.2.2.2.1, stOut.2.2.2.2.1),
     (cutRowEnds, cutRowFlat)))

private abbrev M1A :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List Parts) ×
  ((List Parts × List ℕ × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ) ×
   (List ℕ × List (ℕ × Parts)))

private abbrev M1B :=
  (ℕ × ℕ × ℕ) × List ℕ × List Parts ×
  ((List Parts × List ℕ × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ) ×
   (List ℕ × List (ℕ × Parts)))

set_option maxHeartbeats 1200000 in
-- routing arrays across loadG and loadColFoldRegion
noncomputable def buildMatrixPass1Region : VerifiedRegion buildMatrixPass1 :=
  let s1 := verified_action(fun x : MatrixIn =>
    let sc := x.1
    ((((sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1),
       x.2.2.2.1, x.2.2.1.2.1)),
     (sc, x.2.1, (x.2.2.1.1, x.2.2.1.2.2), x.2.2.2.2)))
  let s2 := s1.thenDo (loadGRegion.first M1A)
  let s3 := s2.thenDo (verified_action(fun y : (LoadGIn × List Parts) × M1A =>
    let a := y.2
    let sc := a.1
    let ctx := ((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1),
      (a.2.1.2.1, a.2.1.2.2.1, a.2.1.2.2.2.1, a.2.1.2.2.2.2),
      (a.2.2.1.1, y.1.1.2.2, a.2.2.1.2))
    let keep := ((sc.1, sc.2.1, sc.2.2.2.2.2.2), a.2.1.1, y.1.2, a.2.2.2)
    (sc.1 + sc.2.1, (ctx, keep))))
  let s4 := s3.thenDo (Cuts.zeroNatRegion.first (LoadColCtx × M1B))
  let s5 := s4.thenDo (verified_action(fun y : (ℕ × List ℕ) × (LoadColCtx × M1B) =>
    (y.1.1, (y.1.2, y.2))))
  let s6 := s5.thenDo (Cuts.zeroNatRegion.first (List ℕ × LoadColCtx × M1B))
  let s7 := s6.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × LoadColCtx × M1B) =>
    (y.2.2.1.1.2.1, (y.2.1, y.1.2, y.2.2))))
  let s8 := s7.thenDo (Cuts.zeroNatRegion.first (List ℕ × List ℕ × LoadColCtx × M1B))
  let s9 := s8.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × (List ℕ × List ℕ × LoadColCtx × M1B) =>
    (y.1.1, (y.2.1, y.2.2.1, y.1.2, y.2.2.2))))
  let s10 := s9.thenDo (Cuts.zeroNatRegion.first (List ℕ × List ℕ × List ℕ × LoadColCtx × M1B))
  let s11 := s10.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × LoadColCtx × M1B) =>
    (2 * y.2.2.2.2.1.1.1, (y.2.1, y.2.2.1, y.2.2.2.1, y.1.2, y.2.2.2.2))))
  let s12 := s11.thenDo (Cuts.zeroNatRegion.first
    (List ℕ × List ℕ × List ℕ × List ℕ × LoadColCtx × M1B))
  let s13 := s12.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × LoadColCtx × M1B) =>
    ((y.2.2.2.2.2.1, ((0, 0, 0, 0), (y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.1.2))),
     y.2.2.2.2.2.2)))
  let s14 := s13.thenDo (loadColFoldRegion.first M1B)
  (s14.thenDo (verified_action(fun y : (LoadColCtx × LoadColState) × M1B =>
    let k := y.2
    let st := y.1.2.2
    let c1 := k.2.2.2.1
    let c2 := k.2.2.2.2
    ((k.1.1, st.2.2.2.2),
      (k.1,
       (c1.1, c1.2.1, c1.2.2.2.1, c1.2.2.2.2.1, c1.2.2.2.2.2, k.2.1),
       (k.2.2.1, st.1, st.2.1, st.2.2.1, st.2.2.2.1), c2))))).congr (fun _ => rfl)

private abbrev M2In :=
  List Parts ×
  ((ℕ × ℕ × ℕ) ×
   (List Parts × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ × List ℕ) ×
   (List Parts × List ℕ × List ℕ × List ℕ × List ℕ) ×
   (List ℕ × List (ℕ × Parts)))

def buildMatrixConcat (y : M2In) : MatrixOut :=
  let flv := y.1
  let d := y.2
  let m := d.1.1; let J := d.1.2.1; let L := d.1.2.2
  let cutG := d.2.1.1; let cutColCounts := d.2.1.2.1
  let cutColFlat := d.2.1.2.2.1; let cutColTotals := d.2.1.2.2.2.1
  let cutWeights := d.2.1.2.2.2.2.1; let gs := d.2.1.2.2.2.2.2
  let loadG := d.2.2.1.1; let loadKeys := d.2.2.1.2.1
  let loadMasses := d.2.2.1.2.2.1; let loadTotals := d.2.2.1.2.2.2.1
  let loadWeights := d.2.2.1.2.2.2.2
  let cutRowEnds := d.2.2.2.1; let cutRowFlat := d.2.2.2.2
  let pCols := priceColsList ((L, J), (cutG, loadG), (cutColTotals, loadTotals))
  let wts := concatNat ((L, J), cutWeights, loadWeights)
  let cLens := concatColLens ((L, J), cutColCounts, gs)
  let cutNnz := cutColFlat.length
  let fKeys := flatKeysList ((cutNnz, m + J), cutColFlat, loadKeys)
  let fMasses := flatMassesList ((cutNnz, m + J), cutColFlat, loadMasses)
  ((pCols, wts), (cLens, fKeys, fMasses), (cutRowEnds, cutRowFlat, flv))

set_option maxHeartbeats 1200000 in
-- routing arrays through the 5 linear concatenation fills
noncomputable def buildMatrixConcatRegion : VerifiedRegion buildMatrixConcat :=
  let s1 := verified_action(fun y : M2In =>
    let d := y.2
    let c := d.2.1
    let l := d.2.2.1
    (((d.1.2.2, d.1.2.1), (c.1, l.1), (c.2.2.2.1, l.2.2.2.1)),
     (d.1, c.2.1, c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2,
       l.2.1, l.2.2.1, l.2.2.2.2, d.2.2.2, y.1)))
  let s2 := s1.thenDo (priceColsRegion.first
    ((ℕ × ℕ × ℕ) × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ ×
     List ℕ × List ℕ × List ℕ × (List ℕ × List (ℕ × Parts)) × List Parts))
  let s3 := s2.thenDo (verified_action(fun y :
      (PriceColsIn × List Storage.Column) ×
      ((ℕ × ℕ × ℕ) × List ℕ × List (ℕ × Parts) × List ℕ × List ℕ ×
       List ℕ × List ℕ × List ℕ × (List ℕ × List (ℕ × Parts)) × List Parts) =>
    let k := y.2
    (((k.1.2.2, k.1.2.1), k.2.2.2.1, k.2.2.2.2.2.2.2.1),
     (k.1, y.1.2, k.2.1, k.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1,
       k.2.2.2.2.2.2.2.2))))
  let s4 := s3.thenDo (concatNatRegion.first
    ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List (ℕ × Parts) × List ℕ ×
     List ℕ × List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)))
  let s5 := s4.thenDo (verified_action(fun y :
      (ConcatNatIn × List ℕ) ×
      ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List (ℕ × Parts) × List ℕ ×
       List ℕ × List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)) =>
    let k := y.2
    (((k.1.2.2, k.1.2.1), k.2.2.1, k.2.2.2.2.1),
     (k.1, k.2.1, y.1.2, k.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2))))
  let s6 := s5.thenDo (colLensRegion.first
    ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List (ℕ × Parts) ×
     List ℕ × List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)))
  let s7 := s6.thenDo (verified_action(fun y :
      (ConcatNatIn × List ℕ) ×
      ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List (ℕ × Parts) ×
       List ℕ × List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)) =>
    let k := y.2
    let cutNnz := k.2.2.2.1.length
    (((cutNnz, k.1.1 + k.1.2.1), k.2.2.2.1, k.2.2.2.2.1),
     (k.1, k.2.1, k.2.2.1, y.1.2, k.2.2.2.2.2.1, k.2.2.2.2.2.2))))
  let s8 := s7.thenDo (flatKeysRegion.first
    ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List ℕ ×
     List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)))
  let s9 := s8.thenDo (verified_action(fun y :
      (FlatEntriesIn × List ℕ) ×
      ((ℕ × ℕ × ℕ) × List Storage.Column × List ℕ × List ℕ ×
       List ℕ × ((List ℕ × List (ℕ × Parts)) × List Parts)) =>
    let k := y.2
    (((y.1.1.1.1, y.1.1.1.2), y.1.1.2.1, k.2.2.2.2.1),
     (k.2.1, k.2.2.1, k.2.2.2.1, y.1.2, k.2.2.2.2.2))))
  let s10 := s9.thenDo (flatMassesRegion.first
    (List Storage.Column × List ℕ × List ℕ × List ℕ ×
     ((List ℕ × List (ℕ × Parts)) × List Parts)))
  (s10.thenDo (verified_action(fun y :
      (FlatEntriesIn × List ℕ) ×
      (List Storage.Column × List ℕ × List ℕ × List ℕ ×
       ((List ℕ × List (ℕ × Parts)) × List Parts)) =>
    let k := y.2
    ((k.1, k.2.1), (k.2.2.1, k.2.2.2.1, y.1.2),
      (k.2.2.2.2.1.1, k.2.2.2.2.1.2, k.2.2.2.2.2))))).congr (fun _ => rfl)

def buildMatrix (x : MatrixIn) : MatrixOut :=
  buildMatrixConcat
    (unpackParts (buildMatrixPass1 x).1.1 (buildMatrixPass1 x).1.2, (buildMatrixPass1 x).2)

noncomputable def buildMatrixRegion : VerifiedRegion buildMatrix :=
  (Lift.castRowsRegion buildMatrixPass1Region
    (fun x => unpackParts (buildMatrixPass1 x).1.1 (buildMatrixPass1 x).1.2)
    (fun x => by
      apply rows_unpackParts
      unfold buildMatrixPass1
      dsimp only
      rw [loadColStep_flv_len]
      simp [Cuts.zeroNatList])).thenDo buildMatrixConcatRegion

/-- Linear cost bound for `buildMatrixRegion`. -/
theorem buildMatrixRegion_cost (x : MatrixIn) :
    let m := x.1.1
    let J := x.1.2.1
    let L := x.1.2.2.2.2.2.2
    let cutNnz := x.2.2.2.2.1.2.2.2.1.length
    buildMatrixRegion.plan.cost x ≤
      24 * m + 42 * J + 16 * L + 7 * cutNnz + 90 := by
  intro m J L cutNnz
  have hp1 : buildMatrixPass1Region.plan.cost x ≤ 16 * m + 19 * J + 35 := by
    change 1 + (3 * J + 4) + 1 + (3 * (m + J) + 4) + 1 + (3 * (m + J) + 4) +
      1 + (3 * J + 4) + 1 + (3 * J + 4) + 1 + (3 * (2 * m) + 4) +
      1 + (4 * (J + m) + 3) + 1 ≤ _
    omega
  have hp2 : buildMatrixConcatRegion.plan.cost
      (unpackParts (buildMatrixPass1 x).1.1 (buildMatrixPass1 x).1.2, (buildMatrixPass1 x).2) ≤
      7 * m + 22 * J + 16 * L + 7 * cutNnz + 50 := by
    change 1 + ((3 * (3 * (L + J)) + 4 + 1) + 1) + 1 + (3 * (L + J) + 4) +
      1 + (3 * (L + J) + 4) + 1 + (3 * (cutNnz + (m + J)) + 4) +
      1 + (3 * (cutNnz + (m + J)) + 4) + 1 ≤ _
    omega
  change (buildMatrixPass1Region.plan.cost x + 1) +
    buildMatrixConcatRegion.plan.cost _ ≤ _
  dsimp only
  omega

end BlockFlow.Word.Setup.Matrix
