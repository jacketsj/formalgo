import BlockFlow.Word.Setup.Lift
import BlockFlow.Word.Setup.Arith
import BlockFlow.Word.Setup.Bucket
import BlockFlow.Word.BlockStep.Defs

/-!
# Setup Stage A + B: bucketing edges/loads and building `CtxMember` rows

Given `(static, point, stage)`:
* Stage A buckets edges `0 .. m-1` by `group` into `0 .. J-1` (`groupSize`, `groupEnds`,
  `groupEdges`) and loads `0 .. J-1` by `block` into `0 .. K-1` (`blockSize`, `blockEnds`,
  `blockLoads`, `loadSlot`).
* Stage B tabulates the `2*m + J` `CtxMember` rows in ascending coordinate order per block
  (flows `0..m-1`, slacks `m..2m-1`, loads ordered by `blockLoads`), with segment ends
  `memberEnds` of length `2*m + K`, lifted via `Lift.liftRowsRegion` with zero macro
  overhead on `List CtxMember`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Blocks

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Word.BlockStep BlockFlow.Word.Exit.Pass BlockFlow.Word.Trial.HeadCopy
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

abbrev StaticWords := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ × (List ℕ × List ℕ) ×
  (ℕ × List Parts × List Parts × List Parts)

abbrev PointWords := ℕ × (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts)

abbrev StageWords := (ℕ × ℕ) × List (ℕ × ℕ)

/-- `(static, point, stage)`. -/
abbrev Input := StaticWords × PointWords × StageWords

/-- `((groupSize, (groupEnds, groupEdges)), (blockSize, (blockEnds, blockLoads), loadSlot),
(memberEnds, memberFlat))`. -/
abbrev Output :=
  (List ℕ × (List ℕ × List ℕ)) ×
  (List ℕ × (List ℕ × List ℕ) × List ℕ) ×
  (List ℕ × List CtxMember)

/-- Narrow tuple of exactly the fields read when constructing `CtxMember` rows. -/
abbrev RowInput :=
  (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List Parts ×
  (List ℕ × List ℕ × List ℕ) × (List Parts × List Parts × List Parts) ×
  List (ℕ × ℕ) × List ℕ × List ℕ

def toRowInput (x : Input) (groupSize blockLoads : List ℕ) : RowInput :=
  ((x.1.1.2.1, x.1.2.2.2.2.1, x.2.1.1),
   x.1.2.1, x.1.2.2.2.2.2.1, x.2.1.2.1, x.2.1.2.2, x.2.2.2, groupSize, blockLoads)

/-! ## Pure definitions -/

def edgeGroups (edges : List (ℕ × ℕ × ℕ)) : List ℕ :=
  (List.range edges.length).map fun e => (Coordinates.read edges e).2.2

def memberEnds (m : ℕ) (blockEnds : List ℕ) : List ℕ :=
  (List.range (m + m + blockEnds.length)).map fun i =>
    if i < m + m then i + 1 else m + m + Coordinates.read blockEnds (i - (m + m))

def flowMemberR (r : RowInput) (e : ℕ) : CtxMember :=
  let D := r.1.2.1
  let S := r.1.2.2
  let ed := Coordinates.read r.2.1 e
  let ybH := Coordinates.read r.2.2.2.2.1.1 ed.2.1
  let ybT := Coordinates.read r.2.2.2.2.1.1 ed.1
  let yc := Coordinates.read r.2.2.2.2.1.2.1 e
  let yl := Coordinates.read r.2.2.2.2.1.2.2 ed.2.2
  let cf := Coordinates.read r.2.2.1 e
  let p1 := D * (ybH.1 + ybT.2 + yc.1) + (cf.1 * yl.2 + cf.2 * yl.1)
  let p2 := D * (ybH.2 + ybT.1 + yc.2) + (cf.1 * yl.1 + cf.2 * yl.2)
  let lc := Coordinates.read r.2.2.2.2.2.1 e
  (e, ((Coordinates.read r.2.2.2.1.1 e, 0), S), ((lc.1, 0), lc.2),
    normRatio (p1, p2) (S * D), ((1, 0), 1))

def slackMemberR (r : RowInput) (e : ℕ) : CtxMember :=
  let m := r.1.1
  let S := r.1.2.2
  let lc := Coordinates.read r.2.2.2.2.2.1 (m + e)
  (m + e, ((Coordinates.read r.2.2.2.1.2.1 e, 0), S), ((lc.1, 0), lc.2),
    normRatio (Coordinates.read r.2.2.2.2.1.2.1 e) S, ((1, 0), 1))

def loadMemberR (r : RowInput) (j : ℕ) : CtxMember :=
  let m := r.1.1
  let S := r.1.2.2
  let coord := m + m + j
  let lc := Coordinates.read r.2.2.2.2.2.1 coord
  (coord, ((Coordinates.read r.2.2.2.1.2.2 j, 0), S), ((lc.1, 0), lc.2),
    normRatio (Coordinates.read r.2.2.2.2.1.2.2 j) S,
    ((Coordinates.read r.2.2.2.2.2.2.1 j, 0), 1))

def memberRowEntry (r : RowInput) (idx : ℕ) : CtxMember :=
  let m := r.1.1
  if idx < m then
    flowMemberR r idx
  else if idx < m + m then
    slackMemberR r (idx - m)
  else
    loadMemberR r (Coordinates.read r.2.2.2.2.2.2.2 (idx - (m + m)))

def memberRowCount (r : RowInput) : ℕ :=
  r.1.1 + r.1.1 + r.2.2.2.2.2.2.2.length

def memberRows (r : RowInput) : List CtxMember :=
  (List.range (memberRowCount r)).map (memberRowEntry r)

def ctxMemberWord (c : CtxMember) (s : ℕ) : ℕ :=
  if s = 0 then c.1
  else if s = 1 then c.2.1.1.1
  else if s = 2 then c.2.1.1.2
  else if s = 3 then c.2.1.2
  else if s = 4 then c.2.2.1.1.1
  else if s = 5 then c.2.2.1.1.2
  else if s = 6 then c.2.2.1.2
  else if s = 7 then c.2.2.2.1.1.1
  else if s = 8 then c.2.2.2.1.1.2
  else if s = 9 then c.2.2.2.1.2
  else if s = 10 then c.2.2.2.2.1.1
  else if s = 11 then c.2.2.2.2.1.2
  else c.2.2.2.2.2

def memberFlatWord (r : RowInput) (k : ℕ) : ℕ :=
  ctxMemberWord (memberRowEntry r (k / 13)) (k % 13)

def buildBlocks (x : Input) : Output :=
  let m := x.1.1.2.1
  let J := x.1.1.2.2.1
  let K := x.1.1.2.2.2
  let gb := bucketIndices J (edgeGroups x.1.2.1)
  let bb := bucketIndices K x.1.2.2.1
  let ends := memberEnds m bb.2.1
  let rows := memberRows (toRowInput x gb.1 bb.2.2.1)
  ((gb.1, (gb.2.1, gb.2.2.1)), (bb.1, (bb.2.1, bb.2.2.1), bb.2.2.2), (ends, rows))

/-! ## Raw encoding lemma for `CtxMember` -/

private theorem words_ctxMember_eq (c : CtxMember) :
    MachineKit.Control.words c =
      [c.1, c.2.1.1.1, c.2.1.1.2, c.2.1.2, c.2.2.1.1.1, c.2.2.1.1.2, c.2.2.1.2,
       c.2.2.2.1.1.1, c.2.2.2.1.1.2, c.2.2.2.1.2, c.2.2.2.2.1.1, c.2.2.2.2.1.2, c.2.2.2.2.2] := by
  rfl

private theorem memberFlatWord_eq_rows (r : RowInput) :
    (memberRowCount r, (List.range (13 * memberRowCount r)).map (memberFlatWord r)) =
      MachineKit.Control.rows (memberRows r) := by
  unfold MachineKit.Control.rows memberRows
  simp only [List.length_map, List.length_range]
  congr 1
  refine flatMap_words_eq_range 13 (memberRowCount r) (by decide)
    (memberRowEntry r) (memberFlatWord r) (fun _ _ => rfl) (fun i _ s hs => ?_)
  unfold memberFlatWord
  have hdiv : (13 * i + s) / 13 = i := by omega
  have hmod : (13 * i + s) % 13 = s := by omega
  rw [hdiv, hmod]
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨
      s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

/-! ## Compiled regions -/

def edgeGroupsWork (edges : List (ℕ × ℕ × ℕ)) : ℕ := 3 * edges.length + 4
instance : Growth edgeGroupsWork := by unfold edgeGroupsWork; infer_instance

noncomputable def edgeGroupsRegion :
    VerifiedRegion (fun edges : List (ℕ × ℕ × ℕ) => (edges, edgeGroups edges)) :=
  verified_bounded(
    Algorithm.fillRows (fun edges : List (ℕ × ℕ × ℕ) => edges.length)
      (fun edges e => (Coordinates.read edges e).2.2),
    edgeGroupsWork,
    fill_cost (fun edges : List (ℕ × ℕ × ℕ) => edges.length)
      (fun edges e => (Coordinates.read edges e).2.2))

def memberEndsWork (z : ℕ × List ℕ) : ℕ := 3 * (z.1 + z.1 + z.2.length) + 4
instance : Growth memberEndsWork := by unfold memberEndsWork; infer_instance

noncomputable def memberEndsRegion :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, memberEnds z.1 z.2)) :=
  verified_bounded(
    Algorithm.fillRows (fun z : ℕ × List ℕ => z.1 + z.1 + z.2.length)
      (fun z i => if i < z.1 + z.1 then i + 1 else z.1 + z.1 + Coordinates.read z.2 (i - (z.1 + z.1))),
    memberEndsWork,
    fill_cost (fun z : ℕ × List ℕ => z.1 + z.1 + z.2.length)
      (fun z i => if i < z.1 + z.1 then i + 1 else z.1 + z.1 + Coordinates.read z.2 (i - (z.1 + z.1))))

def memberRawWork (r : RowInput) : ℕ := 3 * (13 * memberRowCount r) + 4
instance : Growth memberRawWork := by unfold memberRawWork memberRowCount; infer_instance

noncomputable def memberRawFillRegion :
    VerifiedRegion (fun r : RowInput =>
      (r, (List.range (13 * memberRowCount r)).map (memberFlatWord r))) :=
  verified_bounded(
    Algorithm.fillRows (fun r : RowInput => 13 * memberRowCount r) memberFlatWord,
    memberRawWork,
    fill_cost (fun r : RowInput => 13 * memberRowCount r) memberFlatWord)

noncomputable def memberRowsRawRegion :
    VerifiedRegion (fun r : RowInput => (r, MachineKit.Control.rows (memberRows r))) :=
  (memberRawFillRegion.thenDo (verified_action(fun y : RowInput × List ℕ =>
    (y.1, (memberRowCount y.1, y.2))))).congr (fun r => by
      dsimp only
      rw [memberFlatWord_eq_rows])

noncomputable def memberRowsRegion :
    VerifiedRegion (fun r : RowInput => (r, memberRows r)) :=
  liftRowsRegion memberRows memberRowsRawRegion

theorem memberRowsRegion_cost (r : RowInput) :
    memberRowsRegion.plan.cost r = 39 * memberRowCount r + 6 := by
  change (3 * (13 * memberRowCount r) + 4) + 1 + 1 = _
  omega

/-- Auxiliary unpacked state for routing without aliasing any array. -/
private abbrev Rest1 :=
  (ℕ × ℕ × ℕ × ℕ) × List ℕ × (List ℕ × List ℕ) ×
  (ℕ × List Parts × List Parts × List Parts) × PointWords × StageWords

private abbrev Rest2 :=
  (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
  (ℕ × List Parts × List Parts × List Parts) × PointWords × StageWords ×
  (List ℕ × (List ℕ × List ℕ))

private abbrev Rest3 :=
  Input × (List ℕ × (List ℕ × List ℕ)) × (List ℕ × List ℕ × List ℕ)

private abbrev Untouched :=
  (ℕ × ℕ × ℕ × ℕ) × List ℕ × (List ℕ × List ℕ) × (List Parts × List Parts) × (ℕ × ℕ) ×
  (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ) × List ℕ

noncomputable def buildBlocksRegion :
    VerifiedRegion (fun x : Input => (x, buildBlocks x)) :=
  let s1 := verified_action(fun x : Input =>
    (x.1.2.1, ((x.1.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2, x.2.1, x.2.2) : Rest1)))
  let s2 := s1.thenDo (edgeGroupsRegion.first Rest1)
  let s3 := s2.thenDo (verified_action(fun y : (List (ℕ × ℕ × ℕ) × List ℕ) × Rest1 =>
    ((y.2.1.2.2.1, y.1.2),
      (((y.2.1, y.1.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1),
        y.2.2.2.2.2.1, y.2.2.2.2.2.2) : Input))))
  let s4 := s3.thenDo (bucketIndicesRegion.first Input)
  let s5 := s4.thenDo (verified_action(fun y :
      ((ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) × Input =>
    ((y.2.1.1.2.2.2, y.2.1.2.2.1),
      ((y.2.1.1, y.2.1.2.1, y.2.1.2.2.2.1, y.2.1.2.2.2.2, y.2.2.1, y.2.2.2,
        (y.1.2.1, (y.1.2.2.1, y.1.2.2.2.1))) : Rest2))))
  let s6 := s5.thenDo (bucketIndicesRegion.first Rest2)
  let s7 := s6.thenDo (verified_action(fun y :
      ((ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)) × Rest2 =>
    ((y.2.1.2.1, y.1.2.2.1),
      ((((y.2.1, y.2.2.1, y.1.1.2, y.2.2.2.1, y.2.2.2.2.1),
         y.2.2.2.2.2.1, y.2.2.2.2.2.2.1),
        y.2.2.2.2.2.2.2, (y.1.2.1, y.1.2.2.2.1, y.1.2.2.2.2)) : Rest3))))
  let s8 := s7.thenDo (memberEndsRegion.first Rest3)
  let s9 := s8.thenDo (verified_action(fun y : ((ℕ × List ℕ) × List ℕ) × Rest3 =>
    let x := y.2.1
    let gb := y.2.2.1
    let bb := y.2.2.2
    ((((x.1.1.2.1, x.1.2.2.2.2.1, x.2.1.1),
       x.1.2.1, x.1.2.2.2.2.2.1, x.2.1.2.1, x.2.1.2.2, x.2.2.2, gb.1, bb.2.1) : RowInput),
     ((x.1.1, x.1.2.2.1, x.1.2.2.2.1, (x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2), x.2.2.1,
       gb.2, (bb.1, y.1.1.2, bb.2.2), y.1.2) : Untouched))))
  let s10 := s9.thenDo (memberRowsRegion.first Untouched)
  (s10.thenDo (verified_action(fun y : (RowInput × List CtxMember) × Untouched =>
    let r := y.1.1
    let u := y.2
    let st : StaticWords := (u.1, r.2.1, u.2.1, u.2.2.1,
      (r.1.2.1, r.2.2.1, u.2.2.2.1.1, u.2.2.2.1.2))
    let pt : PointWords := (r.1.2.2, r.2.2.2.1, r.2.2.2.2.1)
    let sg : StageWords := (u.2.2.2.2.1, r.2.2.2.2.2.1)
    let gb := (r.2.2.2.2.2.2.1, u.2.2.2.2.2.1)
    let bb := (u.2.2.2.2.2.2.1.1, (u.2.2.2.2.2.2.1.2.1, r.2.2.2.2.2.2.2), u.2.2.2.2.2.2.1.2.2)
    ((st, pt, sg), (gb, bb, (u.2.2.2.2.2.2.2, y.1.2)))))).congr (fun _ => rfl)

theorem buildBlocksRegion_cost (x : Input)
    (hm : x.1.2.1.length = x.1.1.2.1) (hJ : x.1.2.2.1.length = x.1.1.2.2.1) :
    let m := x.1.1.2.1
    let J := x.1.1.2.2.1
    let K := x.1.1.2.2.2
    buildBlocksRegion.plan.cost x ≤ 105 * m + 72 * J + 20 * K + 125 := by
  intro m J K
  have h1 : (edgeGroups x.1.2.1).length = m := by simp [edgeGroups, hm, m]
  have h2 := bucketIndicesRegion_cost J (edgeGroups x.1.2.1)
  rw [h1] at h2
  have h3 := bucketIndicesRegion_cost K x.1.2.2.1
  rw [hJ] at h3
  have hbb_ends : (bucketIndices K x.1.2.2.1).2.1.length = K := by
    unfold bucketIndices
    dsimp only
    have hp := (prefixStartsEnds_spec (countKeys K x.1.2.2.1)).2.1
    have hc : (countKeys K x.1.2.2.1).length = K := by
      unfold countKeys
      have aux : ∀ (l : List ℕ) (acc : List ℕ),
          (l.foldl (countKeysStep x.1.2.2.1) acc).length = acc.length := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro acc; rw [List.foldl_cons, ih]; simp [countKeysStep]
      rw [aux]
      simp
    exact hp.trans hc
  have hbb_flat : (bucketIndices K x.1.2.2.1).2.2.1.length = J := by
    unfold bucketIndices
    dsimp only
    have aux : ∀ (l : List ℕ) (st : List ℕ × List ℕ × List ℕ),
        (l.foldl (scatterIdxStep x.1.2.2.1) st).2.1.length = st.2.1.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro st; rw [List.foldl_cons, ih]; simp [scatterIdxStep]
    rw [aux]
    simp [hJ, J]
  have h4 := memberRowsRegion_cost
    (toRowInput x (bucketIndices J (edgeGroups x.1.2.1)).1 (bucketIndices K x.1.2.2.1).2.2.1)
  have hcnt : memberRowCount
      (toRowInput x (bucketIndices J (edgeGroups x.1.2.1)).1 (bucketIndices K x.1.2.2.1).2.2.1) =
      m + m + J := by
    simp [memberRowCount, toRowInput, hbb_flat, m]
  rw [hcnt] at h4
  change 1 + (3 * x.1.2.1.length + 4) + 1 +
    bucketIndicesRegion.plan.cost (J, edgeGroups x.1.2.1) + 1 +
    bucketIndicesRegion.plan.cost (K, x.1.2.2.1) + 1 +
    (3 * (m + m + (bucketIndices K x.1.2.2.1).2.1.length) + 4) + 1 +
    memberRowsRegion.plan.cost
      (toRowInput x (bucketIndices J (edgeGroups x.1.2.1)).1 (bucketIndices K x.1.2.2.1).2.2.1) +
    1 ≤ _
  rw [hm, hbb_ends]
  omega

/-! ## Structural & arithmetic specifications -/

theorem memberEnds_length (m : ℕ) (blockEnds : List ℕ) :
    (memberEnds m blockEnds).length = m + m + blockEnds.length := by
  simp [memberEnds]

theorem memberRows_length (r : RowInput) :
    (memberRows r).length = memberRowCount r := by
  simp [memberRows]

theorem memberRows_slice_flow (r : RowInput) (blockEnds : List ℕ)
    (e : ℕ) (he : e < r.1.1) :
    let m := r.1.1
    Segments.slice (memberEnds m blockEnds, memberRows r) e = [flowMemberR r e] := by
  intro m
  have hlen : (memberRows r).length = m + m + r.2.2.2.2.2.2.2.length := by
    simp [memberRows, memberRowCount, m]
  have hstop : Segments.stop (A := CtxMember) (memberEnds m blockEnds, memberRows r) e = e + 1 := by
    unfold Segments.stop memberEnds
    have hlt : e < m + m + blockEnds.length := by omega
    simp [Coordinates.read, List.getElem?_range hlt, show e < m + m by omega]
  have hstart : Segments.start (A := CtxMember) (memberEnds m blockEnds, memberRows r) e = e := by
    cases e with
    | zero => rfl
    | succ e' =>
      unfold Segments.start Segments.stop memberEnds
      have hlt : e' < m + m + blockEnds.length := by omega
      simp [Coordinates.read, List.getElem?_range hlt, show e' < m + m by omega]
  have hrl : Segments.rowLength (memberEnds m blockEnds, memberRows r) e = 1 := by
    unfold Segments.rowLength Segments.size
    rw [hstop, hstart, hlen, Nat.min_eq_left (by omega)]
    omega
  rw [Segments.slice_eq_items]
  apply List.ext_getElem
  · simp [IndexView.length_items, Segments.rowView_length, hrl]
  · intro idx hr1 hr2
    have hr0 : idx = 0 := by simp at hr2; omega
    subst hr0
    rw [IndexView.getElem_items]
    simp only [Segments.rowView_get, Segments.entry, hrl, Nat.zero_lt_one, ↓reduceIte, hstart,
      Nat.add_zero, List.getElem_singleton]
    unfold memberRows
    have hlt : e < memberRowCount r := by unfold memberRowCount; omega
    rw [List.getElem?_map, List.getElem?_range hlt]
    simp [memberRowEntry, he]

theorem memberRows_slice_slack (r : RowInput) (blockEnds : List ℕ)
    (e : ℕ) (he : e < r.1.1) :
    let m := r.1.1
    Segments.slice (memberEnds m blockEnds, memberRows r) (m + e) = [slackMemberR r e] := by
  intro m
  have hlen : (memberRows r).length = m + m + r.2.2.2.2.2.2.2.length := by
    simp [memberRows, memberRowCount, m]
  have hstop : Segments.stop (A := CtxMember)
      (memberEnds m blockEnds, memberRows r) (m + e) = m + e + 1 := by
    unfold Segments.stop memberEnds
    have hlt : m + e < m + m + blockEnds.length := by omega
    simp [Coordinates.read, List.getElem?_range hlt, show m + e < m + m by omega]
  have hstart : Segments.start (A := CtxMember)
      (memberEnds m blockEnds, memberRows r) (m + e) = m + e := by
    cases hme : m + e with
    | zero => omega
    | succ k =>
      unfold Segments.start Segments.stop memberEnds
      have hlt : k < m + m + blockEnds.length := by omega
      have hlt2 : k < m + m := by omega
      simp [Coordinates.read, List.getElem?_range hlt, hlt2]
  have hrl : Segments.rowLength (memberEnds m blockEnds, memberRows r) (m + e) = 1 := by
    unfold Segments.rowLength Segments.size
    rw [hstop, hstart, hlen, Nat.min_eq_left (by omega)]
    omega
  rw [Segments.slice_eq_items]
  apply List.ext_getElem
  · simp [IndexView.length_items, Segments.rowView_length, hrl]
  · intro idx hr1 hr2
    have hr0 : idx = 0 := by simp at hr2; omega
    subst hr0
    rw [IndexView.getElem_items]
    simp only [Segments.rowView_get, Segments.entry, hrl, Nat.zero_lt_one, ↓reduceIte, hstart,
      Nat.add_zero, List.getElem_singleton]
    unfold memberRows
    have hlt : m + e < memberRowCount r := by unfold memberRowCount; omega
    have hnot : ¬(m + e < r.1.1) := by omega
    have hlt2 : m + e < r.1.1 + r.1.1 := by omega
    rw [List.getElem?_map, List.getElem?_range hlt]
    simp [memberRowEntry, hnot, hlt2, m]

theorem memberRows_slice_cost (r : RowInput) (blockEnds : List ℕ)
    (B : ℕ) (hB : B < blockEnds.length)
    (hstop_le : Coordinates.read blockEnds B ≤ r.2.2.2.2.2.2.2.length)
    (hstart_le : ∀ b < blockEnds.length, b < B →
      Coordinates.read blockEnds b ≤ Coordinates.read blockEnds B) :
    let m := r.1.1
    Segments.slice (memberEnds m blockEnds, memberRows r) (m + m + B) =
      (Segments.slice (blockEnds, r.2.2.2.2.2.2.2) B).map (loadMemberR r) := by
  intro m
  set blockLoads := r.2.2.2.2.2.2.2
  have hlen : (memberRows r).length = m + m + blockLoads.length := by
    simp [memberRows, memberRowCount, m, blockLoads]
  have hstop : Segments.stop (A := CtxMember)
      (memberEnds m blockEnds, memberRows r) (m + m + B) =
      m + m + Segments.stop (A := ℕ) (blockEnds, blockLoads) B := by
    unfold Segments.stop memberEnds
    have hlt : m + m + B < m + m + blockEnds.length := by omega
    have hnot : ¬(m + m + B < m + m) := by omega
    simp [Coordinates.read, List.getElem?_range hlt, hnot]
  have hstart : Segments.start (A := CtxMember)
      (memberEnds m blockEnds, memberRows r) (m + m + B) =
      m + m + Segments.start (A := ℕ) (blockEnds, blockLoads) B := by
    cases B with
    | zero =>
      simp only [Nat.add_zero, Segments.start]
      cases hm : m + m with
      | zero => rfl
      | succ k =>
        unfold Segments.stop memberEnds
        have hlt : k < m + m + blockEnds.length := by omega
        have hlt2 : k < m + m := by omega
        simp [Coordinates.read, List.getElem?_range hlt, hlt2]
    | succ B' =>
      have heq : m + m + (B' + 1) = (m + m + B') + 1 := by omega
      rw [heq]
      unfold Segments.start Segments.stop memberEnds
      have hlt : m + m + B' < m + m + blockEnds.length := by omega
      have hnot : ¬(m + m + B' < m + m) := by omega
      simp [Coordinates.read, List.getElem?_range hlt, hnot]
  have hrl_b : Segments.rowLength (blockEnds, blockLoads) B =
      Segments.stop (A := ℕ) (blockEnds, blockLoads) B -
        Segments.start (A := ℕ) (blockEnds, blockLoads) B := by
    unfold Segments.rowLength Segments.size
    exact Nat.min_eq_left (Nat.sub_le_sub_right hstop_le _)
  have hrl : Segments.rowLength (memberEnds m blockEnds, memberRows r) (m + m + B) =
      Segments.rowLength (blockEnds, blockLoads) B := by
    rw [hrl_b]
    unfold Segments.rowLength Segments.size
    rw [hstop, hstart, hlen]
    have hsub1 : m + m + Segments.stop (A := ℕ) (blockEnds, blockLoads) B -
        (m + m + Segments.start (A := ℕ) (blockEnds, blockLoads) B) =
        Segments.stop (A := ℕ) (blockEnds, blockLoads) B -
          Segments.start (A := ℕ) (blockEnds, blockLoads) B := by omega
    have hsub2 : m + m + blockLoads.length -
        (m + m + Segments.start (A := ℕ) (blockEnds, blockLoads) B) =
        blockLoads.length - Segments.start (A := ℕ) (blockEnds, blockLoads) B := by omega
    rw [hsub1, hsub2]
    exact Nat.min_eq_left (Nat.sub_le_sub_right hstop_le _)
  rw [Segments.slice_eq_items, Segments.slice_eq_items]
  apply List.ext_getElem
  · simp [IndexView.length_items, Segments.rowView_length, hrl]
  · intro idx hr1 hr2
    rw [List.getElem_map, IndexView.getElem_items, IndexView.getElem_items]
    simp only [Segments.rowView_get, Segments.entry]
    have hr_b : idx < Segments.rowLength (blockEnds, blockLoads) B := by
      simpa [IndexView.length_items, Segments.rowView_length] using hr2
    have hr_m : idx < Segments.rowLength (memberEnds m blockEnds, memberRows r) (m + m + B) :=
      hrl.symm ▸ hr_b
    rw [if_pos hr_m, if_pos hr_b, hstart]
    have hsb : Segments.start (A := ℕ) (blockEnds, blockLoads) B ≤
        Segments.stop (A := ℕ) (blockEnds, blockLoads) B := by
      cases B with
      | zero => simp [Segments.start]
      | succ B' => exact hstart_le B' (by omega) (by omega)
    have hstop_eq : Segments.stop (A := ℕ) (blockEnds, blockLoads) B ≤ blockLoads.length :=
      hstop_le
    rw [hrl_b] at hr_b
    have hidx_lt : Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx < blockLoads.length := by
      omega
    have hlt_tot : m + m + (Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx) <
        memberRowCount r := by
      unfold memberRowCount
      dsimp only [m, blockLoads] at hidx_lt ⊢
      omega
    have hnot1 : ¬(m + m + (Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx) < r.1.1) := by
      omega
    have hnot2 : ¬(m + m + (Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx) <
        r.1.1 + r.1.1) := by
      omega
    unfold memberRows
    have hadd : m + m + Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx =
        m + m + (Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx) := by omega
    rw [hadd, List.getElem?_map, List.getElem?_range hlt_tot]
    simp only [Option.map_some, Option.getD_some, memberRowEntry, if_neg hnot1, if_neg hnot2]
    have hsub : m + m + (Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx) -
        (r.1.1 + r.1.1) = Segments.start (A := ℕ) (blockEnds, blockLoads) B + idx := by omega
    rw [hsub]
    rfl

/-- Width bound on every `CtxMember` row produced by `memberRows`. -/
theorem memberRowEntry_fits (r : RowInput) (w : ℕ)
    (hD : r.1.2.1 ≤ 2 ^ w)
    (hS : r.1.2.2 ≤ 2 ^ w)
    (hflow : ∀ a ∈ r.2.2.2.1.1, a ≤ 2 ^ w)
    (hslack : ∀ a ∈ r.2.2.2.1.2.1, a ≤ 2 ^ w)
    (hload : ∀ a ∈ r.2.2.2.1.2.2, a ≤ 2 ^ w)
    (hyBal : ∀ p ∈ r.2.2.2.2.1.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hyCap : ∀ p ∈ r.2.2.2.2.1.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hyLoad : ∀ p ∈ r.2.2.2.2.1.2.2, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hcoeff : ∀ p ∈ r.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hlin : ∀ p ∈ r.2.2.2.2.2.1, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w)
    (hgs : ∀ g ∈ r.2.2.2.2.2.2.1, g ≤ 2 ^ w) (idx : ℕ) :
    let row := memberRowEntry r idx
    SignedRatio.Fits row.2.1 (2 * w + 4) ∧
    SignedRatio.Fits row.2.2.1 (2 * w + 4) ∧
    SignedRatio.Fits row.2.2.2.1 (2 * w + 4) ∧
    SignedRatio.Fits row.2.2.2.2 (2 * w + 4) := by
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hmono : 2 ^ w ≤ 2 ^ (2 * w + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hreadNat : ∀ (l : List ℕ) (k : ℕ), (∀ a ∈ l, a ≤ 2 ^ w) →
      Coordinates.read l k ≤ 2 ^ w := by
    intro l k hl
    unfold Coordinates.read
    cases h : l[k]? with
    | none => simp
    | some v => exact hl v (List.mem_of_getElem? h)
  have hreadPair : ∀ (l : List (ℕ × ℕ)) (k : ℕ), (∀ p ∈ l, p.1 ≤ 2 ^ w ∧ p.2 ≤ 2 ^ w) →
      (Coordinates.read l k).1 ≤ 2 ^ w ∧ (Coordinates.read l k).2 ≤ 2 ^ w := by
    intro l k hl
    unfold Coordinates.read
    cases h : l[k]? with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some v => exact hl v (List.mem_of_getElem? h)
  have hposFits : ∀ a b : ℕ, a ≤ 2 ^ w → b ≤ 2 ^ w →
      SignedRatio.Fits (((a, 0), b) : Ratio) (2 * w + 4) := by
    intro a b ha hb
    refine ⟨?_, hb.trans hmono⟩
    change magnitude (a, 0) ≤ 2 ^ (2 * w + 4)
    simp only [magnitude, Nat.add_zero]
    exact ha.trans hmono
  have hpartsFits : ∀ p : Parts, p.1 ≤ 2 ^ w → p.2 ≤ 2 ^ w →
      SignedRatio.Fits (normRatio p r.1.2.2) (2 * w + 4) := by
    intro p hp1 hp2
    apply fits_normRatio
    · have h2 : 2 * 2 ^ w ≤ 2 ^ (2 * w + 4) := by
        have : 2 * 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ, Nat.mul_comm]
        rw [this]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      change p.1 + p.2 ≤ 2 ^ (2 * w + 4)
      omega
    · exact hS.trans hmono
  unfold memberRowEntry
  dsimp only
  split_ifs with h1 h2
  · unfold flowMemberR
    dsimp only
    have hfl := hreadNat r.2.2.2.1.1 idx hflow
    have hlc := hreadPair r.2.2.2.2.2.1 idx hlin
    have hybH := hreadPair r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).2.1 hyBal
    have hybT := hreadPair r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).1 hyBal
    have hyc := hreadPair r.2.2.2.2.1.2.1 idx hyCap
    have hyl := hreadPair r.2.2.2.2.1.2.2 (Coordinates.read r.2.1 idx).2.2 hyLoad
    have hcf := hreadPair r.2.2.1 idx hcoeff
    refine ⟨hposFits _ _ hfl hS, hposFits _ _ hlc.1 hlc.2, ?_, hposFits 1 1 h1le h1le⟩
    apply fits_normRatio
    · have hpow : 10 * (2 ^ w * 2 ^ w) ≤ 2 ^ (2 * w + 4) := by
        have hsq : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add]; ring_nf
        have h16 : 2 ^ (2 * w + 4) = 16 * 2 ^ (2 * w) := by rw [pow_add]; ring
        rw [hsq, h16]; omega
      have ha1 : r.1.2.1 * ((Coordinates.read r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).2.1).1 +
          (Coordinates.read r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).1).2 +
          (Coordinates.read r.2.2.2.2.1.2.1 idx).1) ≤ 2 ^ w * (3 * 2 ^ w) :=
        Nat.mul_le_mul hD (by omega)
      have hb1 : (Coordinates.read r.2.2.1 idx).1 *
          (Coordinates.read r.2.2.2.2.1.2.2 (Coordinates.read r.2.1 idx).2.2).2 ≤
          2 ^ w * 2 ^ w := Nat.mul_le_mul hcf.1 hyl.2
      have hc1 : (Coordinates.read r.2.2.1 idx).2 *
          (Coordinates.read r.2.2.2.2.1.2.2 (Coordinates.read r.2.1 idx).2.2).1 ≤
          2 ^ w * 2 ^ w := Nat.mul_le_mul hcf.2 hyl.1
      have ha2 : r.1.2.1 * ((Coordinates.read r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).2.1).2 +
          (Coordinates.read r.2.2.2.2.1.1 (Coordinates.read r.2.1 idx).1).1 +
          (Coordinates.read r.2.2.2.2.1.2.1 idx).2) ≤ 2 ^ w * (3 * 2 ^ w) :=
        Nat.mul_le_mul hD (by omega)
      have hb2 : (Coordinates.read r.2.2.1 idx).1 *
          (Coordinates.read r.2.2.2.2.1.2.2 (Coordinates.read r.2.1 idx).2.2).1 ≤
          2 ^ w * 2 ^ w := Nat.mul_le_mul hcf.1 hyl.1
      have hc2 : (Coordinates.read r.2.2.1 idx).2 *
          (Coordinates.read r.2.2.2.2.1.2.2 (Coordinates.read r.2.1 idx).2.2).2 ≤
          2 ^ w * 2 ^ w := Nat.mul_le_mul hcf.2 hyl.2
      change _ + _ ≤ 2 ^ (2 * w + 4)
      linarith
    · have hSD : r.1.2.2 * r.1.2.1 ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul hS hD
      have hsq : 2 ^ w * 2 ^ w ≤ 2 ^ (2 * w + 4) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact hSD.trans hsq
  · unfold slackMemberR
    dsimp only
    have hsl := hreadNat r.2.2.2.1.2.1 (idx - r.1.1) hslack
    have hlc := hreadPair r.2.2.2.2.2.1 (r.1.1 + (idx - r.1.1)) hlin
    have hyc := hreadPair r.2.2.2.2.1.2.1 (idx - r.1.1) hyCap
    exact ⟨hposFits _ _ hsl hS, hposFits _ _ hlc.1 hlc.2, hpartsFits _ hyc.1 hyc.2,
      hposFits 1 1 h1le h1le⟩
  · unfold loadMemberR
    dsimp only
    set j := Coordinates.read r.2.2.2.2.2.2.2 (idx - (r.1.1 + r.1.1))
    have hld := hreadNat r.2.2.2.1.2.2 j hload
    have hlc := hreadPair r.2.2.2.2.2.1 (r.1.1 + r.1.1 + j) hlin
    have hyl := hreadPair r.2.2.2.2.1.2.2 j hyLoad
    have hg := hreadNat r.2.2.2.2.2.2.1 j hgs
    exact ⟨hposFits _ _ hld hS, hposFits _ _ hlc.1 hlc.2, hpartsFits _ hyl.1 hyl.2,
      hposFits _ 1 hg h1le⟩

/-- Exact real value of the price ratio in `flowMemberR`. -/
theorem decode_flowMemberR_price (r : RowInput) (e : ℕ) (hS : 0 < r.1.2.2) (hD : 0 < r.1.2.1) :
    let ed := Coordinates.read r.2.1 e
    (decode (flowMemberR r e).2.2.2.1 : ℝ) =
      (value r.1.2.2 (Coordinates.read r.2.2.2.2.1.1 ed.2.1) -
        value r.1.2.2 (Coordinates.read r.2.2.2.2.1.1 ed.1)) +
        value r.1.2.2 (Coordinates.read r.2.2.2.2.1.2.1 e) -
        value r.1.2.1 (Coordinates.read r.2.2.1 e) *
          value r.1.2.2 (Coordinates.read r.2.2.2.2.1.2.2 ed.2.2) := by
  intro ed
  unfold flowMemberR
  dsimp only
  rw [decode_normRatio]
  unfold value raw
  have hSr : (r.1.2.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hDr : (r.1.2.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  push_cast
  field_simp [hSr, hDr]
  ring

end BlockFlow.Word.Setup.Blocks
