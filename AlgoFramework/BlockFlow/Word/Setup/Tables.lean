import BlockFlow.Word.Setup.Matrix
import BlockFlow.Word.Setup.SamplerReg
import BlockFlow.Word.Trial
import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalBuild

/-!
# Setup Stage D2: `PrimalTable`, `GlobalBlockTable.Table`, `SamplerTables`, `Reset.Input`, `HeadTail`

Builds all runtime tables of `Trial.Head` (except `Ctx`, already built by `Blocks` and `EvalF0`)
in `O((m + J + K + L + nnz) * (Nat.clog 2 q + 1))` word operations:
- `PrimalTable` and `GlobalBlockTable.Table` simultaneously in one linear 2-pointer pass
  of length `2*m + cutNnz` plus one `J`-step tail pass (exploiting the 1-row-per-incidence
  property of flow, slack, and cost blocks).
- `SamplerTables` via `SamplerReg.buildTablesRegion` (`O((p + nnz) * height q)`).
- `Reset.Input` (`leaves` of length `p + q + p` via `Updates.columnUpdate` and `BlockMass`
  closed form `200 * (nG * (nG * sz + f0Sum))`).
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.Tables

open Engine Engine.Algorithm Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Control.Layout
open BlockFlow.Word.BlockStep BlockFlow.Word.Exit.Pass
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Word.Setup.Lift BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts BlockFlow.Word.Setup.Matrix
open BlockFlow.Word.Setup.SamplerReg

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

abbrev HeadScalars := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
-- (B, stop, fuel, threshold, draws, bits, D_draw, priceCap)

abbrev HeadTail := TickWords.Resident.Fixed ×
  Reset.Input × ℕ × ℕ × PrimalTable × ℕ × ℕ

/-! ## Step 1: Flat unpackers for `Storage.Entry`, `ℕ × ℕ`, `Incident.Row` -/

def unpackEntries (N : ℕ) (raw : List ℕ) : List Storage.Entry :=
  (List.range N).map fun i =>
    (Coordinates.read raw (3 * i),
      (Coordinates.read raw (3 * i + 1), Coordinates.read raw (3 * i + 2)))

private theorem rows_unpackEntries (N : ℕ) (raw : List ℕ) (hlen : raw.length = 3 * N) :
    MachineKit.Control.rows (unpackEntries N raw) = (N, raw) := by
  unfold MachineKit.Control.rows unpackEntries
  refine Prod.ext (by simp) ?_
  have hfm : ((List.range N).map fun i =>
      (Coordinates.read raw (3 * i),
        (Coordinates.read raw (3 * i + 1), Coordinates.read raw (3 * i + 2)))).flatMap
      (MachineKit.Control.words (A := Storage.Entry)) =
      (List.range (3 * N)).map (fun k => raw.getD k 0) := by
    have hread : ∀ k, Coordinates.read raw k = raw.getD k 0 := fun k => by
      unfold Coordinates.read List.getD; rfl
    have h3 : ∀ e : Storage.Entry, MachineKit.Control.words e = [e.1, e.2.1, e.2.2] := fun _ => rfl
    rw [List.flatMap_map]
    simp_rw [h3, hread]
    clear hlen
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have h3s : 3 * (N + 1) = 3 * N + 3 := by omega
      rw [h3s]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append]
  rw [hfm]
  apply List.ext_getElem
  · simp [hlen]
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2]
    rfl

def unpackPairs (N : ℕ) (raw : List ℕ) : List (ℕ × ℕ) :=
  (List.range N).map fun i => (Coordinates.read raw (2 * i), Coordinates.read raw (2 * i + 1))

private theorem rows_unpackPairs (N : ℕ) (raw : List ℕ) (hlen : raw.length = 2 * N) :
    MachineKit.Control.rows (unpackPairs N raw) = (N, raw) := by
  unfold MachineKit.Control.rows unpackPairs
  refine Prod.ext (by simp) ?_
  have hfm : ((List.range N).map fun i =>
      (Coordinates.read raw (2 * i), Coordinates.read raw (2 * i + 1))).flatMap
      (MachineKit.Control.words (A := ℕ × ℕ)) =
      (List.range (2 * N)).map (fun k => raw.getD k 0) := by
    have hread : ∀ k, Coordinates.read raw k = raw.getD k 0 := fun k => by
      unfold Coordinates.read List.getD; rfl
    have h2 : ∀ p : ℕ × ℕ, MachineKit.Control.words p = [p.1, p.2] := fun _ => rfl
    rw [List.flatMap_map]
    simp_rw [h2, hread]
    clear hlen
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have h2s : 2 * (N + 1) = 2 * N + 2 := by omega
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

def unpackIncidentRows (N : ℕ) (raw : List ℕ) : List Incident.Row :=
  (List.range N).map fun i =>
    (Coordinates.read raw (4 * i),
      Coordinates.read raw (4 * i + 1),
      (Coordinates.read raw (4 * i + 2), Coordinates.read raw (4 * i + 3)))

private theorem rows_unpackIncidentRows (N : ℕ) (raw : List ℕ) (hlen : raw.length = 4 * N) :
    MachineKit.Control.rows (unpackIncidentRows N raw) = (N, raw) := by
  unfold MachineKit.Control.rows unpackIncidentRows
  refine Prod.ext (by simp) ?_
  have hfm : ((List.range N).map fun i =>
      (Coordinates.read raw (4 * i),
        Coordinates.read raw (4 * i + 1),
        (Coordinates.read raw (4 * i + 2), Coordinates.read raw (4 * i + 3)))).flatMap
      (MachineKit.Control.words (A := Incident.Row)) =
      (List.range (4 * N)).map (fun k => raw.getD k 0) := by
    have hread : ∀ k, Coordinates.read raw k = raw.getD k 0 := fun k => by
      unfold Coordinates.read List.getD; rfl
    have h4 : ∀ r : Incident.Row,
        MachineKit.Control.words r = [r.1, r.2.1, r.2.2.1, r.2.2.2] := fun _ => rfl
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
  · intro i _ hi2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2]
    rfl

/-! ## Step 2: Simultaneous `PrimalTable` + `GlobalBlockTable.Table` builder -/

abbrev FSFoldCtx :=
  (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ × List (ℕ × Parts) × List Parts
-- ((m, L), edges, cutRowEnds, cutRowFlat, flowLoadVals)

abbrev FSFoldState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- ((a, pos, outPos, localCnt), (primalRaw, hdrRaw, locEnds, payRaw))

def fsFoldStep (ctx : FSFoldCtx) (st : FSFoldState) (_ : ℕ) : FSFoldState :=
  let m := ctx.1.1
  let L := ctx.1.2
  let a := st.1.1
  let pos := st.1.2.1
  let outPos := st.1.2.2.1
  let localCnt := st.1.2.2.2
  let pRaw := st.2.1
  let hRaw := st.2.2.1
  let lEnds := st.2.2.2.1
  let payRaw := st.2.2.2.2
  if a < 2 * m ∧ pos = Coordinates.read ctx.2.2.1 a then
    if a < m then
      let col := L + (Coordinates.read ctx.2.1 a).2.2
      let val := Coordinates.read ctx.2.2.2.2 a
      let mag := valMag val
      ((a + 1, pos, outPos + 1, 0),
        (((pRaw.set (3 * outPos) col).set (3 * outPos + 1) val.1).set (3 * outPos + 2) val.2,
          (hRaw.set (2 * outPos) col).set (2 * outPos + 1) mag,
          lEnds.set outPos (localCnt + 1),
          (((payRaw.set (4 * outPos) a).set (4 * outPos + 1) 0).set (4 * outPos + 2) val.1).set
            (4 * outPos + 3) val.2))
    else
      ((a + 1, pos, outPos, 0), (pRaw, hRaw, lEnds, payRaw))
  else
    let entry := Coordinates.read ctx.2.2.2.1 pos
    let col := entry.1
    let val := entry.2
    let mag := valMag val
    ((a, pos + 1, outPos + 1, localCnt + 1),
      (((pRaw.set (3 * outPos) col).set (3 * outPos + 1) val.1).set (3 * outPos + 2) val.2,
        (hRaw.set (2 * outPos) col).set (2 * outPos + 1) mag,
        lEnds.set outPos (localCnt + 1),
        (((payRaw.set (4 * outPos) a).set (4 * outPos + 1) 0).set (4 * outPos + 2) val.1).set
          (4 * outPos + 3) val.2))

def fsFoldWork (x : FSFoldCtx × FSFoldState) : ℕ := 4 * (2 * x.1.1.1 + x.1.2.2.2.1.length) + 3
instance : Growth fsFoldWork := by unfold fsFoldWork; infer_instance

set_option maxHeartbeats 1500000 in
-- compiled 2-pointer merge updating 4 flat Nat arrays
noncomputable def fsFoldRegion :
    VerifiedRegion (fun x : FSFoldCtx × FSFoldState =>
      (x.1, (List.range (2 * x.1.1.1 + x.1.2.2.2.1.length)).foldl (fsFoldStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : FSFoldCtx => 2 * ctx.1.1 + ctx.2.2.2.1.length) fsFoldStep,
    fsFoldWork, foldPlan_cost (fun ctx : FSFoldCtx => 2 * ctx.1.1 + ctx.2.2.2.1.length) fsFoldStep)

private theorem fsFoldStep_lens (ctx : FSFoldCtx) (st : FSFoldState) (k : ℕ) :
    let out := (List.range k).foldl (fsFoldStep ctx) st
    out.2.1.length = st.2.1.length ∧ out.2.2.1.length = st.2.2.1.length ∧
    out.2.2.2.2.length = st.2.2.2.2.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (fsFoldStep ctx) st
    unfold fsFoldStep
    dsimp only
    split_ifs <;> simp only [List.length_set, h1, h2, h3, and_self]

abbrev LoadTailCtx := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ
-- ((m, J, L, nG, baseOut), blockLoads, loadSlot)

abbrev LoadTailState := List ℕ × List ℕ × List ℕ × List ℕ
-- (primalRaw, hdrRaw, locEnds, payRaw)

def loadTailStep (ctx : LoadTailCtx) (st : LoadTailState) (r : ℕ) : LoadTailState :=
  let m := ctx.1.1
  let L := ctx.1.2.2.1
  let nG := ctx.1.2.2.2.1
  let outPos := ctx.1.2.2.2.2 + r
  let l := Coordinates.read ctx.2.1 r
  let sl := Coordinates.read ctx.2.2 l
  let q4 := nG / 4
  (((st.1.set (3 * outPos) (L + r)).set (3 * outPos + 1) q4).set (3 * outPos + 2) 0,
    (st.2.1.set (2 * outPos) (L + l)).set (2 * outPos + 1) q4,
    st.2.2.1.set outPos (sl + 1),
    (((st.2.2.2.set (4 * outPos) (2 * m + l)).set (4 * outPos + 1) sl).set
      (4 * outPos + 2) q4).set (4 * outPos + 3) 0)

def loadTailWork (x : LoadTailCtx × LoadTailState) : ℕ := 4 * x.1.1.2.1 + 3
instance : Growth loadTailWork := by unfold loadTailWork; infer_instance

set_option maxHeartbeats 1200000 in
-- compiled J-step tail fill on 4 flat Nat arrays
noncomputable def loadTailFoldRegion :
    VerifiedRegion (fun x : LoadTailCtx × LoadTailState =>
      (x.1, (List.range x.1.1.2.1).foldl (loadTailStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun ctx : LoadTailCtx => ctx.1.2.1) loadTailStep,
    loadTailWork, foldPlan_cost (fun ctx : LoadTailCtx => ctx.1.2.1) loadTailStep)

private theorem loadTailStep_lens (ctx : LoadTailCtx) (st : LoadTailState) (k : ℕ) :
    let out := (List.range k).foldl (loadTailStep ctx) st
    out.1.length = st.1.length ∧ out.2.1.length = st.2.1.length ∧
    out.2.2.2.length = st.2.2.2.length := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (loadTailStep ctx) st
    unfold loadTailStep
    simp only [List.length_set, h1, h2, h3, and_self]

/-! ### Small descriptor/segment arrays for `PrimalTable` and `GlobalBlockTable.Table` -/

abbrev PrimalDescsIn := (ℕ × ℕ × ℕ) × List ℕ
-- ((m, J, cutNnz), cutRowEnds)

def primalDescEntry (x : PrimalDescsIn) (a : ℕ) : ℕ × ℕ :=
  let m := x.1.1
  let cutNnz := x.1.2.2
  if a < m then (segStart x.2 a + a, segLen x.2 a + 1)
  else if a < 2 * m then (segStart x.2 a + m, segLen x.2 a)
  else (cutNnz + m + (a - 2 * m), 1)

def primalDescsList (x : PrimalDescsIn) : List (ℕ × ℕ) :=
  (List.range (2 * x.1.1 + x.1.2.1)).map (primalDescEntry x)

def primalDescWord (x : PrimalDescsIn) (k : ℕ) : ℕ :=
  let p := primalDescEntry x (k / 2)
  if k % 2 = 0 then p.1 else p.2

def primalDescsRawWork (x : PrimalDescsIn) : ℕ := 3 * (2 * (2 * x.1.1 + x.1.2.1)) + 4
instance : Growth primalDescsRawWork := by unfold primalDescsRawWork; infer_instance

noncomputable def primalDescsRawRegion :
    VerifiedRegion (fun x : PrimalDescsIn =>
      (x, (List.range (2 * (2 * x.1.1 + x.1.2.1))).map (primalDescWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : PrimalDescsIn => 2 * (2 * x.1.1 + x.1.2.1))
    primalDescWord, primalDescsRawWork,
    fill_cost (fun x : PrimalDescsIn => 2 * (2 * x.1.1 + x.1.2.1)) primalDescWord)

noncomputable def primalDescsRegion :
    VerifiedRegion (fun x : PrimalDescsIn => (x, primalDescsList x)) :=
  Lift.liftRowsRegion primalDescsList
    ((primalDescsRawRegion.thenDo (verified_action(fun y : PrimalDescsIn × List ℕ =>
      (y.1, (2 * y.1.1.1 + y.1.1.2.1, y.2))))).congr (by
      intro x
      refine Prod.ext rfl ?_
      unfold MachineKit.Control.rows primalDescsList
      refine Prod.ext (by simp) ?_
      exact Lift.flatMap_words_eq_range 2 (2 * x.1.1 + x.1.2.1) (by decide)
        (primalDescEntry x) (primalDescWord x)
        (fun _ _ => rfl)
        (fun i _ s hs => by
          have hdiv : (2 * i + s) / 2 = i := by omega
          have hmod : (2 * i + s) % 2 = s := by omega
          unfold primalDescWord
          rw [hdiv, hmod]
          interval_cases s <;> rfl)))

abbrev GbtMemEndsIn := (ℕ × ℕ) × List ℕ
-- ((m, K), blockEnds)

def gbtMemEndsEntry (x : GbtMemEndsIn) (i : ℕ) : ℕ :=
  let m := x.1.1
  if i < 2 * m then i + 1 else 2 * m + Coordinates.read x.2 (i - 2 * m)

def gbtMemEndsList (x : GbtMemEndsIn) : List ℕ :=
  (List.range (2 * x.1.1 + x.1.2)).map (gbtMemEndsEntry x)

def gbtMemEndsWork (x : GbtMemEndsIn) : ℕ := 3 * (2 * x.1.1 + x.1.2) + 4
instance : Growth gbtMemEndsWork := by unfold gbtMemEndsWork; infer_instance

noncomputable def gbtMemEndsRegion :
    VerifiedRegion (fun x : GbtMemEndsIn => (x, gbtMemEndsList x)) :=
  verified_bounded(Algorithm.fillRows (fun x : GbtMemEndsIn => 2 * x.1.1 + x.1.2) gbtMemEndsEntry,
    gbtMemEndsWork, fill_cost (fun x : GbtMemEndsIn => 2 * x.1.1 + x.1.2) gbtMemEndsEntry)

abbrev GbtMembersIn := (ℕ × ℕ) × List ℕ × List ℕ × List ℕ
-- ((m, J), blockLoads, loadSlot, primal)

def gbtMemberEntry (x : GbtMembersIn) (i : ℕ) : Members.Member :=
  let m := x.1.1
  if i < 2 * m then (i, 0, (Coordinates.read x.2.2.2 i, 0))
  else
    let l := Coordinates.read x.2.1 (i - 2 * m)
    (2 * m + l, Coordinates.read x.2.2.1 l, (Coordinates.read x.2.2.2 (2 * m + l), 0))

def gbtMembersList (x : GbtMembersIn) : List Members.Member :=
  (List.range (2 * x.1.1 + x.1.2)).map (gbtMemberEntry x)

def gbtMemberWord (x : GbtMembersIn) (k : ℕ) : ℕ :=
  let e := gbtMemberEntry x (k / 4)
  let r := k % 4
  if r = 0 then e.1 else if r = 1 then e.2.1 else if r = 2 then e.2.2.1 else e.2.2.2

def gbtMembersRawWork (x : GbtMembersIn) : ℕ := 3 * (4 * (2 * x.1.1 + x.1.2)) + 4
instance : Growth gbtMembersRawWork := by unfold gbtMembersRawWork; infer_instance

noncomputable def gbtMembersRawRegion :
    VerifiedRegion (fun x : GbtMembersIn =>
      (x, (List.range (4 * (2 * x.1.1 + x.1.2))).map (gbtMemberWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : GbtMembersIn => 4 * (2 * x.1.1 + x.1.2))
    gbtMemberWord, gbtMembersRawWork,
    fill_cost (fun x : GbtMembersIn => 4 * (2 * x.1.1 + x.1.2)) gbtMemberWord)

noncomputable def gbtMembersRegion :
    VerifiedRegion (fun x : GbtMembersIn => (x, gbtMembersList x)) :=
  Lift.liftRowsRegion gbtMembersList
    ((gbtMembersRawRegion.thenDo (verified_action(fun y : GbtMembersIn × List ℕ =>
      (y.1, (2 * y.1.1.1 + y.1.1.2, y.2))))).congr (by
      intro x
      refine Prod.ext rfl ?_
      unfold MachineKit.Control.rows gbtMembersList
      refine Prod.ext (by simp) ?_
      exact Lift.flatMap_words_eq_range 4 (2 * x.1.1 + x.1.2) (by decide)
        (gbtMemberEntry x) (gbtMemberWord x)
        (fun _ _ => rfl)
        (fun i _ s hs => by
          have hdiv : (4 * i + s) / 4 = i := by omega
          have hmod : (4 * i + s) % 4 = s := by omega
          unfold gbtMemberWord
          rw [hdiv, hmod]
          interval_cases s <;> rfl)))

abbrev GbtHdrEndsIn := (ℕ × ℕ × ℕ) × List ℕ × List ℕ
-- ((m, K, cutNnz), cutRowEnds, blockEnds)

def gbtHdrEndsEntry (x : GbtHdrEndsIn) (i : ℕ) : ℕ :=
  let m := x.1.1
  let cutNnz := x.1.2.2
  if i < m then Coordinates.read x.2.1 i + (i + 1)
  else if i < 2 * m then Coordinates.read x.2.1 i + m
  else cutNnz + m + Coordinates.read x.2.2 (i - 2 * m)

def gbtHdrEndsList (x : GbtHdrEndsIn) : List ℕ :=
  (List.range (2 * x.1.1 + x.1.2.1)).map (gbtHdrEndsEntry x)

def gbtHdrEndsWork (x : GbtHdrEndsIn) : ℕ := 3 * (2 * x.1.1 + x.1.2.1) + 4
instance : Growth gbtHdrEndsWork := by unfold gbtHdrEndsWork; infer_instance

noncomputable def gbtHdrEndsRegion :
    VerifiedRegion (fun x : GbtHdrEndsIn => (x, gbtHdrEndsList x)) :=
  verified_bounded(Algorithm.fillRows (fun x : GbtHdrEndsIn => 2 * x.1.1 + x.1.2.1) gbtHdrEndsEntry,
    gbtHdrEndsWork, fill_cost (fun x : GbtHdrEndsIn => 2 * x.1.1 + x.1.2.1) gbtHdrEndsEntry)

/-! ### Combined `buildPrimalAndGbt` and `buildPrimalAndGbtRegion` -/

abbrev PrimalGbtIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List (ℕ × Parts) × List Parts) ×
  List ℕ
-- ((m, J, K, L, nG), edges, (blockEnds, blockLoads, loadSlot),
--  (cutRowEnds, cutRowFlat, flowLoadVals), primal)

private abbrev PGKeep :=
  List (ℕ × ℕ) × List ℕ × List Members.Member × List ℕ × List ℕ × List ℕ
-- (primalDescs, gbtMemEnds, gbtMembers, gbtHdrEnds, gbtPayEnds, locEnds)

private abbrev PGRawOut :=
  (ℕ × List ℕ) × (ℕ × List ℕ) × (ℕ × List ℕ) × PGKeep
-- ((nnz, primalRaw), (nnz, hdrRaw), (nnz, payRaw), keep)

def buildPrimalGbtRaw (x : PrimalGbtIn) : PGRawOut :=
  let m := x.1.1; let J := x.1.2.1; let K := x.1.2.2.1; let L := x.1.2.2.2.1; let nG := x.1.2.2.2.2
  let edges := x.2.1
  let blockEnds := x.2.2.1.1; let blockLoads := x.2.2.1.2.1; let loadSlot := x.2.2.1.2.2
  let cutRowEnds := x.2.2.2.1.1; let cutRowFlat := x.2.2.2.1.2.1; let flowLoadVals := x.2.2.2.1.2.2
  let primal := x.2.2.2.2
  let cutNnz := cutRowFlat.length
  let nnz := cutNnz + m + J
  let pDescs := primalDescsList ((m, J, cutNnz), cutRowEnds)
  let mEnds := gbtMemEndsList ((m, K), blockEnds)
  let mems := gbtMembersList ((m, J), blockLoads, loadSlot, primal)
  let hEnds := gbtHdrEndsList ((m, K, cutNnz), cutRowEnds, blockEnds)
  let pEnds := gbtHdrEndsList ((m, K, cutNnz), cutRowEnds, blockEnds)
  let st0 : FSFoldState := ((0, 0, 0, 0),
    (Cuts.zeroNatList (3 * nnz), Cuts.zeroNatList (2 * nnz), Cuts.zeroNatList nnz,
     Cuts.zeroNatList (4 * nnz)))
  let st1 := (List.range (2 * m + cutNnz)).foldl
    (fsFoldStep ((m, L), edges, cutRowEnds, cutRowFlat, flowLoadVals)) st0
  let st2 := (List.range J).foldl
    (loadTailStep ((m, J, L, nG, cutNnz + m), blockLoads, loadSlot)) st1.2
  ((nnz, st2.1), (nnz, st2.2.1), (nnz, st2.2.2.2),
    (pDescs, mEnds, mems, hEnds, pEnds, st2.2.2.1))

private abbrev PGPass1Out :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
   (List ℕ × List (ℕ × Parts) × List Parts)) ×
  (List (ℕ × ℕ) × List ℕ × List Members.Member × List ℕ × List ℕ)

def buildPrimalGbtMeta (x : PrimalGbtIn) : PGPass1Out :=
  let m := x.1.1; let J := x.1.2.1; let K := x.1.2.2.1; let L := x.1.2.2.2.1; let nG := x.1.2.2.2.2
  let cutRowEnds := x.2.2.2.1.1; let cutRowFlat := x.2.2.2.1.2.1
  let cutNnz := cutRowFlat.length
  let blockEnds := x.2.2.1.1; let blockLoads := x.2.2.1.2.1; let loadSlot := x.2.2.1.2.2
  (((m, J, K, L, nG, cutNnz), x.2.1, (blockLoads, loadSlot), x.2.2.2.1),
    (primalDescsList ((m, J, cutNnz), cutRowEnds),
     gbtMemEndsList ((m, K), blockEnds),
     gbtMembersList ((m, J), blockLoads, loadSlot, x.2.2.2.2),
     gbtHdrEndsList ((m, K, cutNnz), cutRowEnds, blockEnds),
     gbtHdrEndsList ((m, K, cutNnz), cutRowEnds, blockEnds)))

set_option maxHeartbeats 1200000 in
-- routing arrays across the 5 small descriptor fills
noncomputable def buildPrimalGbtMetaRegion : VerifiedRegion buildPrimalGbtMeta :=
  let s1 := verified_action(fun x : PrimalGbtIn =>
    let cutNnz := x.2.2.2.1.2.1.length
    (((x.1.1, x.1.2.1, cutNnz), x.2.2.2.1.1),
     ((x.1, cutNnz), x.2.1, x.2.2.1, (x.2.2.2.1.2.1, x.2.2.2.1.2.2), x.2.2.2.2)))
  let s2 := s1.thenDo (primalDescsRegion.first
    (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ×
     (List (ℕ × Parts) × List Parts) × List ℕ))
  let s3 := s2.thenDo (verified_action(fun y :
      (PrimalDescsIn × List (ℕ × ℕ)) ×
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ) ×
       (List (ℕ × Parts) × List Parts) × List ℕ) =>
    let k := y.2
    (((k.1.1.1, k.1.1.2.2.1), k.2.2.1.1),
     (k.1, k.2.1, (k.2.2.1.2.1, k.2.2.1.2.2), (y.1.1.2, k.2.2.2.1.1, k.2.2.2.1.2),
       k.2.2.2.2, y.1.2))))
  let s4 := s3.thenDo (gbtMemEndsRegion.first
    (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
     (List ℕ × List (ℕ × Parts) × List Parts) × List ℕ × List (ℕ × ℕ)))
  let s5 := s4.thenDo (verified_action(fun y :
      (GbtMemEndsIn × List ℕ) ×
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
       (List ℕ × List (ℕ × Parts) × List Parts) × List ℕ × List (ℕ × ℕ)) =>
    let k := y.2
    (((k.1.1.1, k.1.1.2.1), k.2.2.1.1, k.2.2.1.2, k.2.2.2.2.1),
     (k.1, k.2.1, y.1.1.2, k.2.2.2.1, k.2.2.2.2.2, y.1.2))))
  let s6 := s5.thenDo (gbtMembersRegion.first
    (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ ×
     (List ℕ × List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ))
  let s7 := s6.thenDo (verified_action(fun y :
      (GbtMembersIn × List Members.Member) ×
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ ×
       (List ℕ × List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ) =>
    let k := y.2
    (((k.1.1.1, k.1.1.2.2.1, k.1.2), k.2.2.2.1.1, k.2.2.1),
     (k.1, k.2.1, (y.1.1.2.1, y.1.1.2.2.1), (k.2.2.2.1.2.1, k.2.2.2.1.2.2),
       k.2.2.2.2.1, k.2.2.2.2.2, y.1.2))))
  let s8 := s7.thenDo (gbtHdrEndsRegion.first
    (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
     (List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ × List Members.Member))
  let s9 := s8.thenDo (verified_action(fun y :
      (GbtHdrEndsIn × List ℕ) ×
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
       (List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ × List Members.Member) =>
    (y.1.1, (y.2, y.1.2))))
  let s10 := s9.thenDo (gbtHdrEndsRegion.first
    ((((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
      (List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ × List Members.Member) × List ℕ))
  (s10.thenDo (verified_action(fun y :
      (GbtHdrEndsIn × List ℕ) ×
      ((((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) ×
        (List (ℕ × Parts) × List Parts) × List (ℕ × ℕ) × List ℕ × List Members.Member) ×
       List ℕ) =>
    let k := y.2.1
    let sc := k.1.1
    (((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2, k.1.2), k.2.1, k.2.2.1,
       (y.1.1.2.1, k.2.2.2.1.1, k.2.2.2.1.2)),
     (k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2, y.2.2, y.1.2))))).congr (fun _ => rfl)

def buildPrimalGbtFolds (y : PGPass1Out) : PGRawOut :=
  let sc := y.1.1
  let m := sc.1; let J := sc.2.1; let L := sc.2.2.2.1; let nG := sc.2.2.2.2.1
  let cutNnz := y.1.2.2.2.2.1.length
  let nnz := cutNnz + m + J
  let st0 : FSFoldState := ((0, 0, 0, 0),
    (Cuts.zeroNatList (3 * nnz), Cuts.zeroNatList (2 * nnz), Cuts.zeroNatList nnz,
     Cuts.zeroNatList (4 * nnz)))
  let st1 := (List.range (2 * m + cutNnz)).foldl
    (fsFoldStep ((m, L), y.1.2.1, y.1.2.2.2.1, y.1.2.2.2.2.1, y.1.2.2.2.2.2)) st0
  let st2 := (List.range J).foldl
    (loadTailStep ((m, J, L, nG, cutNnz + m), y.1.2.2.1.1, y.1.2.2.1.2)) st1.2
  ((nnz, st2.1), (nnz, st2.2.1), (nnz, st2.2.2.2),
    (y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, st2.2.2.1))

private abbrev PGFoldKeep :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) ×
  (List (ℕ × ℕ) × List ℕ × List Members.Member × List ℕ × List ℕ)

set_option maxHeartbeats 1200000 in
-- routing arrays through 4 zero allocations, fsFoldRegion, and loadTailFoldRegion
noncomputable def buildPrimalGbtFoldsRegion : VerifiedRegion buildPrimalGbtFolds :=
  let s1 := verified_action(fun y : PGPass1Out =>
    let sc := y.1.1
    let nnz := y.1.2.2.2.2.1.length + sc.1 + sc.2.1
    (3 * nnz, (nnz, y)))
  let s2 := s1.thenDo (Cuts.zeroNatRegion.first (ℕ × PGPass1Out))
  let s3 := s2.thenDo (verified_action(fun y : (ℕ × List ℕ) × (ℕ × PGPass1Out) =>
    (2 * y.2.1, (y.1.2, y.2))))
  let s4 := s3.thenDo (Cuts.zeroNatRegion.first (List ℕ × ℕ × PGPass1Out))
  let s5 := s4.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × ℕ × PGPass1Out) =>
    (y.2.2.1, (y.2.1, y.1.2, y.2.2))))
  let s6 := s5.thenDo (Cuts.zeroNatRegion.first (List ℕ × List ℕ × ℕ × PGPass1Out))
  let s7 := s6.thenDo (verified_action(fun y : (ℕ × List ℕ) × (List ℕ × List ℕ × ℕ × PGPass1Out) =>
    (4 * y.2.2.2.1, (y.2.1, y.2.2.1, y.1.2, y.2.2.2))))
  let s8 := s7.thenDo (Cuts.zeroNatRegion.first (List ℕ × List ℕ × List ℕ × ℕ × PGPass1Out))
  let s9 := s8.thenDo (verified_action(fun y :
      (ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × ℕ × PGPass1Out) =>
    let p := y.2.2.2.2.2
    let sc := p.1.1
    let cNnz := p.1.2.2.2.2.1.length
    ((((sc.1, sc.2.2.2.1), p.1.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2),
      ((0, 0, 0, 0), (y.2.1, y.2.2.1, y.2.2.2.1, y.1.2))),
     (((sc.1, sc.2.1, sc.2.2.2.1, sc.2.2.2.2.1, cNnz, y.2.2.2.2.1), p.1.2.2.1), p.2))))
  let s10 := s9.thenDo (fsFoldRegion.first PGFoldKeep)
  let s11 := s10.thenDo (verified_action(fun y : (FSFoldCtx × FSFoldState) × PGFoldKeep =>
    let k := y.2
    let sc := k.1.1
    ((((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1 + sc.1), k.1.2.1, k.1.2.2), y.1.2.2),
     (sc.2.2.2.2.2, k.2))))
  let s12 := s11.thenDo (loadTailFoldRegion.first
    (ℕ × (List (ℕ × ℕ) × List ℕ × List Members.Member × List ℕ × List ℕ)))
  (s12.thenDo (verified_action(fun y :
      (LoadTailCtx × LoadTailState) ×
      (ℕ × (List (ℕ × ℕ) × List ℕ × List Members.Member × List ℕ × List ℕ)) =>
    let nnz := y.2.1
    let st := y.1.2
    let m := y.2.2
    ((nnz, st.1), (nnz, st.2.1), (nnz, st.2.2.2),
      (m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2, st.2.2.1))))).congr (fun _ => rfl)

noncomputable def buildPrimalGbtRawRegion : VerifiedRegion buildPrimalGbtRaw :=
  (buildPrimalGbtMetaRegion.thenDo buildPrimalGbtFoldsRegion).congr (by
    intro x
    unfold buildPrimalGbtRaw buildPrimalGbtMeta buildPrimalGbtFolds
    rfl)

private theorem buildPrimalGbtRaw_lens (x : PrimalGbtIn) :
    let r := buildPrimalGbtRaw x
    r.1.2.length = 3 * r.1.1 ∧ r.2.1.2.length = 2 * r.2.1.1 ∧
    r.2.2.1.2.length = 4 * r.2.2.1.1 := by
  unfold buildPrimalGbtRaw
  dsimp only
  obtain ⟨h1, h2, h3⟩ := loadTailStep_lens _ _ _
  obtain ⟨f1, f2, f3⟩ := fsFoldStep_lens _ _ _
  rw [h1, h2, h3, f1, f2, f3]
  simp [Cuts.zeroNatList]

def buildPrimalAndGbt (x : PrimalGbtIn) : PrimalTable × GlobalBlockTable.Table :=
  let r := buildPrimalGbtRaw x
  let pFlat := unpackEntries r.1.1 r.1.2
  let hFlat := unpackPairs r.2.1.1 r.2.1.2
  let payFlat := unpackIncidentRows r.2.2.1.1 r.2.2.1.2
  let k := r.2.2.2
  ((k.1, pFlat), ((k.2.1, k.2.2.1), (k.2.2.2.1, hFlat), k.2.2.2.2.2, (k.2.2.2.2.1, payFlat)))

noncomputable def buildPrimalAndGbtRegion : VerifiedRegion buildPrimalAndGbt :=
  let r1 := Lift.castRowsRegion buildPrimalGbtRawRegion
    (fun x => unpackEntries (buildPrimalGbtRaw x).1.1 (buildPrimalGbtRaw x).1.2)
    (fun x => rows_unpackEntries _ _ (buildPrimalGbtRaw_lens x).1)
  let r2 := r1.thenDo (verified_action(fun y :
      List Storage.Entry × ((ℕ × List ℕ) × (ℕ × List ℕ) × PGKeep) =>
    (y.2.1, (y.1, y.2.2))))
  let r3 := Lift.castRowsRegion r2
    (fun x => unpackPairs (buildPrimalGbtRaw x).2.1.1 (buildPrimalGbtRaw x).2.1.2)
    (fun x => rows_unpackPairs _ _ (buildPrimalGbtRaw_lens x).2.1)
  let r4 := r3.thenDo (verified_action(fun y :
      List (ℕ × ℕ) × (List Storage.Entry × (ℕ × List ℕ) × PGKeep) =>
    (y.2.2.1, (y.2.1, y.1, y.2.2.2))))
  let r5 := Lift.castRowsRegion r4
    (fun x => unpackIncidentRows (buildPrimalGbtRaw x).2.2.1.1 (buildPrimalGbtRaw x).2.2.1.2)
    (fun x => rows_unpackIncidentRows _ _ (buildPrimalGbtRaw_lens x).2.2)
  (r5.thenDo (verified_action(fun y :
      List Incident.Row × (List Storage.Entry × List (ℕ × ℕ) × PGKeep) =>
    let k := y.2.2.2
    ((k.1, y.2.1), ((k.2.1, k.2.2.1), (k.2.2.2.1, y.2.2.1), k.2.2.2.2.2,
      (k.2.2.2.2.1, y.1)))))).congr (fun _ => rfl)

theorem buildPrimalAndGbtRegion_cost (x : PrimalGbtIn) :
    let m := x.1.1; let J := x.1.2.1; let K := x.1.2.2.1
    let cutNnz := x.2.2.2.1.2.1.length
    buildPrimalAndGbtRegion.plan.cost x ≤
      100 * m + 65 * J + 20 * K + 36 * cutNnz + 120 := by
  intro m J K cutNnz
  have hm : buildPrimalGbtMetaRegion.plan.cost x ≤ 54 * m + 20 * J + 18 * K + 50 := by
    change 1 + ((3 * (2 * (2 * m + J)) + 4 + 1) + 1) + 1 + (3 * (2 * m + K) + 4) +
      1 + ((3 * (4 * (2 * m + J)) + 4 + 1) + 1) + 1 + (3 * (2 * m + K) + 4) +
      1 + (3 * (2 * m + K) + 4) + 1 ≤ _
    omega
  have hf : buildPrimalGbtFoldsRegion.plan.cost (buildPrimalGbtMeta x) ≤
      40 * m + 36 * J + 35 * cutNnz + 50 := by
    change 1 + (3 * (3 * (cutNnz + m + J)) + 4) + 1 + (3 * (2 * (cutNnz + m + J)) + 4) +
      1 + (3 * (cutNnz + m + J) + 4) + 1 + (3 * (4 * (cutNnz + m + J)) + 4) +
      1 + (4 * (2 * m + cutNnz) + 3) + 1 + (4 * J + 3) + 1 ≤ _
    omega
  change ((((buildPrimalGbtMetaRegion.plan.cost x +
    buildPrimalGbtFoldsRegion.plan.cost (buildPrimalGbtMeta x) + 1) + 1 + 1) + 1 + 1) + 1) ≤ _
  omega

/-! ## Step 3: Initial top-tree leaves (`Reset.Input`) -/

abbrev LeavesIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  List Storage.Column × List ℕ × List ℕ × List BlockHead
-- ((m, K, p, q, nG), priceCols, weights, blockSize, blockHeads)

def leafEntry (x : LeavesIn) (idx : ℕ) : ℕ :=
  let m := x.1.1
  let p := x.1.2.2.1
  let q := x.1.2.2.2.1
  let nG := x.1.2.2.2.2
  if idx < p then
    let c := Coordinates.read x.2.1 idx
    let w := Coordinates.read x.2.2.1 idx
    (Updates.columnUpdate idx nG (0, 0) c.1 c.2 ((0, 0), w)).2.2.2.1
  else if idx < p + q then
    let i := idx - p
    let sz := if i < 2 * m then 1 else Coordinates.read x.2.2.2.1 (i - 2 * m)
    let f0Sum := (Coordinates.read x.2.2.2.2 i).2.2.2
    200 * (nG * (nG * sz + f0Sum))
  else
    let j := idx - (p + q)
    let c := Coordinates.read x.2.1 j
    200 * (nG * c.2)

def leavesList (x : LeavesIn) : List ℕ :=
  (List.range (x.1.2.2.1 + x.1.2.2.2.1 + x.1.2.2.1)).map (leafEntry x)

def leavesWork (x : LeavesIn) : ℕ := 3 * (x.1.2.2.1 + x.1.2.2.2.1 + x.1.2.2.1) + 4
instance : Growth leavesWork := by unfold leavesWork; infer_instance

set_option maxHeartbeats 800000 in
-- compiled leaf fill calling Updates.columnUpdate
noncomputable def leavesRegion : VerifiedRegion (fun x : LeavesIn => (x, leavesList x)) :=
  verified_bounded(Algorithm.fillRows (fun x : LeavesIn => x.1.2.2.1 + x.1.2.2.2.1 + x.1.2.2.1)
    leafEntry, leavesWork,
    fill_cost (fun x : LeavesIn => x.1.2.2.1 + x.1.2.2.2.1 + x.1.2.2.1) leafEntry)

/-! ## Step 4: Combined `buildHeadTail` and `buildHeadTailRegion` -/

abbrev TablesIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × HeadScalars ×
  List (ℕ × ℕ × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ) ×
  (List ℕ × List BlockHead) ×
  MatrixOut
-- ((m, J, K, L, nG), (muN, muD), head, edges,
--  (blockEnds, blockLoads, loadSlot, blockSize),
--  (primal, blockHeads), matrixOut)

def buildHeadTail (x : TablesIn) : HeadTail :=
  let m := x.1.1; let J := x.1.2.1; let K := x.1.2.2.1; let L := x.1.2.2.2.1; let nG := x.1.2.2.2.2
  let mu := x.2.1; let head := x.2.2.1
  let edges := x.2.2.2.1
  let blockEnds := x.2.2.2.2.1.1; let blockLoads := x.2.2.2.2.1.2.1
  let loadSlot := x.2.2.2.2.1.2.2.1; let blockSize := x.2.2.2.2.1.2.2.2
  let primal := x.2.2.2.2.2.1.1; let blockHeads := x.2.2.2.2.2.1.2
  let mat := x.2.2.2.2.2.2
  let priceCols := mat.1.1; let weights := mat.1.2
  let colLens := mat.2.1.1; let flatKeys := mat.2.1.2.1; let flatMasses := mat.2.1.2.2
  let p := L + J
  let q := 2 * m + K
  let pg := buildPrimalAndGbt ((m, J, K, L, nG), edges, (blockEnds, blockLoads, loadSlot),
    mat.2.2, primal)
  let hN := Arith.clogAndPow2 (p + q + p)
  let h := hN.1; let N_pow2 := hN.2
  let H := (Arith.clogAndPow2 q).1
  let sTab := buildTables (H, colLens, flatKeys, flatMasses)
  let leaves := leavesList ((m, K, p, q, nG), priceCols, weights, blockSize, blockHeads)
  let env : CappedSelect.Env := ((p, q, h, N_pow2), sTab, (head.1, head.2.2.2.2.2.2.1, H), head.2.1)
  let pt : PriceTable := (head.2.2.2.2.2.2.2, truncSigned nG (mu.1, 0) mu.2, priceCols)
  let fixed : TickWords.Resident.Fixed := (env, (pg.2, pt, nG))
  let resetIn : Reset.Input := (2 * m + J, weights, h, N_pow2, leaves)
  (fixed, resetIn, head.2.2.1, head.2.2.2.1, pg.1, head.2.2.2.2.1, head.2.2.2.2.2.1)

private abbrev TKeep1 :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × HeadScalars) ×
  (List ℕ × List BlockHead) ×
  ((List Storage.Column × List ℕ) × (List ℕ × List ℕ × List ℕ))

private abbrev TKeep2 :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × HeadScalars) ×
  (PrimalTable × GlobalBlockTable.Table) ×
  (List ℕ × List BlockHead) ×
  (List Storage.Column × List ℕ)

set_option maxHeartbeats 1500000 in
-- routing arrays across PrimalGbt, clogAndPow2, SamplerReg, and leavesRegion
noncomputable def buildHeadTailRegion : VerifiedRegion buildHeadTail :=
  let s1 := verified_action(fun x : TablesIn =>
    let b := x.2.2.2.2.1
    let pb := x.2.2.2.2.2.1
    let mat := x.2.2.2.2.2.2
    ((x.1, x.2.2.2.1, (b.1, b.2.1, b.2.2.1), mat.2.2, pb.1),
     ((x.1, x.2.1, x.2.2.1), (b.2.2.2, pb.2), (mat.1, mat.2.1))))
  let s2 := s1.thenDo (buildPrimalAndGbtRegion.first TKeep1)
  let s3 := s2.thenDo (verified_action(fun y : (PrimalTable × GlobalBlockTable.Table) × TKeep1 =>
    let k := y.2
    let sc := k.1.1
    let p := sc.2.2.2.1 + sc.2.1
    let q := 2 * sc.1 + sc.2.2.1
    (p + q + p, ((p, q), y.1, k))))
  let s4 := s3.thenDo (Arith.clogAndPow2Region.first
    ((ℕ × ℕ) × (PrimalTable × GlobalBlockTable.Table) × TKeep1))
  let s5 := s4.thenDo (verified_action(fun y :
      (ℕ × ℕ) × ((ℕ × ℕ) × (PrimalTable × GlobalBlockTable.Table) × TKeep1) =>
    (y.2.1.2, (y.1, y.2))))
  let s6 := s5.thenDo (Arith.clogAndPow2Region.first
    ((ℕ × ℕ) × (ℕ × ℕ) × (PrimalTable × GlobalBlockTable.Table) × TKeep1))
  let s7 := s6.thenDo (verified_action(fun y :
      (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × (PrimalTable × GlobalBlockTable.Table) × TKeep1) =>
    let H := y.1.1
    let h := y.2.1.1; let Np := y.2.1.2
    let p := y.2.2.1.1; let q := y.2.2.1.2
    let pg := y.2.2.2.1
    let k := y.2.2.2.2
    let sc := k.1.1
    let cols := k.2.2.2
    ((H, cols.1, cols.2.1, cols.2.2),
     (((sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2, p, q, h, Np, H), k.1.2.1, k.1.2.2),
       pg, k.2.1, k.2.2.1))))
  let s8 := s7.thenDo (SamplerReg.buildTablesRegion.first TKeep2)
  let s9 := s8.thenDo (verified_action(fun y : SamplerTables × TKeep2 =>
    let k := y.2
    let sc := k.1.1
    (((sc.1, sc.2.2.1, sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1, sc.2.2.2.2.1),
       k.2.2.2.1, k.2.2.2.2, k.2.2.1.1, k.2.2.1.2),
     (k.1, k.2.1, y.1))))
  let s10 := s9.thenDo (leavesRegion.first
    ((((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × HeadScalars) ×
      (PrimalTable × GlobalBlockTable.Table) × SamplerTables)))
  (s10.thenDo (verified_action(fun y :
      (LeavesIn × List ℕ) ×
      ((((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × HeadScalars) ×
        (PrimalTable × GlobalBlockTable.Table) × SamplerTables)) =>
    let sc := y.2.1.1
    let m := sc.1; let J := sc.2.1; let nG := sc.2.2.2.2.1
    let p := sc.2.2.2.2.2.1; let q := sc.2.2.2.2.2.2.1
    let h := sc.2.2.2.2.2.2.2.1; let Np := sc.2.2.2.2.2.2.2.2.1
    let H := sc.2.2.2.2.2.2.2.2.2
    let mu := y.2.1.2.1; let head := y.2.1.2.2
    let pg := y.2.2.1; let sTab := y.2.2.2
    let env := ((p, q, h, Np), sTab, (head.1, head.2.2.2.2.2.2.1, H), head.2.1)
    let pt := (head.2.2.2.2.2.2.2, truncSigned nG (mu.1, 0) mu.2, y.1.1.2.1)
    let fixed := (env, (pg.2, pt, nG))
    let resetIn := (2 * m + J, y.1.1.2.2.1, h, Np, y.1.2)
    (fixed, resetIn, head.2.2.1, head.2.2.2.1, pg.1, head.2.2.2.2.1, head.2.2.2.2.2.1)))).congr
    (fun _ => rfl)

/-- Cost bound for `buildHeadTailRegion`: linear in `m + J + K + L + nnz` times `(Nat.clog 2 q + 1)`. -/
theorem buildHeadTailRegion_cost (x : TablesIn)
    (hcl : x.2.2.2.2.2.2.2.1.1.length = x.1.2.2.2.1 + x.1.2.1)
    (hfm : x.2.2.2.2.2.2.2.1.2.2.length = x.2.2.2.2.2.2.2.2.2.1.length + x.1.1 + x.1.2.1) :
    let m := x.1.1; let J := x.1.2.1; let K := x.1.2.2.1; let L := x.1.2.2.2.1
    let p := L + J; let q := 2 * m + K
    let cutNnz := x.2.2.2.2.2.2.2.2.2.1.length
    let nnz := cutNnz + m + J
    let H := Nat.clog 2 q
    buildHeadTailRegion.plan.cost x ≤
      120 * m + 160 * J + 35 * K + 90 * L + 80 * nnz +
      2 * (p + nnz) * H + 6 * Nat.log2 (p + q + p) + 6 * Nat.log2 q + 260 := by
  intro m J K L p q cutNnz nnz H
  have hpg := buildPrimalAndGbtRegion_cost
    ((m, J, K, L, x.1.2.2.2.2), x.2.2.2.1,
      (x.2.2.2.2.1.1, x.2.2.2.2.1.2.1, x.2.2.2.2.1.2.2.1),
      x.2.2.2.2.2.2.2.2, x.2.2.2.2.2.1.1)
  have hc1 := Arith.clogAndPow2Region_cost (p + q + p)
  have hc2 := Arith.clogAndPow2Region_cost q
  have hH_eq : (Arith.clogAndPow2 q).1 = H := Arith.clogAndPow2_fst q
  have hs := SamplerReg.buildTablesRegion_cost
    ((Arith.clogAndPow2 q).1, x.2.2.2.2.2.2.2.1.1, x.2.2.2.2.2.2.2.1.2.1,
      x.2.2.2.2.2.2.2.1.2.2)
  unfold buildTablesWork LoadColumns.work at hs
  rw [hcl, hfm, hH_eq] at hs
  have hmul : p * (1 + (2 * H + 4) + 5) + 57 * p + 34 +
      (4 * nnz + nnz * (2 * (H + 1) + 33)) + 9 * p + 12 =
      76 * p + 39 * nnz + 2 * (p + nnz) * H + 46 := by ring
  have hs' : SamplerReg.buildTablesRegion.plan.cost
      (H, x.2.2.2.2.2.2.2.1.1, x.2.2.2.2.2.2.2.1.2.1, x.2.2.2.2.2.2.2.1.2.2) ≤
      76 * p + 39 * nnz + 2 * (p + nnz) * H + 46 := hs.trans (le_of_eq hmul)
  change 1 +
    buildPrimalAndGbtRegion.plan.cost
      ((m, J, K, L, x.1.2.2.2.2), x.2.2.2.1,
        (x.2.2.2.2.1.1, x.2.2.2.2.1.2.1, x.2.2.2.2.1.2.2.1),
        x.2.2.2.2.2.2.2.2, x.2.2.2.2.2.1.1) + 1 +
    Arith.clogAndPow2Region.plan.cost (p + q + p) + 1 +
    Arith.clogAndPow2Region.plan.cost q + 1 +
    SamplerReg.buildTablesRegion.plan.cost
      ((Arith.clogAndPow2 q).1, x.2.2.2.2.2.2.2.1.1, x.2.2.2.2.2.2.2.1.2.1,
        x.2.2.2.2.2.2.2.1.2.2) + 1 +
    (3 * (p + q + p) + 4) + 1 ≤ _
  rw [hH_eq]
  dsimp only at hpg hs' ⊢
  omega

end BlockFlow.Word.Setup.Tables
