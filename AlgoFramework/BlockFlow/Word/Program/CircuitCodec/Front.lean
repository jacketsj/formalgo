import BlockFlow.Word.Program.Types
import BlockFlow.Word.Exit.Passes

/-!
# WP6: compiled `CircInput` front codec (`circFront` and `circFront_region`)

Reads `(Code.encode (CircData.sections d), tapeLen)` in a linear sequence of `fillRows`
and `foldPlan` passes (`O(n + m + J + K * (size + 1) + 1)` total work, zero copies of
the input stream or block directory):

1. `parseHdr`: reads fixed-offset header `(n, m, J, K, U, eps, delta, tapeLen)` in `O(1)`.
2. `edgesRegion`: fills `m` `ParsedEdge` rows from closed-form stream offsets (`3m + 4`).
3. `demandsRegion`: fills `n` `Parts` vertex demands (`3n + 4`).
4. `blocksRegion`: fills `J` block labels (`3J + 4`).
5. `ranksRegion`: scans `j = 0, ..., J - 1` in ascending order to assign local ranks
   matching `WordSpec.member` (= `Setup.ascOrder`) and compute `blockArity` (`O(J + K + 1)`).
6. `dirRegion`: walks the `K` circuit headers to build `(offset, size, out)` directory,
   `totalGates`, and `maxSize` (`O(K + 1)`).
7. `gatesRegion`: single flat `(totalGates + K)`-step fold rewriting all gates into
   `Rational.RatRow` and computing `formalDegree` capped at `tapeLen + 1` (`O(totalGates + K + 1)`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CircFront

open Engine Engine.Library Engine.FixedGrid Engine.Coordinates
open MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Exit.Pass

/-! ## Flat intermediate types -/

abbrev FrontIn := List ℕ × ℕ

/-- `((n, m, J, K), (U, eps, delta), tapeLen)` -/
abbrev Hdr := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ

def hdrN (h : Hdr) : ℕ := h.1.1
def hdrM (h : Hdr) : ℕ := h.1.2.1
def hdrJ (h : Hdr) : ℕ := h.1.2.2.1
def hdrK (h : Hdr) : ℕ := h.1.2.2.2
def hdrU (h : Hdr) : ℕ := h.2.1.1
def hdrEps (h : Hdr) : ℕ := h.2.1.2.1
def hdrDelta (h : Hdr) : ℕ := h.2.1.2.2
def hdrTape (h : Hdr) : ℕ := h.2.2

def circuitPos0 (h : Hdr) : ℕ :=
  16 + 12 * hdrM h + 3 * hdrN h + 2 * hdrJ h

/-! ## Pass 0: fixed-offset header extraction -/

def parseHdr (inp : FrontIn) : FrontIn × Hdr :=
  let s := inp.1
  let n := read s 3
  let m := read s 4
  let U := read s 5
  let eps := read s 6
  let delta := read s 7
  let J := read s (12 + 9 * m + 3 * n)
  let K := read s (13 + 9 * m + 3 * n)
  (inp, ((n, m, J, K), (U, eps, delta), inp.2))

noncomputable def parseHdrRegion : VerifiedRegion parseHdr :=
  verified_moving_action(parseHdr)

/-! ## Pass 1: edges (split into 2 small row passes + 2-read zip for fast elaboration) -/

abbrev EdgeIn := List ℕ × ℕ × ℕ
abbrev EdgeMeta := (ℕ × ℕ) × (ℕ × ℕ)
abbrev EdgeBounds := Parts × Parts × Parts

def edgeMetaEntry (z : EdgeIn) (e : ℕ) : EdgeMeta :=
  ((read z.1 (10 + 9 * e), read z.1 (11 + 9 * e)),
   (read z.1 (16 + 9 * z.2.2 + 3 * z.2.1 + 3 * e),
    read z.1 (17 + 9 * z.2.2 + 3 * z.2.1 + 3 * e)))

def edgeBoundsEntry (z : EdgeIn) (e : ℕ) : EdgeBounds :=
  ((read z.1 (12 + 9 * e), read z.1 (13 + 9 * e)),
   (read z.1 (14 + 9 * e), read z.1 (15 + 9 * e)),
   (read z.1 (16 + 9 * e), read z.1 (17 + 9 * e)))

def edgeZipEntry (z : ℕ × List EdgeMeta × List EdgeBounds) (e : ℕ) : ParsedEdge :=
  let a := read z.2.1 e
  let b := read z.2.2 e
  (a.1, b, a.2)

def edgeEntry (z : EdgeIn) (e : ℕ) : ParsedEdge :=
  (((read z.1 (10 + 9 * e), read z.1 (11 + 9 * e)),
    ((read z.1 (12 + 9 * e), read z.1 (13 + 9 * e)),
     (read z.1 (14 + 9 * e), read z.1 (15 + 9 * e)),
     (read z.1 (16 + 9 * e), read z.1 (17 + 9 * e))),
    (read z.1 (16 + 9 * z.2.2 + 3 * z.2.1 + 3 * e),
     read z.1 (17 + 9 * z.2.2 + 3 * z.2.1 + 3 * e))))

def edgesWork (z : EdgeIn) : ℕ := 3 * z.2.2 + 4
instance : Growth edgesWork := by unfold edgesWork; infer_instance

def edgeZipWork (z : ℕ × List EdgeMeta × List EdgeBounds) : ℕ := 3 * z.1 + 4
instance : Growth edgeZipWork := by unfold edgeZipWork; infer_instance

noncomputable def edgeMetaRegion :
    VerifiedRegion (fun z : EdgeIn => (z, (List.range z.2.2).map (edgeMetaEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EdgeIn => z.2.2) edgeMetaEntry,
    edgesWork, fill_cost (fun z : EdgeIn => z.2.2) edgeMetaEntry)

set_option maxHeartbeats 2000000 in
-- Compiling `fillRows` over the 6-field `EdgeBounds` row layout.
noncomputable def edgeBoundsRegion :
    VerifiedRegion (fun z : EdgeIn => (z, (List.range z.2.2).map (edgeBoundsEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : EdgeIn => z.2.2) edgeBoundsEntry,
    edgesWork, fill_cost (fun z : EdgeIn => z.2.2) edgeBoundsEntry)

set_option maxHeartbeats 8000000 in
-- Compiling `fillRows` zipping `EdgeMeta` and `EdgeBounds` into the 10-field `ParsedEdge` layout.
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def edgeZipRegion :
    VerifiedRegion (fun z : ℕ × List EdgeMeta × List EdgeBounds =>
      (z, (List.range z.1).map (edgeZipEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List EdgeMeta × List EdgeBounds => z.1)
    edgeZipEntry, edgeZipWork,
    fill_cost (fun z : ℕ × List EdgeMeta × List EdgeBounds => z.1) edgeZipEntry)

def edgePrepZip : ((EdgeIn × List EdgeBounds) × List EdgeMeta) →
    (ℕ × List EdgeMeta × List EdgeBounds) × EdgeIn := fun z =>
  ((z.1.1.2.2, z.2, z.1.2), z.1.1)

def edgePostZip : ((ℕ × List EdgeMeta × List EdgeBounds) × List ParsedEdge) × EdgeIn →
    EdgeIn × List ParsedEdge := fun z => (z.2, z.1.2)

noncomputable def rEdgePrepZip : VerifiedRegion edgePrepZip := verified_moving_action(edgePrepZip)
noncomputable def rEdgePostZip : VerifiedRegion edgePostZip := verified_moving_action(edgePostZip)

noncomputable def edgesRegion :
    VerifiedRegion (fun z : EdgeIn => (z, (List.range z.2.2).map (edgeEntry z))) :=
  ((((edgeMetaRegion.thenDo (edgeBoundsRegion.first (List EdgeMeta))).thenDo
      rEdgePrepZip).thenDo (edgeZipRegion.first EdgeIn)).thenDo rEdgePostZip).congr (fun z => by
    dsimp only [edgePostZip, edgePrepZip]
    refine Prod.ext rfl ?_
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map, List.length_range] at hi
      simp [edgeZipEntry, edgeEntry, edgeMetaEntry, edgeBoundsEntry, Coordinates.read, hi])

/-! ## Pass 2: vertex demands -/

def demandEntry (z : FrontIn × Hdr) (v : ℕ) : Parts :=
  let s := z.1.1
  let bV := 11 + 9 * hdrM z.2 + 3 * v
  (read s bV, read s (bV + 1))

def demandsWork (z : FrontIn × Hdr) : ℕ := 3 * hdrN z.2 + 4
instance : Growth demandsWork := by unfold demandsWork hdrN; infer_instance

noncomputable def demandsRegion :
    VerifiedRegion (fun z : FrontIn × Hdr => (z, (List.range (hdrN z.2)).map (demandEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : FrontIn × Hdr => hdrN z.2) demandEntry,
    demandsWork, fill_cost (fun z : FrontIn × Hdr => hdrN z.2) demandEntry)

/-! ## Pass 3: group block labels -/

def blockEntry (z : FrontIn × Hdr) (j : ℕ) : ℕ :=
  read z.1.1 (17 + 12 * hdrM z.2 + 3 * hdrN z.2 + 2 * j)

def blocksWork (z : FrontIn × Hdr) : ℕ := 3 * hdrJ z.2 + 4
instance : Growth blocksWork := by unfold blocksWork hdrJ; infer_instance

noncomputable def blocksRegion :
    VerifiedRegion (fun z : FrontIn × Hdr => (z, (List.range (hdrJ z.2)).map (blockEntry z))) :=
  verified_bounded(Algorithm.fillRows (fun z : FrontIn × Hdr => hdrJ z.2) blockEntry,
    blocksWork, fill_cost (fun z : FrontIn × Hdr => hdrJ z.2) blockEntry)

/-! ## Pass 4: ascending local ranks and block arity -/

def zeroNatEntry (_ : ℕ) (_ : ℕ) : ℕ := 0
def zeroNatWork (k : ℕ) : ℕ := 3 * k + 4
instance : Growth zeroNatWork := by unfold zeroNatWork; infer_instance

noncomputable def zeroNatRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroNatEntry k))) :=
  verified_bounded(Algorithm.fillRows (fun k : ℕ => k) zeroNatEntry,
    zeroNatWork, fill_cost (fun k : ℕ => k) zeroNatEntry)

abbrev RankIn := ℕ × List ℕ
abbrev RankSt := ℕ × List ℕ × List ℕ

def rankStep (x : RankIn) (st : RankSt) (j : ℕ) : RankSt :=
  let b := read x.2 j
  let c := read st.2.1 b
  (max st.1 (c + 1), st.2.1.set b (c + 1), st.2.2.set j c)

def rankWork (x : RankIn × RankSt) : ℕ := 4 * x.1.1 + 3
instance : Growth rankWork := by unfold rankWork; infer_instance

noncomputable def rankFoldRegion :
    VerifiedRegion (fun x : RankIn × RankSt =>
      (x.1, (List.range x.1.1).foldl (rankStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : RankIn => x.1) rankStep, rankWork,
    foldPlan_cost (fun x : RankIn => x.1) rankStep)

/-! ## Pass 5: circuit directory, total gate count, and max circuit size -/

def zeroDirEntry (_ : ℕ) (_ : ℕ) : ℕ × ℕ × ℕ := (0, 0, 0)
def zeroDirWork (k : ℕ) : ℕ := 3 * k + 4
instance : Growth zeroDirWork := by unfold zeroDirWork; infer_instance

noncomputable def zeroDirRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroDirEntry k))) :=
  verified_bounded(Algorithm.fillRows (fun k : ℕ => k) zeroDirEntry,
    zeroDirWork, fill_cost (fun k : ℕ => k) zeroDirEntry)

abbrev DirSt := (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ)

def dirStep (x : FrontIn × Hdr) (st : DirSt) (B : ℕ) : DirSt :=
  let pos := st.1.1
  let tot := st.1.2.1
  let mx := st.1.2.2
  let sz := read x.1.1 pos - 1
  let out := read x.1.1 (pos + 2)
  ((pos + 3 + 4 * sz, tot + sz, max mx sz), st.2.set B (tot, sz, out))

def dirWork (x : (FrontIn × Hdr) × DirSt) : ℕ := 4 * hdrK x.1.2 + 3
instance : Growth dirWork := by unfold dirWork hdrK; infer_instance

noncomputable def dirFoldRegion :
    VerifiedRegion (fun x : (FrontIn × Hdr) × DirSt =>
      (x.1, (List.range (hdrK x.1.2)).foldl (dirStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : FrontIn × Hdr => hdrK x.2) dirStep, dirWork,
    foldPlan_cost (fun x : FrontIn × Hdr => hdrK x.2) dirStep)

/-! ## Pass 6: single flat `(totalGates + K)`-step gate rewrite & capped degree pass -/

def zeroRowEntry (_ : ℕ) (_ : ℕ) : Rational.RatRow := (0, 0, 0, ((0, 0), 1))
def zeroRowWork (k : ℕ) : ℕ := 3 * k + 4
instance : Growth zeroRowWork := by unfold zeroRowWork; infer_instance

noncomputable def zeroRowRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroRowEntry k))) :=
  verified_bounded(Algorithm.fillRows (fun k : ℕ => k) zeroRowEntry,
    zeroRowWork, fill_cost (fun k : ℕ => k) zeroRowEntry)

/-- `((stream, cap, U, K, steps), ranks, dir)` -/
abbrev GateEnv := (List ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × List (ℕ × ℕ × ℕ)

/-- `((B, i, pos, maxDeg), rows, degs)` -/
abbrev GateSt := (ℕ × ℕ × ℕ × ℕ) × List Rational.RatRow × List ℕ

def gateStep (env : GateEnv) (st : GateSt) (_ : ℕ) : GateSt :=
  let B := st.1.1
  let i := st.1.2.1
  let pos := st.1.2.2.1
  let maxDeg := st.1.2.2.2
  let rows := st.2.1
  let degs := st.2.2
  let K := env.1.2.2.2.1
  if B < K then
    let entry := read env.2.2 B
    let off := entry.1
    let sz := entry.2.1
    let out := entry.2.2
    if i < sz then
      let bG := pos + 3 + 4 * i
      let tag := read env.1.1 (bG + 1)
      let op1 := read env.1.1 (bG + 2)
      let op2 := read env.1.1 (bG + 3)
      let r : Rational.RatRow :=
        if tag = 0 then (0, read env.2.1 op1, 0, ((0, 0), 1))
        else if tag = 1 then (1, 0, 0, ((op1, 0), env.1.2.2.1))
        else (tag, op1, op2, ((0, 0), 1))
      let d1 := read degs (off + op1)
      let d2 := read degs (off + op2)
      let dg :=
        if tag = 0 ∨ tag = 1 then 1
        else if tag = 2 then max d1 d2
        else min env.1.2.1 (d1 + d2)
      let maxDeg' := if i = out then max maxDeg dg else maxDeg
      ((B, i + 1, pos, maxDeg'), rows.set (off + i) r, degs.set (off + i) dg)
    else
      ((B + 1, 0, pos + 3 + 4 * sz, maxDeg), rows, degs)
  else
    st

def gateWork (x : GateEnv × GateSt) : ℕ := 4 * x.1.1.2.2.2.2 + 3
instance : Growth gateWork := by unfold gateWork; infer_instance

set_option maxHeartbeats 4000000 in
-- Compiling the single flat gate-rewrite and degree fold over `RatRow` and `degs`.
noncomputable def gateFoldRegion :
    VerifiedRegion (fun x : GateEnv × GateSt =>
      (x.1, (List.range x.1.1.2.2.2.2).foldl (gateStep x.1) x.2)) :=
  verified_bounded(foldPlan (fun x : GateEnv => x.1.2.2.2.2) gateStep, gateWork,
    foldPlan_cost (fun x : GateEnv => x.1.2.2.2.2) gateStep)

/-! ## Composition of all 6 passes into `frontOut` and `frontRegion` -/

/-- Pure specification of `circFront`: runs passes 0–6 and assembles
`(ParsedCore, CircuitStore)`. -/
def frontOut (inp : FrontIn) : ParsedCore × CircuitStore :=
  let z := parseHdr inp
  let h := z.2
  let edges := (List.range (hdrM h)).map (edgeEntry (z.1.1, hdrN h, hdrM h))
  let demands := (List.range (hdrN h)).map (demandEntry z)
  let blocks := (List.range (hdrJ h)).map (blockEntry z)
  let counts0 := (List.range (hdrK h)).map (zeroNatEntry (hdrK h))
  let ranks0 := (List.range (hdrJ h)).map (zeroNatEntry (hdrJ h))
  let rankRes := (List.range (hdrJ h)).foldl (rankStep (hdrJ h, blocks)) (1, counts0, ranks0)
  let arity := rankRes.1
  let ranks := rankRes.2.2
  let dir0 := (List.range (hdrK h)).map (zeroDirEntry (hdrK h))
  let dirRes := (List.range (hdrK h)).foldl (dirStep z) ((circuitPos0 h, 0, 0), dir0)
  let tot := dirRes.1.2.1
  let maxSize := dirRes.1.2.2
  let dir := dirRes.2
  let rows0 := (List.range tot).map (zeroRowEntry tot)
  let degs0 := (List.range tot).map (zeroNatEntry tot)
  let env : GateEnv := ((z.1.1, hdrTape h + 1, hdrU h, hdrK h, tot + hdrK h), ranks, dir)
  let gateRes :=
    (List.range (tot + hdrK h)).foldl (gateStep env) ((0, 0, circuitPos0 h, 1), rows0, degs0)
  let maxDeg := gateRes.1.2.2.2
  let rows := gateRes.2.1
  let N := 2 + hdrN h + hdrM h + hdrK h + hdrU h + maxSize
  let Rpub := 2 * max N maxDeg
  let Q := max maxSize maxDeg
  let Tbase := maxSize + arity + 1
  ((((hdrN h, hdrM h, hdrJ h, hdrK h), (hdrU h, hdrEps h, hdrDelta h)),
    (2 * maxDeg, 1),
    (Rpub, arity, Tbase),
    edges, demands, blocks),
   (Q, dir, rows))

/- Step-by-step compiled pipeline matching `frontOut` definitionally. -/
section Pipeline

abbrev S1 := (FrontIn × Hdr) × List ParsedEdge
abbrev S2 := ((FrontIn × Hdr) × List Parts) × List ParsedEdge
abbrev S3 := (((FrontIn × Hdr) × List ℕ) × List Parts) × List ParsedEdge
abbrev S4a := (ℕ × ((FrontIn × Hdr) × List ℕ) × List Parts × List ParsedEdge)
abbrev S4b := ((ℕ × List ℕ) × ((FrontIn × Hdr) × List ℕ) × List Parts × List ParsedEdge)
abbrev S4c := (ℕ × List ℕ × ((FrontIn × Hdr) × List ℕ) × List Parts × List ParsedEdge)
abbrev S4d := ((ℕ × List ℕ) × List ℕ × ((FrontIn × Hdr) × List ℕ) × List Parts × List ParsedEdge)
abbrev S4e := (RankIn × RankSt) × (FrontIn × Hdr) × List Parts × List ParsedEdge
abbrev S4f := (RankIn × RankSt) × (FrontIn × Hdr) × List Parts × List ParsedEdge
abbrev S5a := ℕ × ((FrontIn × Hdr) × (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S5b := (ℕ × List (ℕ × ℕ × ℕ)) ×
  ((FrontIn × Hdr) × (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S5c := ((FrontIn × Hdr) × DirSt) × ((ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S6a := ℕ × ((FrontIn × Hdr) × (ℕ × ℕ × List (ℕ × ℕ × ℕ)) ×
  (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S6b := (ℕ × List Rational.RatRow) × ((FrontIn × Hdr) × (ℕ × ℕ × List (ℕ × ℕ × ℕ)) ×
  (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S6c := ℕ × (List Rational.RatRow × (FrontIn × Hdr) × (ℕ × ℕ × List (ℕ × ℕ × ℕ)) ×
  (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S6d := (ℕ × List ℕ) × (List Rational.RatRow × (FrontIn × Hdr) ×
  (ℕ × ℕ × List (ℕ × ℕ × ℕ)) × (ℕ × List ℕ × List ℕ) × List Parts × List ParsedEdge)
abbrev S6e := (GateEnv × GateSt) × (Hdr × ℕ × ℕ × List ℕ × List Parts × List ParsedEdge)

def p01a : FrontIn × Hdr → EdgeIn × (ℕ × Hdr) := fun z =>
  ((z.1.1, hdrN z.2, hdrM z.2), (z.1.2, z.2))
def p01b : (EdgeIn × List ParsedEdge) × (ℕ × Hdr) → S1 := fun z =>
  (((z.1.1.1, z.2.1), z.2.2), z.1.2)
def p12 : S1 → (FrontIn × Hdr) × List ParsedEdge := id
def p23 : S2 → (FrontIn × Hdr) × List Parts × List ParsedEdge := fun x => (x.1.1, x.1.2, x.2)
def p34a : S3 → S4a := fun x => (hdrK x.1.1.1.2, x.1.1, x.1.2, x.2)
def p4bc : S4b → S4c := fun x => (hdrJ x.2.1.1.2, x.1.2, x.2.1, x.2.2.1, x.2.2.2)
def p4de : S4d → S4e := fun x =>
  (((hdrJ x.2.2.1.1.2, x.2.2.1.2), (1, x.2.1, x.1.2)),
   x.2.2.1.1, x.2.2.2.1, x.2.2.2.2)
def p45a : S4f → S5a := fun x =>
  (hdrK x.2.1.2, (x.2.1, (x.1.2.1, x.1.2.2.2, x.1.1.2), x.2.2.1, x.2.2.2))
def p5bc : S5b → S5c := fun x =>
  ((x.2.1, ((circuitPos0 x.2.1.2, 0, 0), x.1.2)), x.2.2)
def p56a : S5c → S6a := fun x =>
  (x.1.2.1.2.1, (x.1.1, (x.1.2.1.2.1, x.1.2.1.2.2, x.1.2.2), x.2))
def p6bc : S6b → S6c := fun x => (x.2.2.1.1, (x.1.2, x.2))
def p6de : S6d → S6e := fun x =>
  let h := x.2.2.1.2
  let tot := x.2.2.2.1.1
  let maxSize := x.2.2.2.1.2.1
  let dir := x.2.2.2.1.2.2
  let arity := x.2.2.2.2.1.1
  let ranks := x.2.2.2.2.1.2.1
  let blocks := x.2.2.2.2.1.2.2
  let demands := x.2.2.2.2.2.1
  let edges := x.2.2.2.2.2.2
  ((((x.2.2.1.1.1, hdrTape h + 1, hdrU h, hdrK h, tot + hdrK h), ranks, dir),
    ((0, 0, circuitPos0 h, 1), x.2.1, x.1.2)),
   (h, maxSize, arity, blocks, demands, edges))

def pFinish : S6e → ParsedCore × CircuitStore := fun x =>
  let h := x.2.1
  let maxSize := x.2.2.1
  let arity := x.2.2.2.1
  let blocks := x.2.2.2.2.1
  let demands := x.2.2.2.2.2.1
  let edges := x.2.2.2.2.2.2
  let dir := x.1.1.2.2
  let maxDeg := x.1.2.1.2.2.2
  let rows := x.1.2.2.1
  let N := 2 + hdrN h + hdrM h + hdrK h + hdrU h + maxSize
  let Rpub := 2 * max N maxDeg
  let Q := max maxSize maxDeg
  let Tbase := maxSize + arity + 1
  ((((hdrN h, hdrM h, hdrJ h, hdrK h), (hdrU h, hdrEps h, hdrDelta h)),
    (2 * maxDeg, 1),
    (Rpub, arity, Tbase),
    edges, demands, blocks),
   (Q, dir, rows))

noncomputable def r01a : VerifiedRegion p01a := verified_moving_action(p01a)
noncomputable def r01b : VerifiedRegion p01b := verified_moving_action(p01b)
noncomputable def r34a : VerifiedRegion p34a := verified_moving_action(p34a)
noncomputable def r4bc : VerifiedRegion p4bc := verified_moving_action(p4bc)
noncomputable def r4de : VerifiedRegion p4de := verified_moving_action(p4de)
noncomputable def r45a : VerifiedRegion p45a := verified_moving_action(p45a)
noncomputable def r5bc : VerifiedRegion p5bc := verified_moving_action(p5bc)
noncomputable def r56a : VerifiedRegion p56a := verified_moving_action(p56a)
noncomputable def r6bc : VerifiedRegion p6bc := verified_moving_action(p6bc)
noncomputable def r6de : VerifiedRegion p6de := verified_moving_action(p6de)
noncomputable def rFinish : VerifiedRegion pFinish := verified_moving_action(pFinish)

def out1 (inp : FrontIn) : S1 :=
  let z := parseHdr inp
  (z, (List.range (hdrM z.2)).map (edgeEntry (z.1.1, hdrN z.2, hdrM z.2)))

def out2 (inp : FrontIn) : S2 :=
  let s1 := out1 inp
  ((s1.1, (List.range (hdrN s1.1.2)).map (demandEntry s1.1)), s1.2)

def out3 (inp : FrontIn) : S3 :=
  let s2 := out2 inp
  (((s2.1.1, (List.range (hdrJ s2.1.1.2)).map (blockEntry s2.1.1)), s2.1.2), s2.2)

def out4 (inp : FrontIn) : S4d :=
  let s3 := out3 inp
  let h := s3.1.1.1.2
  ((hdrJ h, (List.range (hdrJ h)).map (zeroNatEntry (hdrJ h))),
   (List.range (hdrK h)).map (zeroNatEntry (hdrK h)),
   s3.1.1, s3.1.2, s3.2)

def out5 (inp : FrontIn) : S5b :=
  let s4 := out4 inp
  let z := s4.2.2.1.1
  let h := z.2
  let bl := s4.2.2.1.2
  let rk := (List.range (hdrJ h)).foldl (rankStep (hdrJ h, bl)) (1, s4.2.1, s4.1.2)
  ((hdrK h, (List.range (hdrK h)).map (zeroDirEntry (hdrK h))),
   (z, (rk.1, rk.2.2, bl), s4.2.2.2.1, s4.2.2.2.2))

def out6 (inp : FrontIn) : S6b :=
  let s5 := out5 inp
  let z := s5.2.1
  let h := z.2
  let dr := (List.range (hdrK h)).foldl (dirStep z) ((circuitPos0 h, 0, 0), s5.1.2)
  let tot := dr.1.2.1
  ((tot, (List.range tot).map (zeroRowEntry tot)),
   (z, (tot, dr.1.2.2, dr.2), s5.2.2))

def out7 (inp : FrontIn) : S6e :=
  let s6 := out6 inp
  let z := s6.2.1
  let h := z.2
  let tot := s6.2.2.1.1
  let maxSize := s6.2.2.1.2.1
  let dir := s6.2.2.1.2.2
  let arity := s6.2.2.2.1.1
  let ranks := s6.2.2.2.1.2.1
  let bl := s6.2.2.2.1.2.2
  let env : GateEnv := ((z.1.1, hdrTape h + 1, hdrU h, hdrK h, tot + hdrK h), ranks, dir)
  let degs0 := (List.range tot).map (zeroNatEntry tot)
  let gr := (List.range (tot + hdrK h)).foldl (gateStep env)
    ((0, 0, circuitPos0 h, 1), s6.1.2, degs0)
  ((env, gr), (h, maxSize, arity, bl, s6.2.2.2.2.1, s6.2.2.2.2.2))

noncomputable def step01 : VerifiedRegion out1 :=
  (((parseHdrRegion.thenDo r01a).thenDo (edgesRegion.first (ℕ × Hdr))).thenDo r01b).congr
    (fun _ => rfl)
noncomputable def step02 : VerifiedRegion out2 :=
  (step01.thenDo (demandsRegion.first (List ParsedEdge))).congr (fun _ => rfl)
noncomputable def step03 : VerifiedRegion out3 :=
  (step02.thenDo ((blocksRegion.first (List Parts)).first (List ParsedEdge))).congr (fun _ => rfl)
noncomputable def step04 : VerifiedRegion out4 :=
  ((((step03.thenDo r34a).thenDo (zeroNatRegion.first _)).thenDo r4bc).thenDo
    (zeroNatRegion.first _)).congr (fun _ => rfl)
noncomputable def step05 : VerifiedRegion out5 :=
  ((((step04.thenDo r4de).thenDo (rankFoldRegion.first _)).thenDo r45a).thenDo
    (zeroDirRegion.first _)).congr (fun _ => rfl)
noncomputable def step06 : VerifiedRegion out6 :=
  ((((step05.thenDo r5bc).thenDo (dirFoldRegion.first _)).thenDo r56a).thenDo
    (zeroRowRegion.first _)).congr (fun _ => rfl)
noncomputable def step07 : VerifiedRegion out7 :=
  ((((step06.thenDo r6bc).thenDo (zeroNatRegion.first _)).thenDo r6de).thenDo
    (gateFoldRegion.first _)).congr (fun _ => rfl)

noncomputable def frontRegion : VerifiedRegion frontOut :=
  (step07.thenDo rFinish).congr (fun _ => rfl)

theorem frontRegion_cost (inp : FrontIn) :
    let h := (parseHdr inp).2
    let dir0 := (List.range (hdrK h)).map (zeroDirEntry (hdrK h))
    let tot := ((List.range (hdrK h)).foldl (dirStep (parseHdr inp))
      ((circuitPos0 h, 0, 0), dir0)).1.2.1
    frontRegion.plan.cost inp ≤
      28 * (hdrN h + hdrM h + hdrJ h + hdrK h + tot + 1) + 80 := by
  have he : ∀ z : EdgeIn, edgesRegion.plan.cost z = 9 * z.2.2 + 14 := fun z => by
    unfold edgesRegion
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.first_cost]
    change edgesWork z + edgesWork z + 1 + edgeZipWork (z.2.2, _, _) + 1 = _
    unfold edgesWork edgeZipWork
    omega
  have h1 : step01.plan.cost inp = 9 * hdrM (parseHdr inp).2 + 17 := by
    unfold step01
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, he]
    change 1 + 1 + (9 * hdrM (parseHdr inp).2 + 14) + 1 = _
    omega
  have h2 : step02.plan.cost inp =
      9 * hdrM (parseHdr inp).2 + 3 * hdrN (parseHdr inp).2 + 21 := by
    unfold step02
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, h1]
    change _ + demandsWork (parseHdr inp) = _
    unfold demandsWork
    omega
  have h3 : step03.plan.cost inp =
      9 * hdrM (parseHdr inp).2 + 3 * hdrN (parseHdr inp).2 + 3 * hdrJ (parseHdr inp).2 + 25 := by
    unfold step03
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.first_cost, h2]
    change _ + blocksWork (parseHdr inp) = _
    unfold blocksWork
    omega
  have h4 : step04.plan.cost inp =
      9 * hdrM (parseHdr inp).2 + 3 * hdrN (parseHdr inp).2 + 6 * hdrJ (parseHdr inp).2 +
        3 * hdrK (parseHdr inp).2 + 35 := by
    unfold step04
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.first_cost, h3]
    change _ + 1 + zeroNatWork (hdrK (parseHdr inp).2) + 1 +
      zeroNatWork (hdrJ (parseHdr inp).2) = _
    unfold zeroNatWork
    omega
  have h5 : step05.plan.cost inp =
      9 * hdrM (parseHdr inp).2 + 3 * hdrN (parseHdr inp).2 + 10 * hdrJ (parseHdr inp).2 +
        6 * hdrK (parseHdr inp).2 + 44 := by
    unfold step05
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.first_cost, h4]
    change _ + 1 + rankWork ((hdrJ (parseHdr inp).2, _), _) + 1 +
      zeroDirWork (hdrK (parseHdr inp).2) = _
    unfold rankWork zeroDirWork
    dsimp only
    omega
  have h6 : step06.plan.cost inp =
      9 * hdrM (parseHdr inp).2 + 3 * hdrN (parseHdr inp).2 + 10 * hdrJ (parseHdr inp).2 +
        10 * hdrK (parseHdr inp).2 +
        3 * ((List.range (hdrK (parseHdr inp).2)).foldl (dirStep (parseHdr inp))
          ((circuitPos0 (parseHdr inp).2, 0, 0),
           (List.range (hdrK (parseHdr inp).2)).map (zeroDirEntry (hdrK (parseHdr inp).2)))).1.2.1 +
        53 := by
    unfold step06
    rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.first_cost, h5]
    change _ + 1 + dirWork (parseHdr inp, _) + 1 + zeroRowWork _ = _
    unfold dirWork zeroRowWork
    change _ + 1 + (4 * hdrK (parseHdr inp).2 + 3) + 1 +
      (3 * ((List.range (hdrK (parseHdr inp).2)).foldl (dirStep (parseHdr inp))
        ((circuitPos0 (parseHdr inp).2, 0, 0),
         (List.range (hdrK (parseHdr inp).2)).map (zeroDirEntry (hdrK (parseHdr inp).2)))).1.2.1 +
        4) = _
    omega
  unfold frontRegion
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  unfold step07
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.first_cost, h6]
  change _ + 1 + zeroNatWork _ + 1 + gateWork _ + 1 ≤ _
  unfold zeroNatWork gateWork
  change _ + 1 +
      (3 * ((List.range (hdrK (parseHdr inp).2)).foldl (dirStep (parseHdr inp))
        ((circuitPos0 (parseHdr inp).2, 0, 0),
         (List.range (hdrK (parseHdr inp).2)).map (zeroDirEntry (hdrK (parseHdr inp).2)))).1.2.1 +
        4) + 1 +
      (4 * (((List.range (hdrK (parseHdr inp).2)).foldl (dirStep (parseHdr inp))
        ((circuitPos0 (parseHdr inp).2, 0, 0),
         (List.range (hdrK (parseHdr inp).2)).map (zeroDirEntry (hdrK (parseHdr inp).2)))).1.2.1 +
        hdrK (parseHdr inp).2) + 3) + 1 ≤ _
  omega

end Pipeline

end BlockFlow.Word.Program.CircFront
