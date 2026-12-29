import BlockFlow.Word.Applications.Multi.Pipeline
import BlockFlow.Word.Applications.Multi.KMultiBFSBase

/-!
# WP7c: Compiled `O(n + m)` CSR builder and BFS regions (`Multi/KMultiBFS.lean`)

Provides verified small-word `VerifiedRegion`s running in `O(n + m + 1)` steps:
1. `zerosRegion`: builds `List.replicate k 0` in `6 * k + 5` steps.
2. `bilinearEnv`: polynomial `Envelope` (`m * (i + 1) + m + i`) for prefix-sum / accumulation loops.
3. `buildCSR` / `buildCSRRegion`: builds CSR `(off, adj)` for either outgoing (`fieldOff = 1`)
   or incoming (`fieldOff = 2`) edges directly from `Code.encode KMultiflowData.sections`.
4. `runBFS` / `runBFSRegion`: breadth-first search from `root` on a CSR graph in `≤ n + m`
   countdown iterations, proving termination (`qHead = qTail`), closure of `vis`, queue bijection,
   and topological parent-edge tree property (`pos(parent) < pos(v)`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open BlockFlow.Word.Applications.Direct

/-! ## 1. `zerosRegion` and `bilinearEnv` (imported from `KMultiBFSBase`) -/

/-! ## 2. `O(n + m)` CSR builder (`buildCSR`, `buildCSRRegion`) -/

/-- State of degree-counting pass: `((rem, e, fieldOff), raw, deg)`. -/
private abbrev CsrDegState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ

private def csrDegRem (s : CsrDegState) : ℕ := s.1.1
private def csrDegFlag (_ : CsrDegState) : ℕ := 0

private def csrDegStep (s : CsrDegState) : CsrDegState :=
  let rem := s.1.1
  let e := s.1.2.1
  let foff := s.1.2.2
  let raw := s.2.1
  let deg := s.2.2
  let u := raw.getD (9 + 4 * e + foff) 0
  ((rem - 1, e + 1, foff), raw, deg.set u (deg.getD u 0 + 1))

private noncomputable def csrDegStepRegion : VerifiedRegion csrDegStep :=
  verified_action(csrDegStep)

private noncomputable def csrDegProbe : CheckedProbe (Countdown.more csrDegRem csrDegFlag) :=
  compile_checked_probe(Countdown.more csrDegRem csrDegFlag)

private def csrDegBound : IterationBound (Kernel.call csrDegStep csrDegStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨by simpa using h11, by simpa using h121, h122, h21, by simpa using h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, he, hf, hraw, hdeg⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hpos : 0 < m + k := by omega
    have hdv : s.2.2.getD (s.2.1.getD (9 + 4 * s.1.2.1 + s.1.2.2) 0) 0 < m + k := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hdeg (SizeOK.nat_iff.mpr hpos))
    refine ⟨SizeOK.nat_iff.mpr (by unfold csrDegStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold csrDegStep; dsimp only; omega),
      hf, hraw,
      SizeOK.rowSet (hdeg.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, he, hf, hraw, hdeg⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
      SizeOK.pair_iff.mpr ⟨he.widen (by omega), hf.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨hraw.widen (by omega), hdeg.widen (by omega)⟩⟩

private instance : Growth csrDegRem := by unfold csrDegRem; infer_instance

private noncomputable def csrDegLoopRegion :
    VerifiedRegion (Countdown.output csrDegRem csrDegFlag csrDegStep) :=
  VerifiedRegion.countdown csrDegRem csrDegFlag csrDegStep csrDegStepRegion csrDegProbe
    (fun _ _ => rfl) csrDegBound

/-- State of prefix-sum pass: `((rem, u, acc), deg, off, cur)`. -/
private abbrev CsrPreState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

private def csrPreRem (s : CsrPreState) : ℕ := s.1.1
private def csrPreFlag (_ : CsrPreState) : ℕ := 0

private def csrPreStep (s : CsrPreState) : CsrPreState :=
  let rem := s.1.1
  let u := s.1.2.1
  let acc := s.1.2.2
  let deg := s.2.1
  let off := s.2.2.1
  let cur := s.2.2.2
  let acc' := acc + deg.getD u 0
  ((rem - 1, u + 1, acc'), deg, off.set (u + 1) acc', cur.set (u + 1) acc')

private noncomputable def csrPreStepRegion : VerifiedRegion csrPreStep :=
  verified_action(csrPreStep)

private noncomputable def csrPreProbe : CheckedProbe (Countdown.more csrPreRem csrPreFlag) :=
  compile_checked_probe(Countdown.more csrPreRem csrPreFlag)

private def csrPreBound : IterationBound (Kernel.call csrPreStep csrPreStepRegion.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    SizeOK m s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m * (k + 1) + 1) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m * (k + 1) + 1) s.2.2.1 ∧ SizeOK (m * (k + 1) + 1) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨h11, by simpa using h121, h122.widen (by omega),
      h21, h221.widen (by omega), h222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hu, hacc, hdeg, hoff, hcur⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have huv := SizeOK.nat_iff.mp hu
    have haccv := SizeOK.nat_iff.mp hacc
    have hmpos : 0 < m := by omega
    have hdegv : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hdeg (SizeOK.nat_iff.mpr hmpos))
    have hsum : s.1.2.2 + s.2.1.getD s.1.2.1 0 < m * (k + 1 + 1) + 1 := by
      have : m * (k + 1 + 1) = m * (k + 1) + m := by ring
      omega
    have hw : m * (k + 1) + 1 ≤ m * (k + 1 + 1) + 1 := by
      have : m * (k + 1 + 1) = m * (k + 1) + m := by ring
      omega
    refine ⟨SizeOK.nat_iff.mpr (by unfold csrPreStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold csrPreStep; dsimp only; omega),
      SizeOK.nat_iff.mpr hsum,
      hdeg,
      SizeOK.rowSet (hoff.widen hw) (SizeOK.nat_iff.mpr hsum),
      SizeOK.rowSet (hcur.widen hw) (SizeOK.nat_iff.mpr hsum)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hu, hacc, hdeg, hoff, hcur⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    change SizeOK (m * (k + 1) + m + k) s
    have h1 : m + k ≤ m * (k + 1) + m + k := by omega
    have h2 : m * (k + 1) + 1 ≤ m * (k + 1) + m + k := by omega
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hu.widen h1, hacc.widen h2⟩⟩,
      SizeOK.pair_iff.mpr ⟨hdeg.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hoff.widen h2, hcur.widen h2⟩⟩⟩

private instance : Growth csrPreRem := by unfold csrPreRem; infer_instance

private noncomputable def csrPreLoopRegion :
    VerifiedRegion (Countdown.output csrPreRem csrPreFlag csrPreStep) :=
  VerifiedRegion.countdown csrPreRem csrPreFlag csrPreStep csrPreStepRegion csrPreProbe
    (fun _ _ => rfl) csrPreBound

/-- State of adjacency-fill pass: `((rem, e, fieldOff), raw, cur, adj)`. -/
private abbrev CsrFillState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

private def csrFillRem (s : CsrFillState) : ℕ := s.1.1
private def csrFillFlag (_ : CsrFillState) : ℕ := 0

private def csrFillStep (s : CsrFillState) : CsrFillState :=
  let rem := s.1.1
  let e := s.1.2.1
  let foff := s.1.2.2
  let raw := s.2.1
  let cur := s.2.2.1
  let adj := s.2.2.2
  let u := raw.getD (9 + 4 * e + foff) 0
  let p := cur.getD u 0
  ((rem - 1, e + 1, foff), raw, cur.set u (p + 1), adj.set p e)

private noncomputable def csrFillStepRegion : VerifiedRegion csrFillStep :=
  verified_action(csrFillStep)

private noncomputable def csrFillProbe : CheckedProbe (Countdown.more csrFillRem csrFillFlag) :=
  compile_checked_probe(Countdown.more csrFillRem csrFillFlag)

private def csrFillBound : IterationBound (Kernel.call csrFillStep csrFillStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, h122, h21,
      by simpa using h221, by simpa using h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, he, hf, hraw, hcur, hadj⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hpos : 0 < m + k := by omega
    have hpv : s.2.2.1.getD (s.2.1.getD (9 + 4 * s.1.2.1 + s.1.2.2) 0) 0 < m + k := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hcur (SizeOK.nat_iff.mpr hpos))
    refine ⟨SizeOK.nat_iff.mpr (by unfold csrFillStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold csrFillStep; dsimp only; omega),
      hf, hraw,
      SizeOK.rowSet (hcur.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
      SizeOK.rowSet (hadj.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, he, hf, hraw, hcur, hadj⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
      SizeOK.pair_iff.mpr ⟨he.widen (by omega), hf.widen (by omega)⟩⟩,
      SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcur.widen (by omega), hadj.widen (by omega)⟩⟩⟩

private instance : Growth csrFillRem := by unfold csrFillRem; infer_instance

private noncomputable def csrFillLoopRegion :
    VerifiedRegion (Countdown.output csrFillRem csrFillFlag csrFillStep) :=
  VerifiedRegion.countdown csrFillRem csrFillFlag csrFillStep csrFillStepRegion csrFillProbe
    (fun _ _ => rfl) csrFillBound

/-- Build CSR `(off, adj)` from `(raw, n, m, fieldOff)`. -/
def buildCSR (x : List ℕ × ℕ × ℕ × ℕ) : List ℕ × List ℕ :=
  let raw := x.1
  let n := x.2.1
  let m := x.2.2.1
  let foff := x.2.2.2
  let deg0 := List.replicate n 0
  let s1 := Countdown.output csrDegRem csrDegFlag csrDegStep ((m, 0, foff), raw, deg0)
  let deg := s1.2.2
  let off0 := List.replicate (n + 1) 0
  let cur0 := List.replicate (n + 1) 0
  let s2 := Countdown.output csrPreRem csrPreFlag csrPreStep ((n, 0, 0), deg, off0, cur0)
  let off := s2.2.2.1
  let cur := s2.2.2.2
  let adj0 := List.replicate m 0
  let s3 := Countdown.output csrFillRem csrFillFlag csrFillStep ((m, 0, foff), s1.2.1, cur, adj0)
  (off, s3.2.2.2)

private abbrev CsrMeta := List ℕ × ℕ × ℕ × ℕ

private def csrStage0 (x : CsrMeta) : ℕ × CsrMeta := (x.2.1, x)
private def csrStage1 (z : List ℕ × CsrMeta) : CsrDegState × (ℕ × ℕ × ℕ) :=
  (((z.2.2.2.1, 0, z.2.2.2.2), z.2.1, z.1), (z.2.2.1, z.2.2.2.1, z.2.2.2.2))
private def csrStage2 (z : CsrDegState × (ℕ × ℕ × ℕ)) :
    ℕ × (List ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  (z.2.1 + 1, (z.1.2.2, z.1.2.1, z.2))
private def csrStage3 (z : List ℕ × (List ℕ × List ℕ × ℕ × ℕ × ℕ)) :
    ℕ × (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  (z.2.2.2.1 + 1, (z.1, z.2))
private def csrStage4 (z : List ℕ × (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ)) :
    CsrPreState × (List ℕ × ℕ × ℕ) :=
  (((z.2.2.2.2.1, 0, 0), z.2.2.1, z.2.1, z.1), (z.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))
private def csrStage5 (z : CsrPreState × (List ℕ × ℕ × ℕ)) :
    ℕ × (List ℕ × List ℕ × List ℕ × ℕ × ℕ) :=
  (z.2.2.1, (z.1.2.2.1, z.1.2.2.2, z.2.1, z.2.2))
private def csrStage6 (z : List ℕ × (List ℕ × List ℕ × List ℕ × ℕ × ℕ)) :
    CsrFillState × List ℕ :=
  (((z.2.2.2.2.1, 0, z.2.2.2.2.2), z.2.2.2.1, z.2.2.1, z.1), z.2.1)
private def csrStage7 (z : CsrFillState × List ℕ) : List ℕ × List ℕ :=
  (z.2, z.1.2.2.2)

/-- Compiled `O(n + m + 1)` region computing `buildCSR`. -/
noncomputable def buildCSRRegion : VerifiedRegion buildCSR :=
  ((((((((((((((verified_action(csrStage0)).thenDo
    (zerosRegion.first CsrMeta)).thenDo
    (verified_action(csrStage1))).thenDo
    (csrDegLoopRegion.first (ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage2))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage3))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage4))).thenDo
    (csrPreLoopRegion.first (List ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage5))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × List ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage6))).thenDo
    (csrFillLoopRegion.first (List ℕ))).thenDo
    (verified_action(csrStage7)) |>.congr (fun _ => rfl)

private def csrStage7Keep (z : CsrFillState × List ℕ) : (List ℕ × List ℕ) × List ℕ :=
  ((z.2, z.1.2.2.2), z.1.2.1)

/-- Variant of `buildCSR` that retains `raw` for zero-aliasing region composition. -/
def buildCSRKeep (x : List ℕ × ℕ × ℕ × ℕ) : (List ℕ × List ℕ) × List ℕ :=
  (buildCSR x, x.1)

private theorem csrDeg_raw (k : ℕ) (s : CsrDegState) :
    (Countdown.run csrDegFlag csrDegStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · exact ih (csrDegStep s)
    · rfl

private theorem csrFill_raw (k : ℕ) (s : CsrFillState) :
    (Countdown.run csrFillFlag csrFillStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · exact ih (csrFillStep s)
    · rfl

/-- Compiled `O(n + m + 1)` region computing `buildCSRKeep` without aliasing `raw`. -/
noncomputable def buildCSRKeepRegion : VerifiedRegion buildCSRKeep :=
  ((((((((((((((verified_action(csrStage0)).thenDo
    (zerosRegion.first CsrMeta)).thenDo
    (verified_action(csrStage1))).thenDo
    (csrDegLoopRegion.first (ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage2))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage3))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage4))).thenDo
    (csrPreLoopRegion.first (List ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage5))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × List ℕ × ℕ × ℕ))).thenDo
    (verified_action(csrStage6))).thenDo
    (csrFillLoopRegion.first (List ℕ))).thenDo
    (verified_action(csrStage7Keep)) |>.congr (fun x => by
      refine Prod.ext rfl ?_
      change (Countdown.run csrFillFlag csrFillStep x.2.2.1 _).2.1 = x.1
      rw [csrFill_raw]
      exact csrDeg_raw _ _)

theorem buildCSRRegion_cost (x : List ℕ × ℕ × ℕ × ℕ) :
    buildCSRRegion.plan.cost x ≤ 25 * (x.2.1 + x.2.2.1 + 1) + 40 := by
  set n := x.2.1
  set m := x.2.2.1
  have hc1 := zerosRegion_cost n
  have hc2 := countdown_charge_le_const_one csrDegFlag csrDegStep m
    ((m, 0, x.2.2.2), x.1, List.replicate n 0)
  have hc3 := zerosRegion_cost (n + 1)
  have hc4 := zerosRegion_cost (n + 1)
  have hc5 := countdown_charge_le_const_one csrPreFlag csrPreStep n
    ((n, 0, 0),
      (Countdown.output csrDegRem csrDegFlag csrDegStep
        ((m, 0, x.2.2.2), x.1, List.replicate n 0)).2.2,
      List.replicate (n + 1) 0, List.replicate (n + 1) 0)
  have hc6 := zerosRegion_cost m
  have hc7 := countdown_charge_le_const_one csrFillFlag csrFillStep m
    ((m, 0, x.2.2.2),
      (Countdown.output csrDegRem csrDegFlag csrDegStep
        ((m, 0, x.2.2.2), x.1, List.replicate n 0)).2.1,
      (Countdown.output csrPreRem csrPreFlag csrPreStep
        ((n, 0, 0),
          (Countdown.output csrDegRem csrDegFlag csrDegStep
            ((m, 0, x.2.2.2), x.1, List.replicate n 0)).2.2,
          List.replicate (n + 1) 0, List.replicate (n + 1) 0)).2.2.2,
      List.replicate m 0)
  change ((((((((((((((1 + zerosRegion.plan.cost n) + 1) +
    Countdown.metered csrDegRem csrDegFlag csrDegStep (fun _ => 1) _) + 1) +
    zerosRegion.plan.cost (n + 1)) + 1) +
    zerosRegion.plan.cost (n + 1)) + 1) +
    Countdown.metered csrPreRem csrPreFlag csrPreStep (fun _ => 1) _) + 1) +
    zerosRegion.plan.cost m) + 1) +
    Countdown.metered csrFillRem csrFillFlag csrFillStep (fun _ => 1) _) + 1) ≤ _
  unfold Countdown.metered
  dsimp only [csrStage0, csrStage1, csrStage2, csrStage3, csrStage4, csrStage5, csrStage6,
    csrDegRem, csrPreRem, csrFillRem]
  dsimp only [Countdown.output, csrDegRem, csrPreRem, csrFillRem, n, m] at hc1 hc2 hc3 hc4 hc5 hc6 hc7 ⊢
  omega

theorem buildCSRKeepRegion_cost (x : List ℕ × ℕ × ℕ × ℕ) :
    buildCSRKeepRegion.plan.cost x ≤ 25 * (x.2.1 + x.2.2.1 + 1) + 40 :=
  buildCSRRegion_cost x

/-- Exact specification of `buildCSR` on a directed graph encoded in `raw`. -/
-- `CSRSpec` imported from `KMultiBFSBase`.

theorem buildCSR_spec {n m : ℕ} (raw : List ℕ) (fieldOff : ℕ)
    (endpoint : Fin m → Fin n)
    (hraw : ∀ e : Fin m, raw.getD (9 + 4 * e.val + fieldOff) 0 = (endpoint e).val) :
    let res := buildCSR (raw, n, m, fieldOff)
    CSRSpec endpoint res.1 res.2 := by
  -- Pass 1: degree counts
  let degPref (k : ℕ) (u : Fin n) : ℕ :=
    (Finset.univ.filter fun e : Fin m => e.val < k ∧ endpoint e = u).card
  have hpass1 : ∀ (rem idx : ℕ) (deg : List ℕ),
      idx + rem = m → deg.length = n →
      (∀ u : Fin n, deg.getD u.val 0 = degPref idx u) →
      let fin := Countdown.run csrDegFlag csrDegStep rem ((rem, idx, fieldOff), raw, deg)
      fin.2.1 = raw ∧ fin.2.2.length = n ∧ ∀ u : Fin n, fin.2.2.getD u.val 0 = degPref m u := by
    intro rem
    induction rem with
    | zero =>
      intro idx deg hsum hlen hdeg
      have : idx = m := by omega
      subst this
      exact ⟨rfl, hlen, hdeg⟩
    | succ rem ih =>
      intro idx deg hsum hlen hdeg
      simp only [Countdown.run, csrDegFlag, if_true]
      have hidx : idx < m := by omega
      let e0 : Fin m := ⟨idx, hidx⟩
      have hu0 : raw.getD (9 + 4 * idx + fieldOff) 0 = (endpoint e0).val := hraw e0
      refine ih (idx + 1) _ (by omega) (by simp [csrDegStep, hlen]) (fun u => ?_)
      dsimp only [csrDegStep]
      rw [hu0]
      by_cases hu : u = endpoint e0
      · subst hu
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen.symm ▸ (endpoint e0).isLt),
          Option.getD_some, hdeg (endpoint e0)]
        have hset : Finset.univ.filter (fun e : Fin m => e.val < idx + 1 ∧ endpoint e = endpoint e0) =
            insert e0 (Finset.univ.filter fun e : Fin m => e.val < idx ∧ endpoint e = endpoint e0) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases he : e.val = idx
            · left; exact Fin.ext he
            · right; exact ⟨by omega, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by simp [e0], rfl⟩
            · exact ⟨by omega, h2⟩
        have hnot : e0 ∉ Finset.univ.filter (fun e : Fin m => e.val < idx ∧ endpoint e = endpoint e0) := by
          simp [e0]
        dsimp only [degPref]
        rw [hset, Finset.card_insert_of_notMem hnot]
      · have hne : (endpoint e0).val ≠ u.val := fun h => hu (Fin.ext h.symm)
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
          hdeg u]
        dsimp only [degPref]
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases he : e.val = idx
          · exfalso; apply hu; rw [← h2]; exact congrArg endpoint (Fin.ext he)
          · omega
  have h1 := hpass1 m 0 (List.replicate n 0) (by omega) (by simp)
    (fun u => by simp [degPref])
  set s1 := Countdown.output csrDegRem csrDegFlag csrDegStep
    ((m, 0, fieldOff), raw, List.replicate n 0)
  have hs1_raw : s1.2.1 = raw := h1.1
  have hs1_len : s1.2.2.length = n := h1.2.1
  have hs1_deg : ∀ u : Fin n, s1.2.2.getD u.val 0 =
      (Finset.univ.filter fun e : Fin m => endpoint e = u).card := fun u => by
    change (Countdown.run csrDegFlag csrDegStep m
      ((m, 0, fieldOff), raw, List.replicate n 0)).2.2.getD u.val 0 = _
    rw [h1.2.2 u]; dsimp only [degPref]; congr 1; ext e; simp [e.isLt]
  -- Pass 2: prefix sums
  let prefSum (k : ℕ) : ℕ :=
    (Finset.univ.filter fun e : Fin m => (endpoint e).val < k).card
  have hpref_succ : ∀ u : Fin n,
      prefSum (u.val + 1) = prefSum u.val + (Finset.univ.filter fun e : Fin m => endpoint e = u).card := by
    intro u
    have hdisj : Disjoint
        (Finset.univ.filter fun e : Fin m => (endpoint e).val < u.val)
        (Finset.univ.filter fun e : Fin m => endpoint e = u) := by
      rw [Finset.disjoint_filter]
      intro e _ h1 h2; rw [h2] at h1; omega
    have hunion : (Finset.univ.filter fun e : Fin m => (endpoint e).val < u.val + 1) =
        (Finset.univ.filter fun e : Fin m => (endpoint e).val < u.val) ∪
        (Finset.univ.filter fun e : Fin m => endpoint e = u) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h; by_cases he : (endpoint e).val = u.val
        · right; exact Fin.ext he
        · left; omega
      · rintro (h | rfl) <;> omega
    dsimp only [prefSum]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hpass2 : ∀ (rem idx acc : ℕ) (off cur : List ℕ),
      idx + rem = n → off.length = n + 1 → cur.length = n + 1 →
      acc = prefSum idx →
      off = cur →
      (∀ k ≤ idx, off.getD k 0 = prefSum k) →
      let fin := Countdown.run csrPreFlag csrPreStep rem ((rem, idx, acc), s1.2.2, off, cur)
      fin.2.2.1.length = n + 1 ∧ fin.2.2.1 = fin.2.2.2 ∧
        ∀ k ≤ n, fin.2.2.1.getD k 0 = prefSum k := by
    intro rem
    induction rem with
    | zero =>
      intro idx acc off cur hsum hoff hcur hacc heq hget
      have : idx = n := by omega
      subst this
      exact ⟨hoff, heq, hget⟩
    | succ rem ih =>
      intro idx acc off cur hsum hoff hcur hacc heq hget
      simp only [Countdown.run, csrPreFlag, if_true]
      have hidx : idx < n := by omega
      let u0 : Fin n := ⟨idx, hidx⟩
      have hacc' : acc + s1.2.2.getD idx 0 = prefSum (idx + 1) := by
        rw [hacc, hs1_deg u0, ← hpref_succ u0]
      refine ih (idx + 1) (acc + s1.2.2.getD idx 0) _ _ (by omega)
        (by simp [csrPreStep, hoff]) (by simp [csrPreStep, hcur]) hacc'
        (by dsimp only [csrPreStep]; rw [heq]) (fun k hk => ?_)
      dsimp only [csrPreStep]
      by_cases hkeq : k = idx + 1
      · subst hkeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, hacc']
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hkeq),
          ← List.getD_eq_getElem?_getD]
        exact hget k (by omega)
  have h2 := hpass2 n 0 0 (List.replicate (n + 1) 0) (List.replicate (n + 1) 0)
    (by omega) (by simp) (by simp) (by simp [prefSum]) rfl
    (fun k hk => by
      have : k = 0 := by omega
      subst this; simp [prefSum])
  set s2 := Countdown.output csrPreRem csrPreFlag csrPreStep
    ((n, 0, 0), s1.2.2, List.replicate (n + 1) 0, List.replicate (n + 1) 0)
  have hs2_len : s2.2.2.1.length = n + 1 := h2.1
  have hs2_eq : s2.2.2.1 = s2.2.2.2 := h2.2.1
  have hs2_get : ∀ k ≤ n, s2.2.2.1.getD k 0 = prefSum k := h2.2.2
  -- Pass 3: fill adjacency array
  have hpass3 : ∀ (rem idx : ℕ) (cur adj : List ℕ),
      idx + rem = m → cur.length = n + 1 → adj.length = m →
      (∀ u : Fin n, cur.getD u.val 0 = prefSum u.val + degPref idx u) →
      (∀ (u : Fin n) (j : ℕ), prefSum u.val ≤ j → j < cur.getD u.val 0 →
        ∃ h : adj.getD j 0 < m, endpoint ⟨adj.getD j 0, h⟩ = u) →
      (∀ e : Fin m, e.val < idx →
        ∃ j, prefSum (endpoint e).val ≤ j ∧ j < cur.getD (endpoint e).val 0 ∧ adj.getD j 0 = e.val) →
      let fin := Countdown.run csrFillFlag csrFillStep rem ((rem, idx, fieldOff), raw, cur, adj)
      fin.2.2.2.length = m ∧
      (∀ (u : Fin n) (j : ℕ), prefSum u.val ≤ j → j < prefSum (u.val + 1) →
        ∃ h : fin.2.2.2.getD j 0 < m, endpoint ⟨fin.2.2.2.getD j 0, h⟩ = u) ∧
      (∀ e : Fin m,
        ∃ j, prefSum (endpoint e).val ≤ j ∧ j < prefSum ((endpoint e).val + 1) ∧
          fin.2.2.2.getD j 0 = e.val) := by
    intro rem
    induction rem with
    | zero =>
      intro idx cur adj hsum hcl hal hcur hsrc hsurj
      have : idx = m := by omega
      subst this
      have hcur_m : ∀ u : Fin n, cur.getD u.val 0 = prefSum (u.val + 1) := fun u => by
        rw [hcur u, hpref_succ u]
        congr 1; dsimp only [degPref]; congr 1; ext e; simp [e.isLt]
      exact ⟨hal, fun u j hj1 hj2 => hsrc u j hj1 (by rw [hcur_m u]; exact hj2),
        fun e => by
          obtain ⟨j, h1, h2, h3⟩ := hsurj e e.isLt
          exact ⟨j, h1, by rwa [← hcur_m (endpoint e)], h3⟩⟩
    | succ rem ih =>
      intro idx cur adj hsum hcl hal hcur hsrc hsurj
      simp only [Countdown.run, csrFillFlag, if_true]
      have hidx : idx < m := by omega
      let e0 : Fin m := ⟨idx, hidx⟩
      let u0 : Fin n := endpoint e0
      have hu0 : raw.getD (9 + 4 * idx + fieldOff) 0 = u0.val := hraw e0
      set p := cur.getD u0.val 0
      have hp_lt_u0 : p < prefSum (u0.val + 1) := by
        dsimp only [p]
        rw [hcur u0, hpref_succ u0]
        have hlt : degPref idx u0 < (Finset.univ.filter fun e : Fin m => endpoint e = u0).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2, ?_⟩
          intro heq
          have hmem : e0 ∈ Finset.univ.filter (fun e : Fin m => endpoint e = u0) := by simp [u0]
          rw [← heq] at hmem
          simp [e0] at hmem
        omega
      have hp_lt_m : p < m := by
        have hle : prefSum (u0.val + 1) ≤ m := by
          calc prefSum (u0.val + 1) ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
            _ = m := by simp
        omega
      have hp_ge_u0 : prefSum u0.val ≤ p := by dsimp only [p]; rw [hcur u0]; omega
      -- `p` does not lie in any other vertex's interval `[prefSum u, prefSum (u + 1))`
      have hpref_mono : ∀ a b, a ≤ b → prefSum a ≤ prefSum b := fun a b hab =>
        Finset.card_le_card fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; omega
      have hcur_step : ∀ u : Fin n,
          (cur.set u0.val (p + 1)).getD u.val 0 = prefSum u.val + degPref (idx + 1) u := by
        intro u
        by_cases hu : u = u0
        · subst hu
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          dsimp only [p]
          rw [hcur u0]
          have hset : Finset.univ.filter (fun e : Fin m => e.val < idx + 1 ∧ endpoint e = u0) =
              insert e0 (Finset.univ.filter fun e : Fin m => e.val < idx ∧ endpoint e = u0) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases he : e.val = idx
              · left; exact Fin.ext he
              · right; exact ⟨by omega, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨by simp [e0], rfl⟩
              · exact ⟨by omega, h2⟩
          have hnot : e0 ∉ Finset.univ.filter (fun e : Fin m => e.val < idx ∧ endpoint e = u0) := by
            simp [e0]
          dsimp only [degPref]
          rw [hset, Finset.card_insert_of_notMem hnot]
          omega
        · have hne : u0.val ≠ u.val := fun h => hu (Fin.ext h.symm)
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
            hcur u]
          congr 1; dsimp only [degPref]; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_cases he : e.val = idx
            · exfalso; apply hu; rw [← h2]; exact congrArg endpoint (Fin.ext he)
            · omega
      have hsrc_step : ∀ (u : Fin n) (j : ℕ), prefSum u.val ≤ j →
          j < (cur.set u0.val (p + 1)).getD u.val 0 →
          ∃ h : (adj.set p idx).getD j 0 < m, endpoint ⟨(adj.set p idx).getD j 0, h⟩ = u := by
        intro u j hj1 hj2
        by_cases hjp : j = p
        · subst hjp
          have hu_eq : u = u0 := by
            by_contra hne
            have hlt_or : u.val + 1 ≤ u0.val ∨ u0.val + 1 ≤ u.val := by
              have : u.val ≠ u0.val := fun h => hne (Fin.ext h)
              omega
            rcases hlt_or with hlt | hgt
            · have hcu : (cur.set u0.val (p + 1)).getD u.val 0 ≤ prefSum (u.val + 1) := by
                rw [hcur_step u, hpref_succ u]
                have : degPref (idx + 1) u ≤ (Finset.univ.filter fun e : Fin m => endpoint e = u).card :=
                  Finset.card_le_card fun e he => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.2
                omega
              have := hpref_mono _ _ hlt
              omega
            · have := hpref_mono _ _ hgt
              omega
          subst hu_eq
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          exact ⟨hidx, rfl⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjp),
            ← List.getD_eq_getElem?_getD]
          have hj_old : j < cur.getD u.val 0 := by
            by_cases hu : u = u0
            · subst hu
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
                Option.getD_some] at hj2
              dsimp only [p] at hjp hj2
              omega
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => hu (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD] at hj2
              exact hj2
          exact hsrc u j hj1 hj_old
      have hsurj_step : ∀ e : Fin m, e.val < idx + 1 →
          ∃ j, prefSum (endpoint e).val ≤ j ∧
            j < (cur.set u0.val (p + 1)).getD (endpoint e).val 0 ∧
            (adj.set p idx).getD j 0 = e.val := by
        intro e he
        by_cases heq : e.val = idx
        · have he0 : e = e0 := Fin.ext heq
          subst he0
          refine ⟨p, hp_ge_u0, ?_, ?_⟩
          · change p < (cur.set u0.val (p + 1)).getD u0.val 0
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
        · obtain ⟨j, hj1, hj2, hj3⟩ := hsurj e (by omega)
          have hjp : j ≠ p := by
            intro hEq
            subst hEq
            by_cases hu : endpoint e = u0
            · rw [hu] at hj2; dsimp only [p] at hj2; omega
            · have hlt_or : (endpoint e).val + 1 ≤ u0.val ∨ u0.val + 1 ≤ (endpoint e).val := by
                have : (endpoint e).val ≠ u0.val := fun h => hu (Fin.ext h)
                omega
              rcases hlt_or with hlt | hgt
              · have hcu : cur.getD (endpoint e).val 0 ≤ prefSum ((endpoint e).val + 1) := by
                  rw [hcur (endpoint e), hpref_succ (endpoint e)]
                  have : degPref idx (endpoint e) ≤
                      (Finset.univ.filter fun e' : Fin m => endpoint e' = endpoint e).card :=
                    Finset.card_le_card fun e' he' => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢; exact he'.2
                  omega
                have := hpref_mono _ _ hlt
                omega
              · have := hpref_mono _ _ hgt
                omega
          refine ⟨j, hj1, ?_, ?_⟩
          · by_cases hu : endpoint e = u0
            · rw [hu] at hj2 ⊢
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
              dsimp only [p] at hj2 ⊢; omega
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => hu (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD]
              exact hj2
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjp),
              ← List.getD_eq_getElem?_getD]
            exact hj3
      have hrec := ih (idx + 1) (cur.set u0.val (p + 1)) (adj.set p idx) (by omega)
        (by simp [hcl]) (by simp [hal]) hcur_step hsrc_step hsurj_step
      have hst : csrFillStep ((rem + 1, idx, fieldOff), raw, cur, adj) =
          ((rem, idx + 1, fieldOff), raw, cur.set u0.val (p + 1), adj.set p idx) := by
        unfold csrFillStep; dsimp only; rw [hu0]; rfl
      simp only [hst]
      exact hrec
  have h3 := hpass3 m 0 s2.2.2.2 (List.replicate m 0) (by omega)
    (by rw [← hs2_eq]; exact hs2_len) (by simp)
    (fun u => by rw [← hs2_eq, hs2_get u.val u.isLt.le]; simp [degPref])
    (fun u j hj1 hj2 => by
      rw [← hs2_eq, hs2_get u.val u.isLt.le] at hj2; omega)
    (fun e he => by omega)
  -- Assemble `CSRSpec`
  have hbuild_eq : buildCSR (raw, n, m, fieldOff) =
      (s2.2.2.1, (Countdown.run csrFillFlag csrFillStep m
        ((m, 0, fieldOff), raw, s2.2.2.2, List.replicate m 0)).2.2.2) := by
    unfold buildCSR
    dsimp only [Countdown.output, csrDegRem, csrPreRem, csrFillRem]
    change (s2.2.2.1, (Countdown.run csrFillFlag csrFillStep m
      ((m, 0, fieldOff), s1.2.1, s2.2.2.2, List.replicate m 0)).2.2.2) = _
    rw [hs1_raw]
  rw [hbuild_eq]
  refine
    { off_len := hs2_len
      adj_len := h3.1
      off_zero := by rw [hs2_get 0 (Nat.zero_le _)]; simp [prefSum]
      off_last := by
        rw [hs2_get n le_rfl]
        dsimp only [prefSum]
        have : (Finset.univ.filter fun e : Fin m => (endpoint e).val < n) = Finset.univ := by
          ext e; simp [(endpoint e).isLt]
        rw [this]; simp
      off_mono := fun u => by
        rw [hs2_get u.val u.isLt.le, hs2_get (u.val + 1) u.isLt, hpref_succ u]; omega
      off_deg := fun u => by
        rw [hs2_get u.val u.isLt.le, hs2_get (u.val + 1) u.isLt, hpref_succ u]; omega
      adj_lt := fun j hj => by
        -- Find the unique `u` with `prefSum u ≤ j < prefSum (u + 1)`
        have hlast : prefSum n = m := by
          dsimp only [prefSum]
          have : (Finset.univ.filter fun e : Fin m => (endpoint e).val < n) = Finset.univ := by
            ext e; simp [(endpoint e).isLt]
          rw [this]; simp
        have hex : ∃ u : Fin n, prefSum u.val ≤ j ∧ j < prefSum (u.val + 1) := by
          suffices ∀ k ≤ n, j < prefSum k → ∃ u : Fin n, u.val < k ∧ prefSum u.val ≤ j ∧ j < prefSum (u.val + 1) by
            obtain ⟨u, _, h1, h2⟩ := this n le_rfl (hlast ▸ hj)
            exact ⟨u, h1, h2⟩
          intro k
          induction k with
          | zero => intro _ h; simp [prefSum] at h
          | succ k ih =>
            intro hk hj'
            by_cases hlt : j < prefSum k
            · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) hlt
              exact ⟨u, by omega, h1, h2⟩
            · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, Nat.le_of_not_lt hlt, hj'⟩
        obtain ⟨u, hu1, hu2⟩ := hex
        exact (h3.2.1 u j hu1 hu2).1
      adj_src := fun u j hj1 hj2 => by
        rw [hs2_get u.val u.isLt.le] at hj1
        rw [hs2_get (u.val + 1) u.isLt] at hj2
        exact h3.2.1 u j hj1 hj2
      adj_surj := fun e => by
        rw [hs2_get (endpoint e).val (endpoint e).isLt.le,
          hs2_get ((endpoint e).val + 1) (endpoint e).isLt]
        exact h3.2.2 e }

/-! ## 3. `O(n + m)` BFS region (`runBFS`, `runBFSRegion`) -/

/-- State of flat single-loop BFS:
`((rem, qHead, qTail, ePtr, eEnd, tgtOff), raw, off, adj, vis, queue, parentEdge)`. -/
private abbrev BfsScalars := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev BfsState := BfsScalars × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def bfsRem (s : BfsState) : ℕ := s.1.1
private def bfsFlag (s : BfsState) : ℕ := if s.1.2.1 < s.1.2.2.1 then 0 else 1

private def bfsStep (s : BfsState) : BfsState :=
  let rem := s.1.1
  let qHead := s.1.2.1
  let qTail := s.1.2.2.1
  let ePtr := s.1.2.2.2.1
  let eEnd := s.1.2.2.2.2.1
  let tgtOff := s.1.2.2.2.2.2
  let raw := s.2.1
  let off := s.2.2.1
  let adj := s.2.2.2.1
  let vis := s.2.2.2.2.1
  let queue := s.2.2.2.2.2.1
  let par := s.2.2.2.2.2.2
  if ePtr < eEnd then
    let e := adj.getD ePtr 0
    let w := raw.getD (9 + 4 * e + tgtOff) 0
    if vis.getD w 0 = 0 then
      ((rem - 1, qHead, qTail + 1, ePtr + 1, eEnd, tgtOff),
        raw, off, adj, vis.set w 1, queue.set qTail w, par.set w e)
    else
      ((rem - 1, qHead, qTail, ePtr + 1, eEnd, tgtOff),
        raw, off, adj, vis, queue, par)
  else
    let qHead' := qHead + 1
    if qHead' < qTail then
      let u' := queue.getD qHead' 0
      let ePtr' := off.getD u' 0
      let eEnd' := off.getD (u' + 1) 0
      ((rem - 1, qHead', qTail, ePtr', eEnd', tgtOff),
        raw, off, adj, vis, queue, par)
    else
      ((rem - 1, qHead', qTail, ePtr, eEnd, tgtOff),
        raw, off, adj, vis, queue, par)

private noncomputable def bfsStepRegion : VerifiedRegion bfsStep :=
  verified_action(bfsStep)

private noncomputable def bfsProbe : CheckedProbe (Countdown.more bfsRem bfsFlag) :=
  compile_checked_probe(Countdown.more bfsRem bfsFlag)

private def bfsBound : IterationBound (Kernel.call bfsStep bfsStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK (m + k) s.1.2.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h1221,
      by simpa using h12221, by simpa using h122221, h122222,
      h21, h221, h2221, by simpa using h22221, by simpa using h222221, by simpa using h222222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hqh, hqt, hep, hee, hto, hraw, hoff, hadj, hvis, hq, hpar⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hqhv := SizeOK.nat_iff.mp hqh
    have hqtv := SizeOK.nat_iff.mp hqt
    have hepv := SizeOK.nat_iff.mp hep
    have heev := SizeOK.nat_iff.mp hee
    have hpos : 0 < m + k := by omega
    have hw1 : m + k ≤ m + (k + 1) := by omega
    have hw2 : m ≤ m + (k + 1) := by omega
    unfold bfsStep
    dsimp only
    split_ifs
    · have he_lt : s.2.2.2.1.getD s.1.2.2.2.1 0 < m + (k + 1) := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet (hadj.widen hw2) (SizeOK.nat_iff.mpr (by omega)))
      have hw_lt : s.2.1.getD (9 + 4 * s.2.2.2.1.getD s.1.2.2.2.1 0 + s.1.2.2.2.2.2) 0 < m + (k + 1) := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet (hraw.widen hw2) (SizeOK.nat_iff.mpr (by omega)))
      dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), hqh.widen hw1,
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hee.widen hw1, hto,
        hraw, hoff, hadj,
        SizeOK.rowSet (hvis.widen hw1) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hq.widen hw1) (SizeOK.nat_iff.mpr hw_lt),
        SizeOK.rowSet (hpar.widen hw1) (SizeOK.nat_iff.mpr he_lt)⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), hqh.widen hw1, hqt.widen hw1,
        SizeOK.nat_iff.mpr (by omega), hee.widen hw1, hto,
        hraw, hoff, hadj, hvis.widen hw1, hq.widen hw1, hpar.widen hw1⟩
    · have hop1 : s.2.2.1.getD (s.2.2.2.2.2.1.getD (s.1.2.1 + 1) 0) 0 < m + (k + 1) := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet (hoff.widen hw2) (SizeOK.nat_iff.mpr (by omega)))
      have hop2 : s.2.2.1.getD (s.2.2.2.2.2.1.getD (s.1.2.1 + 1) 0 + 1) 0 < m + (k + 1) := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet (hoff.widen hw2) (SizeOK.nat_iff.mpr (by omega)))
      dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hqt.widen hw1, SizeOK.nat_iff.mpr hop1, SizeOK.nat_iff.mpr hop2, hto,
        hraw, hoff, hadj, hvis.widen hw1, hq.widen hw1, hpar.widen hw1⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hqt.widen hw1, hep.widen hw1, hee.widen hw1, hto,
        hraw, hoff, hadj, hvis.widen hw1, hq.widen hw1, hpar.widen hw1⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hqh, hqt, hep, hee, hto, hraw, hoff, hadj, hvis, hq, hpar⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hqh.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hqt.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hep.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hee.widen (by omega), hto.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hoff.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hadj.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hvis.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hq.widen (by omega), hpar.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth bfsRem := by unfold bfsRem; infer_instance

private noncomputable def bfsLoopRegion :
    VerifiedRegion (Countdown.output bfsRem bfsFlag bfsStep) :=
  VerifiedRegion.countdown bfsRem bfsFlag bfsStep bfsStepRegion bfsProbe
    (fun s _ => by unfold bfsRem bfsStep; dsimp only; split_ifs <;> rfl) bfsBound

/-- Input to `runBFS`: `(raw, n, m, tgtOff, root, off, adj)`. -/
abbrev BfsInput := List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ
/-- Output of `runBFS`: `(vis, queue, parentEdge, qTail)`. -/
abbrev BfsOutput := List ℕ × List ℕ × List ℕ × ℕ

/-- Run BFS from `root` on CSR `(off, adj)` with target endpoint at `raw[9 + 4*e + tgtOff]`. -/
def runBFS (x : BfsInput) : BfsOutput :=
  let raw := x.1
  let n := x.2.1
  let m := x.2.2.1
  let tgtOff := x.2.2.2.1
  let root := x.2.2.2.2.1
  let off := x.2.2.2.2.2.1
  let adj := x.2.2.2.2.2.2
  let vis0 := (List.replicate n 0).set root 1
  let q0 := (List.replicate n 0).set 0 root
  let par0 := List.replicate n 0
  let ePtr0 := off.getD root 0
  let eEnd0 := off.getD (root + 1) 0
  let fin := Countdown.output bfsRem bfsFlag bfsStep
    ((n + m, 0, 1, ePtr0, eEnd0, tgtOff), raw, off, adj, vis0, q0, par0)
  (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2, fin.1.2.2.1)

private def bfsPrep0 (x : BfsInput) : ℕ × BfsInput := (x.2.1, x)
private def bfsPrep1 (z : List ℕ × BfsInput) : ℕ × (List ℕ × BfsInput) := (z.2.2.1, z)
private def bfsPrep2 (z : List ℕ × (List ℕ × BfsInput)) : ℕ × (List ℕ × List ℕ × BfsInput) :=
  (z.2.2.2.1, z)
private def bfsPack (z : List ℕ × (List ℕ × List ℕ × BfsInput)) : BfsState :=
  let par0 := z.1
  let q0 := z.2.1
  let vis0 := z.2.2.1
  let x := z.2.2.2
  let raw := x.1
  let n := x.2.1
  let m := x.2.2.1
  let tgtOff := x.2.2.2.1
  let root := x.2.2.2.2.1
  let off := x.2.2.2.2.2.1
  let adj := x.2.2.2.2.2.2
  ((n + m, 0, 1, off.getD root 0, off.getD (root + 1) 0, tgtOff),
    raw, off, adj, vis0.set root 1, q0.set 0 root, par0)
private def bfsUnpack (s : BfsState) : BfsOutput :=
  (s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2, s.1.2.2.1)

/-- Compiled `O(n + m + 1)` region computing `runBFS`. -/
noncomputable def runBFSRegion : VerifiedRegion runBFS :=
  ((((((((verified_action(bfsPrep0)).thenDo
    (zerosRegion.first BfsInput)).thenDo
    (verified_action(bfsPrep1))).thenDo
    (zerosRegion.first (List ℕ × BfsInput))).thenDo
    (verified_action(bfsPrep2))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × BfsInput))).thenDo
    (verified_action(bfsPack))).thenDo
    bfsLoopRegion).thenDo
    (verified_action(bfsUnpack)) |>.congr (fun _ => rfl)

private def bfsUnpackKeep (s : BfsState) : BfsOutput × (List ℕ × List ℕ × List ℕ) :=
  ((s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2, s.1.2.2.1), (s.2.1, s.2.2.1, s.2.2.2.1))

/-- Variant of `runBFS` that retains `(raw, off, adj)` for zero-aliasing region composition. -/
def runBFSKeep (x : BfsInput) : BfsOutput × (List ℕ × List ℕ × List ℕ) :=
  (runBFS x, (x.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2))

private theorem bfs_fixed_arrays (k : ℕ) (s : BfsState) :
    let fin := Countdown.run bfsFlag bfsStep k s
    fin.2.1 = s.2.1 ∧ fin.2.2.1 = s.2.2.1 ∧ fin.2.2.2.1 = s.2.2.2.1 := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h := ih (bfsStep s)
      have h1 : (bfsStep s).2.1 = s.2.1 ∧ (bfsStep s).2.2.1 = s.2.2.1 ∧
          (bfsStep s).2.2.2.1 = s.2.2.2.1 := by
        unfold bfsStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨h.1.trans h1.1, h.2.1.trans h1.2.1, h.2.2.trans h1.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- Compiled `O(n + m + 1)` region computing `runBFSKeep` without aliasing `(raw, off, adj)`. -/
noncomputable def runBFSKeepRegion : VerifiedRegion runBFSKeep :=
  ((((((((verified_action(bfsPrep0)).thenDo
    (zerosRegion.first BfsInput)).thenDo
    (verified_action(bfsPrep1))).thenDo
    (zerosRegion.first (List ℕ × BfsInput))).thenDo
    (verified_action(bfsPrep2))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × BfsInput))).thenDo
    (verified_action(bfsPack))).thenDo
    bfsLoopRegion).thenDo
    (verified_action(bfsUnpackKeep)) |>.congr (fun x => by
      refine Prod.ext rfl ?_
      have h := bfs_fixed_arrays (x.2.1 + x.2.2.1)
        ((x.2.1 + x.2.2.1, 0, 1, x.2.2.2.2.2.1.getD x.2.2.2.2.1 0,
          x.2.2.2.2.2.1.getD (x.2.2.2.2.1 + 1) 0, x.2.2.2.1),
         x.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2,
         (List.replicate x.2.1 0).set x.2.2.2.2.1 1,
         (List.replicate x.2.1 0).set 0 x.2.2.2.2.1,
         List.replicate x.2.1 0)
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

theorem runBFSRegion_cost (x : BfsInput) :
    runBFSRegion.plan.cost x ≤ 25 * (x.2.1 + x.2.2.1 + 1) + 30 := by
  set n := x.2.1
  set m := x.2.2.1
  have hz := zerosRegion_cost n
  have hloop := countdown_charge_le_const_one bfsFlag bfsStep (n + m)
    ((n + m, 0, 1, x.2.2.2.2.2.1.getD x.2.2.2.2.1 0, x.2.2.2.2.2.1.getD (x.2.2.2.2.1 + 1) 0,
      x.2.2.2.1), x.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2,
      (List.replicate n 0).set x.2.2.2.2.1 1, (List.replicate n 0).set 0 x.2.2.2.2.1,
      List.replicate n 0)
  change ((((((((1 + zerosRegion.plan.cost n) + 1) + zerosRegion.plan.cost n) + 1) +
    zerosRegion.plan.cost n) + 1) +
    Countdown.metered bfsRem bfsFlag bfsStep (fun _ => 1) _) + 1) ≤ _
  unfold Countdown.metered
  dsimp only [bfsPrep0, bfsPrep1, bfsPrep2, bfsPack, bfsRem]
  dsimp only [n, m] at hz hloop ⊢
  omega

theorem runBFSKeepRegion_cost (x : BfsInput) :
    runBFSKeepRegion.plan.cost x ≤ 25 * (x.2.1 + x.2.2.1 + 1) + 30 :=
  runBFSRegion_cost x

theorem runBFS_qTail_le (x : BfsInput) : (runBFS x).2.2.2 ≤ x.2.1 + x.2.2.1 + 1 := by
  have hstep : ∀ k (s : BfsState), (Countdown.run bfsFlag bfsStep k s).1.2.2.1 ≤ s.1.2.2.1 + k := by
    intro k
    induction k with
    | zero => intro s; simp [Countdown.run]
    | succ k ih =>
      intro s; simp only [Countdown.run]
      split_ifs
      · have h1 := ih (bfsStep s)
        have h2 : (bfsStep s).1.2.2.1 ≤ s.1.2.2.1 + 1 := by
          unfold bfsStep; dsimp only; split_ifs <;> dsimp only <;> omega
        omega
      · omega
  have h1 := hstep (x.2.1 + x.2.2.1)
    ((x.2.1 + x.2.2.1, 0, 1, x.2.2.2.2.2.1.getD x.2.2.2.2.1 0,
      x.2.2.2.2.2.1.getD (x.2.2.2.2.1 + 1) 0, x.2.2.2.1),
     x.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2,
     (List.replicate x.2.1 0).set x.2.2.2.2.1 1,
     (List.replicate x.2.1 0).set 0 x.2.2.2.2.1,
     List.replicate x.2.1 0)
  dsimp only at h1
  change (Countdown.run bfsFlag bfsStep (x.2.1 + x.2.2.1) _).1.2.2.1 ≤ x.2.1 + x.2.2.1 + 1
  omega

/-- Exact specification of `runBFS` on a valid CSR graph. -/
structure BFSSpec {n m : ℕ} (srcFn dstFn : Fin m → Fin n) (root : Fin n)
    (out : BfsOutput) : Prop where
  vis_len : out.1.length = n
  queue_len : out.2.1.length = n
  par_len : out.2.2.1.length = n
  qTail_pos : 1 ≤ out.2.2.2
  qTail_le : out.2.2.2 ≤ n
  queue_zero : out.2.1.getD 0 0 = root.val
  vis_root : out.1.getD root.val 0 = 1
  vis_bin : ∀ v : Fin n, out.1.getD v.val 0 = 0 ∨ out.1.getD v.val 0 = 1
  queue_lt : ∀ j < out.2.2.2, out.2.1.getD j 0 < n
  queue_vis : ∀ j < out.2.2.2, out.1.getD (out.2.1.getD j 0) 0 = 1
  queue_inj : ∀ j₁ j₂, j₁ < out.2.2.2 → j₂ < out.2.2.2 →
    out.2.1.getD j₁ 0 = out.2.1.getD j₂ 0 → j₁ = j₂
  vis_in_queue : ∀ v : Fin n, out.1.getD v.val 0 = 1 →
    ∃ j < out.2.2.2, out.2.1.getD j 0 = v.val
  closed : ∀ e : Fin m, out.1.getD (srcFn e).val 0 = 1 → out.1.getD (dstFn e).val 0 = 1
  parent_tree : ∀ j, 1 ≤ j → j < out.2.2.2 →
    ∃ e : Fin m,
      out.2.2.1.getD (out.2.1.getD j 0) 0 = e.val ∧
      (dstFn e).val = out.2.1.getD j 0 ∧
      ∃ j' < j, (srcFn e).val = out.2.1.getD j' 0

open Classical in
/-- Loop invariant for `runBFS`. -/
private structure BfsInv {n m : ℕ} (srcFn dstFn : Fin m → Fin n) (root : Fin n)
    (raw off adj : List ℕ) (tgtOff : ℕ) (s : BfsState) : Prop where
  fixed : s.1.2.2.2.2.2 = tgtOff ∧ s.2.1 = raw ∧ s.2.2.1 = off ∧ s.2.2.2.1 = adj
  lens : s.2.2.2.2.1.length = n ∧ s.2.2.2.2.2.1.length = n ∧ s.2.2.2.2.2.2.length = n
  q_bounds : s.1.2.1 ≤ s.1.2.2.1 ∧ 1 ≤ s.1.2.2.1 ∧ s.1.2.2.1 ≤ n
  queue_zero : s.2.2.2.2.2.1.getD 0 0 = root.val
  vis_root : s.2.2.2.2.1.getD root.val 0 = 1
  vis_bin : ∀ v : Fin n, s.2.2.2.2.1.getD v.val 0 = 0 ∨ s.2.2.2.2.1.getD v.val 0 = 1
  queue_lt : ∀ j < s.1.2.2.1, s.2.2.2.2.2.1.getD j 0 < n
  queue_vis : ∀ j < s.1.2.2.1, s.2.2.2.2.1.getD (s.2.2.2.2.2.1.getD j 0) 0 = 1
  queue_inj : ∀ j₁ j₂, j₁ < s.1.2.2.1 → j₂ < s.1.2.2.1 →
    s.2.2.2.2.2.1.getD j₁ 0 = s.2.2.2.2.2.1.getD j₂ 0 → j₁ = j₂
  vis_in_queue : ∀ v : Fin n, s.2.2.2.2.1.getD v.val 0 = 1 →
    ∃ j < s.1.2.2.1, s.2.2.2.2.2.1.getD j 0 = v.val
  ptr_bounds : s.1.2.1 < s.1.2.2.1 →
    let u := s.2.2.2.2.2.1.getD s.1.2.1 0
    off.getD u 0 ≤ s.1.2.2.2.1 ∧ s.1.2.2.2.1 ≤ off.getD (u + 1) 0 ∧
      s.1.2.2.2.2.1 = off.getD (u + 1) 0
  done_scanned : ∀ j < s.1.2.1,
    let u := s.2.2.2.2.2.1.getD j 0
    ∀ p, off.getD u 0 ≤ p → p < off.getD (u + 1) 0 →
      ∀ h : adj.getD p 0 < m, s.2.2.2.2.1.getD (dstFn ⟨adj.getD p 0, h⟩).val 0 = 1
  cur_scanned : s.1.2.1 < s.1.2.2.1 →
    let u := s.2.2.2.2.2.1.getD s.1.2.1 0
    ∀ p, off.getD u 0 ≤ p → p < s.1.2.2.2.1 →
      ∀ h : adj.getD p 0 < m, s.2.2.2.2.1.getD (dstFn ⟨adj.getD p 0, h⟩).val 0 = 1
  parent_tree : ∀ j, 1 ≤ j → j < s.1.2.2.1 →
    ∃ e : Fin m,
      s.2.2.2.2.2.2.getD (s.2.2.2.2.2.1.getD j 0) 0 = e.val ∧
      (dstFn e).val = s.2.2.2.2.2.1.getD j 0 ∧
      ∃ j' < j, (srcFn e).val = s.2.2.2.2.2.1.getD j' 0
  fuel_ok :
    (if s.1.2.1 < s.1.2.2.1 then s.1.2.2.2.2.1 - s.1.2.2.2.1 else 0) +
    (∑ u : Fin n, if ∃ j, s.1.2.1 < j ∧ j < s.1.2.2.1 ∧ s.2.2.2.2.2.1.getD j 0 = u.val
      then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) +
    (∑ u : Fin n, if s.2.2.2.2.1.getD u.val 0 = 0
      then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) +
    (n - s.1.2.1) ≤ s.1.1

private theorem sum_deg_eq_m {n m : ℕ} {srcFn : Fin m → Fin n} {off adj : List ℕ}
    (hcsr : CSRSpec srcFn off adj) :
    (∑ u : Fin n, (off.getD (u.val + 1) 0 - off.getD u.val 0)) = m := by
  have h1 : (∑ u : Fin n, (off.getD (u.val + 1) 0 - off.getD u.val 0)) =
      ∑ u : Fin n, (Finset.univ.filter fun e : Fin m => srcFn e = u).card :=
    Finset.sum_congr rfl fun u _ => hcsr.off_deg u
  rw [h1]
  have h2 : ∑ u : Fin n, (Finset.univ.filter fun e : Fin m => srcFn e = u).card =
      (Finset.univ : Finset (Fin m)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro e _ h1 h2; exact hne (h1.symm.trans h2)
  simpa using h2

theorem runBFS_spec {n m : ℕ} (raw off adj : List ℕ) (tgtOff : ℕ)
    (srcFn dstFn : Fin m → Fin n) (root : Fin n)
    (hcsr : CSRSpec srcFn off adj)
    (hraw : ∀ e : Fin m, raw.getD (9 + 4 * e.val + tgtOff) 0 = (dstFn e).val) :
    BFSSpec srcFn dstFn root (runBFS (raw, n, m, tgtOff, root.val, off, adj)) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := root.isLt; omega)
  -- Helper: `BfsInv` is preserved by `bfsStep` when `bfsFlag s = 0` and `0 < bfsRem s`
  have hstep : ∀ s : BfsState, BfsInv srcFn dstFn root raw off adj tgtOff s →
      bfsRem s ≠ 0 → bfsFlag s = 0 →
      BfsInv srcFn dstFn root raw off adj tgtOff (bfsStep s) := by
    rintro ⟨⟨rem, qH, qT, eP, eE, to_⟩, raw_, off_, adj_, vis, que, par⟩ hinv hrem hfl
    obtain ⟨⟨hft, hfr, hfo, hfa⟩, ⟨hlv, hlq, hlp⟩, ⟨hqle, hqt1, hqtn⟩,
      hq0, hvr, hvb, hqlt, hqvis, hqinj, hvinq, hptr_fn, hdone, hcur, hpar, hfuel⟩ := hinv
    dsimp only [bfsRem] at hrem
    dsimp only at hft hfr hfo hfa hlv hlq hlp hqle hqt1 hqtn hq0 hvr hvb hqlt hqvis hqinj
    dsimp only at hvinq hptr_fn hdone hcur hpar hfuel
    subst to_; subst raw_; subst off_; subst adj_
    have hq_lt : qH < qT := by
      unfold bfsFlag at hfl; split_ifs at hfl with h
      · exact h
    obtain ⟨hptr1, hptr2, hptr3⟩ := hptr_fn hq_lt
    let uFin : Fin n := ⟨que.getD qH 0, hqlt qH (by omega)⟩
    unfold bfsStep
    dsimp only
    by_cases hep : eP < eE
    · rw [if_pos hep]
      have hp_lt_end : eP < off.getD (uFin.val + 1) 0 := hptr3 ▸ hep
      obtain ⟨he_lt, he_src⟩ := hcsr.adj_src uFin eP hptr1 hp_lt_end
      let eFin : Fin m := ⟨adj.getD eP 0, he_lt⟩
      have hw_eq : raw.getD (9 + 4 * adj.getD eP 0 + tgtOff) 0 = (dstFn eFin).val := hraw eFin
      set wFin := dstFn eFin
      rw [hw_eq]
      by_cases hvw : vis.getD wFin.val 0 = 0
      · rw [if_pos hvw]
        -- New vertex `wFin` discovered!
        have hw_notin : ∀ j < qT, que.getD j 0 ≠ wFin.val := fun j hj heq => by
          have := hqvis j hj
          rw [heq, hvw] at this; omega
        have hqt_lt_n : qT < n := by
          -- `qT` distinct vertices all have `vis = 1`, while `vis[wFin] = 0`, so `qT < n`
          let S : Finset (Fin n) := (Finset.range qT).attach.image
            (fun j => ⟨que.getD j.1 0, hqlt j.1 (Finset.mem_range.mp j.2)⟩)
          have hcard : S.card = qT := by
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro a b hab
              apply Subtype.ext
              exact hqinj a.1 b.1 (Finset.mem_range.mp a.2)
                (Finset.mem_range.mp b.2) (congrArg Fin.val hab)
          have hnot : wFin ∉ S := by
            intro hm
            rw [Finset.mem_image] at hm
            obtain ⟨j, _, hj⟩ := hm
            exact hw_notin j.1 (Finset.mem_range.mp j.2) (congrArg Fin.val hj)
          have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ _)⟩)
          simpa [hcard] using hlt
        have hw_ne_root : wFin.val ≠ root.val := fun heq => by
          have := hvr; rw [← heq, hvw] at this; omega
        have hq_new : (que.set qT wFin.val).getD qT 0 = wFin.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
        have hq_old : ∀ j, j ≠ qT → (que.set qT wFin.val).getD j 0 = que.getD j 0 := fun j hj => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj),
            ← List.getD_eq_getElem?_getD]
        have hv_new : (vis.set wFin.val 1).getD wFin.val 0 = 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlv.symm ▸ wFin.isLt),
            Option.getD_some]
        have hv_old : ∀ u, u ≠ wFin.val → (vis.set wFin.val 1).getD u 0 = vis.getD u 0 := fun u hu => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hu),
            ← List.getD_eq_getElem?_getD]
        refine
          { fixed := ⟨rfl, rfl, rfl, rfl⟩
            lens := ⟨by simp [hlv], by simp [hlq], by simp [hlp]⟩
            q_bounds := by dsimp only; exact ⟨by omega, by omega, by omega⟩
            queue_zero := by dsimp only; rw [hq_old 0 (by omega)]; exact hq0
            vis_root := by dsimp only; rw [hv_old root.val hw_ne_root.symm]; exact hvr
            vis_bin := fun v => by
              dsimp only
              by_cases hv : v = wFin
              · subst hv; exact Or.inr hv_new
              · rw [hv_old v.val (fun h => hv (Fin.ext h))]; exact hvb v
            queue_lt := fun j hj => by
              dsimp only at hj ⊢
              by_cases hjq : j = qT
              · rw [hjq, hq_new]; exact wFin.isLt
              · rw [hq_old j hjq]; exact hqlt j (by omega)
            queue_vis := fun j hj => by
              dsimp only at hj ⊢
              by_cases hjq : j = qT
              · rw [hjq, hq_new, hv_new]
              · rw [hq_old j hjq, hv_old _ (hw_notin j (by omega))]
                exact hqvis j (by omega)
            queue_inj := fun j₁ j₂ hj₁ hj₂ heq => by
              dsimp only at hj₁ hj₂ heq
              by_cases h1 : j₁ = qT <;> by_cases h2 : j₂ = qT
              · omega
              · rw [h1, hq_new, hq_old j₂ h2] at heq
                exact absurd heq.symm (hw_notin j₂ (by omega))
              · rw [hq_old j₁ h1, h2, hq_new] at heq
                exact absurd heq (hw_notin j₁ (by omega))
              · rw [hq_old j₁ h1, hq_old j₂ h2] at heq
                exact hqinj j₁ j₂ (by omega) (by omega) heq
            vis_in_queue := fun v hv => by
              dsimp only at hv ⊢
              by_cases hvw' : v = wFin
              · subst hvw'; exact ⟨qT, by omega, hq_new⟩
              · rw [hv_old v.val (fun h => hvw' (Fin.ext h))] at hv
                obtain ⟨j, hj, hqj⟩ := hvinq v hv
                exact ⟨j, by omega, by rw [hq_old j (by omega)]; exact hqj⟩
            ptr_bounds := fun _ => by
              dsimp only
              rw [hq_old qH (by omega)]
              exact ⟨by omega, by omega, hptr3⟩
            done_scanned := fun j hj p hp1 hp2 he => by
              dsimp only at hj hp1 hp2 ⊢
              rw [hq_old j (by omega)] at hp1 hp2
              have hold := hdone j hj p hp1 hp2 he
              by_cases hdw : (dstFn ⟨adj.getD p 0, he⟩).val = wFin.val
              · rw [hdw, hv_new]
              · rw [hv_old _ hdw]; exact hold
            cur_scanned := fun _ p hp1 hp2 he => by
              dsimp only at hp1 hp2 ⊢
              rw [hq_old qH (by omega)] at hp1
              by_cases hpe : p = eP
              · subst hpe
                have heq : (⟨adj.getD p 0, he⟩ : Fin m) = eFin := Fin.ext rfl
                rw [heq, hv_new]
              · have hold := hcur hq_lt p hp1 (by omega) he
                by_cases hdw : (dstFn ⟨adj.getD p 0, he⟩).val = wFin.val
                · rw [hdw, hv_new]
                · rw [hv_old _ hdw]; exact hold
            parent_tree := fun j hj1 hj2 => by
              dsimp only at hj1 hj2 ⊢
              by_cases hjq : j = qT
              · rw [hjq, hq_new]
                refine ⟨eFin, ?_, rfl, qH, by omega, ?_⟩
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlp.symm ▸ wFin.isLt),
                    Option.getD_some]
                · rw [hq_old qH (by omega), he_src]
              · rw [hq_old j hjq]
                obtain ⟨e', he1, he2, j', hj'lt, hj'src⟩ := hpar j hj1 (by omega)
                have hne : wFin.val ≠ que.getD j 0 := (hw_notin j (by omega)).symm
                refine ⟨e', ?_, he2, j', hj'lt, ?_⟩
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                    ← List.getD_eq_getElem?_getD]
                  exact he1
                · rw [hq_old j' (by omega)]; exact hj'src
            fuel_ok := by
              -- Sum of queued + unvisited degrees is IDENTICAL (`wFin` moves from unvisited to queued)
              -- while `eE - eP` decreases by `1`!
              have hsum_eq :
                  (∑ u : Fin n, if ∃ j, qH < j ∧ j < qT + 1 ∧ (que.set qT wFin.val).getD j 0 = u.val
                    then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) +
                  (∑ u : Fin n, if (vis.set wFin.val 1).getD u.val 0 = 0
                    then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) =
                  (∑ u : Fin n, if ∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = u.val
                    then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) +
                  (∑ u : Fin n, if vis.getD u.val 0 = 0
                    then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u = wFin
                · subst hu
                  have h1 : ∃ j, qH < j ∧ j < qT + 1 ∧ (que.set qT wFin.val).getD j 0 = wFin.val :=
                    ⟨qT, hq_lt, by omega, hq_new⟩
                  have h2 : ¬ ((vis.set wFin.val 1).getD wFin.val 0 = 0) := by
                    rw [hv_new]; omega
                  have h3 : ¬ ∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = wFin.val := by
                    rintro ⟨j, _, hj2, heq⟩; exact hw_notin j hj2 heq
                  rw [if_pos h1, if_neg h2, if_neg h3, if_pos hvw, Nat.add_zero, Nat.zero_add]
                · have hne : wFin.val ≠ u.val := fun h => hu (Fin.ext h.symm)
                  have h1 : (∃ j, qH < j ∧ j < qT + 1 ∧ (que.set qT wFin.val).getD j 0 = u.val) ↔
                      (∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = u.val) := by
                    constructor
                    · rintro ⟨j, hj1, hj2, heq⟩
                      by_cases hjq : j = qT
                      · rw [hjq, hq_new] at heq; exact absurd heq hne
                      · rw [hq_old j hjq] at heq; exact ⟨j, hj1, by omega, heq⟩
                    · rintro ⟨j, hj1, hj2, heq⟩
                      exact ⟨j, hj1, by omega, by rw [hq_old j (by omega)]; exact heq⟩
                  have h2 : (vis.set wFin.val 1).getD u.val 0 = vis.getD u.val 0 :=
                    hv_old u.val hne.symm
                  simp only [h1, h2]
              dsimp only
              rw [if_pos hq_lt] at hfuel
              rw [if_pos (by omega : qH < qT + 1)]
              omega }
      · rw [if_neg hvw]
        -- Already visited vertex `wFin`
        have hvw1 : vis.getD wFin.val 0 = 1 := by
          rcases hvb wFin with h0 | h1
          · exact absurd h0 hvw
          · exact h1
        refine
          { fixed := ⟨rfl, rfl, rfl, rfl⟩
            lens := ⟨hlv, hlq, hlp⟩
            q_bounds := ⟨hqle, hqt1, hqtn⟩
            queue_zero := hq0
            vis_root := hvr
            vis_bin := hvb
            queue_lt := hqlt
            queue_vis := hqvis
            queue_inj := hqinj
            vis_in_queue := hvinq
            ptr_bounds := fun _ => by dsimp only; exact ⟨by omega, by omega, hptr3⟩
            done_scanned := hdone
            cur_scanned := fun _ p hp1 hp2 he => by
              dsimp only at hp1 hp2 ⊢
              by_cases hpe : p = eP
              · subst hpe
                have heq : (⟨adj.getD p 0, he⟩ : Fin m) = eFin := Fin.ext rfl
                rw [heq]; exact hvw1
              · exact hcur hq_lt p hp1 (by omega) he
            parent_tree := hpar
            fuel_ok := by
              dsimp only
              rw [if_pos hq_lt] at hfuel ⊢
              omega }
    · rw [if_neg hep]
      -- Done scanning `queue[qH]`, pop next vertex
      have he_eq : eP = eE := by omega
      have hdone_next : ∀ j < qH + 1,
          let u := que.getD j 0
          ∀ p, off.getD u 0 ≤ p → p < off.getD (u + 1) 0 →
            ∀ h : adj.getD p 0 < m, vis.getD (dstFn ⟨adj.getD p 0, h⟩).val 0 = 1 := by
        intro j hj
        dsimp only
        intro p hp1 hp2 he
        by_cases hjeq : j = qH
        · subst hjeq
          exact hcur hq_lt p hp1 (by omega) he
        · exact hdone j (by omega) p hp1 hp2 he
      by_cases hq' : qH + 1 < qT
      · rw [if_pos hq']
        set u'Val := que.getD (qH + 1) 0
        have hu'_lt : u'Val < n := hqlt (qH + 1) hq'
        let u'Fin : Fin n := ⟨u'Val, hu'_lt⟩
        -- `u'Fin` moves from the queued sum into `eE' - eP'`, while `n - qH` drops by `1`!
        have hqsum_split :
            (∑ u : Fin n, if ∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = u.val
              then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) =
            (off.getD (u'Val + 1) 0 - off.getD u'Val 0) +
            (∑ u : Fin n, if ∃ j, qH + 1 < j ∧ j < qT ∧ que.getD j 0 = u.val
              then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u'Fin),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ u'Fin)]
          have h1 : (∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = u'Fin.val) :=
            ⟨qH + 1, by omega, hq', rfl⟩
          have h2 : ¬ ∃ j, qH + 1 < j ∧ j < qT ∧ que.getD j 0 = u'Fin.val := by
            rintro ⟨j, hj1, hj2, heq⟩
            have := hqinj j (qH + 1) hj2 hq' heq
            omega
          rw [if_pos h1, if_neg h2, Nat.zero_add]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : u ≠ u'Fin := (Finset.mem_erase.mp hu).1
          have hiff : (∃ j, qH < j ∧ j < qT ∧ que.getD j 0 = u.val) ↔
              (∃ j, qH + 1 < j ∧ j < qT ∧ que.getD j 0 = u.val) := by
            constructor
            · rintro ⟨j, hj1, hj2, heq⟩
              by_cases hjeq : j = qH + 1
              · subst hjeq; exact absurd (Fin.ext heq.symm) hne
              · exact ⟨j, by omega, hj2, heq⟩
            · rintro ⟨j, hj1, hj2, heq⟩; exact ⟨j, by omega, hj2, heq⟩
          simp only [hiff]
        refine
          { fixed := ⟨rfl, rfl, rfl, rfl⟩
            lens := ⟨hlv, hlq, hlp⟩
            q_bounds := by dsimp only; exact ⟨by omega, hqt1, hqtn⟩
            queue_zero := hq0
            vis_root := hvr
            vis_bin := hvb
            queue_lt := hqlt
            queue_vis := hqvis
            queue_inj := hqinj
            vis_in_queue := hvinq
            ptr_bounds := fun _ => by dsimp only; exact ⟨le_rfl, hcsr.off_mono u'Fin, rfl⟩
            done_scanned := hdone_next
            cur_scanned := fun _ => by dsimp only; intro p hp1 hp2 _; dsimp only [u'Val] at hp1 hp2; omega
            parent_tree := hpar
            fuel_ok := by
              dsimp only
              rw [if_pos hq_lt, he_eq, Nat.sub_self, Nat.zero_add, hqsum_split] at hfuel
              rw [if_pos hq']
              have : qH < n := by omega
              omega }
      · rw [if_neg hq']
        refine
          { fixed := ⟨rfl, rfl, rfl, rfl⟩
            lens := ⟨hlv, hlq, hlp⟩
            q_bounds := by dsimp only; exact ⟨by omega, hqt1, hqtn⟩
            queue_zero := hq0
            vis_root := hvr
            vis_bin := hvb
            queue_lt := hqlt
            queue_vis := hqvis
            queue_inj := hqinj
            vis_in_queue := hvinq
            ptr_bounds := fun h => by dsimp only at h; omega
            done_scanned := hdone_next
            cur_scanned := fun h => by dsimp only at h; omega
            parent_tree := hpar
            fuel_ok := by
              dsimp only
              rw [if_pos hq_lt, he_eq, Nat.sub_self, Nat.zero_add] at hfuel
              rw [if_neg hq']
              have hq0' : (∑ u : Fin n, if ∃ j, qH + 1 < j ∧ j < qT ∧ que.getD j 0 = u.val
                  then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) = 0 :=
                Finset.sum_eq_zero fun u _ => by
                  rw [if_neg]; rintro ⟨j, hj1, hj2, _⟩; omega
              rw [hq0', Nat.zero_add]
              have : qH < n := by omega
              omega }
  -- Prove `BfsInv` holds for the initial state `s0`
  have hq0_get : ((List.replicate n 0).set 0 root.val).getD 0 0 = root.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; exact hn), Option.getD_some]
  have hvis0_root : ((List.replicate n 0).set root.val 1).getD root.val 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp), Option.getD_some]
  let s0 : BfsState :=
    ((n + m, 0, 1, off.getD root.val 0, off.getD (root.val + 1) 0, tgtOff),
      raw, off, adj, (List.replicate n 0).set root.val 1, (List.replicate n 0).set 0 root.val,
      List.replicate n 0)
  have hinv0 : BfsInv srcFn dstFn root raw off adj tgtOff s0 :=
    { fixed := ⟨rfl, rfl, rfl, rfl⟩
      lens := ⟨by simp [s0], by simp [s0], by simp [s0]⟩
      q_bounds := ⟨Nat.zero_le 1, le_rfl, hn⟩
      queue_zero := hq0_get
      vis_root := hvis0_root
      vis_bin := fun v => by
        dsimp only [s0]
        by_cases hv : v = root
        · subst hv; exact Or.inr hvis0_root
        · left
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hv (Fin.ext h.symm)),
            ← List.getD_eq_getElem?_getD]
          simp [List.getD_eq_getElem?_getD]
      queue_lt := fun j hj => by
        dsimp only [s0] at hj ⊢
        have hj0 : j = 0 := by omega
        subst hj0; rw [hq0_get]; exact root.isLt
      queue_vis := fun j hj => by
        dsimp only [s0] at hj ⊢
        have hj0 : j = 0 := by omega
        subst hj0; rw [hq0_get, hvis0_root]
      queue_inj := fun j₁ j₂ h1 h2 _ => by dsimp only [s0] at h1 h2; omega
      vis_in_queue := fun v hv => by
        dsimp only [s0] at hv ⊢
        by_cases hvr : v = root
        · subst hvr; exact ⟨0, Nat.zero_lt_one, hq0_get⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hvr (Fin.ext h.symm)),
            ← List.getD_eq_getElem?_getD] at hv
          simp [List.getD_eq_getElem?_getD] at hv
      ptr_bounds := fun _ => by
        dsimp only [s0]
        rw [hq0_get]
        exact ⟨le_rfl, hcsr.off_mono root, rfl⟩
      done_scanned := fun j hj => by dsimp only [s0] at hj; omega
      cur_scanned := fun _ p hp1 hp2 _ => by
        dsimp only [s0] at hp1 hp2
        rw [hq0_get] at hp1
        omega
      parent_tree := fun j h1 h2 => by dsimp only [s0] at h1 h2; omega
      fuel_ok := by
        dsimp only [s0]
        rw [if_pos Nat.zero_lt_one, Nat.sub_zero]
        have hq0 : (∑ u : Fin n, if ∃ j, 0 < j ∧ j < 1 ∧
            ((List.replicate n 0).set 0 root.val).getD j 0 = u.val
            then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by rw [if_neg]; rintro ⟨j, h1, h2, _⟩; omega
        rw [hq0, Nat.add_zero]
        have hsum_m : (off.getD (root.val + 1) 0 - off.getD root.val 0) +
            (∑ u : Fin n, if ((List.replicate n 0).set root.val 1).getD u.val 0 = 0
              then off.getD (u.val + 1) 0 - off.getD u.val 0 else 0) = m := by
          rw [← sum_deg_eq_m hcsr]
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ root)]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ root)]
          have hr1 : ¬ (((List.replicate n 0).set root.val 1).getD root.val 0 = 0) := by
            rw [hvis0_root]; omega
          rw [if_neg hr1, Nat.zero_add]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hne : root.val ≠ u.val := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h.symm)
          have h0 : ((List.replicate n 0).set root.val 1).getD u.val 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
              ← List.getD_eq_getElem?_getD]
            simp [List.getD_eq_getElem?_getD]
          rw [if_pos h0]
        omega }
  -- Run induction on `rem`
  have hrun : ∀ (k : ℕ) (s : BfsState), s.1.1 = k →
      BfsInv srcFn dstFn root raw off adj tgtOff s →
      let fin := Countdown.run bfsFlag bfsStep k s
      BfsInv srcFn dstFn root raw off adj tgtOff fin ∧ fin.1.2.1 = fin.1.2.2.1 := by
    intro k
    induction k with
    | zero =>
      intro s hrem hinv
      simp only [Countdown.run]
      refine ⟨hinv, ?_⟩
      have hfuel := hinv.fuel_ok
      rw [hrem] at hfuel
      have hqb := hinv.q_bounds
      by_contra hne
      have hlt : s.1.2.1 < s.1.2.2.1 := by omega
      have : 1 ≤ n - s.1.2.1 := by omega
      omega
    | succ k ih =>
      intro s hrem hinv
      simp only [Countdown.run]
      by_cases hfl : bfsFlag s = 0
      · rw [if_pos hfl]
        have hinv' := hstep s hinv (by unfold bfsRem; omega) hfl
        have hrem' : (bfsStep s).1.1 = k := by
          unfold bfsStep; dsimp only; split_ifs <;> dsimp only <;> omega
        exact ih (bfsStep s) hrem' hinv'
      · rw [if_neg hfl]
        have hge : ¬ (s.1.2.1 < s.1.2.2.1) := by
          unfold bfsFlag at hfl; split_ifs at hfl with h
          · exact absurd rfl hfl
          · exact h
        have hqb := hinv.q_bounds
        exact ⟨hinv, by omega⟩
  have hfin := hrun (n + m) s0 rfl hinv0
  set fin := Countdown.run bfsFlag bfsStep (n + m) s0
  obtain ⟨hinvF, hqEq⟩ := hfin
  have hout : runBFS (raw, n, m, tgtOff, root.val, off, adj) =
      (fin.2.2.2.2.1, fin.2.2.2.2.2.1, fin.2.2.2.2.2.2, fin.1.2.2.1) := rfl
  rw [hout]
  refine
    { vis_len := hinvF.lens.1
      queue_len := hinvF.lens.2.1
      par_len := hinvF.lens.2.2
      qTail_pos := hinvF.q_bounds.2.1
      qTail_le := hinvF.q_bounds.2.2
      queue_zero := hinvF.queue_zero
      vis_root := hinvF.vis_root
      vis_bin := hinvF.vis_bin
      queue_lt := hinvF.queue_lt
      queue_vis := hinvF.queue_vis
      queue_inj := hinvF.queue_inj
      vis_in_queue := hinvF.vis_in_queue
      closed := fun e hv => by
        obtain ⟨j, hj, hqj⟩ := hinvF.vis_in_queue (srcFn e) hv
        have hj' : j < fin.1.2.1 := by omega
        obtain ⟨p, hp1, hp2, hpadj⟩ := hcsr.adj_surj e
        have hdone := hinvF.done_scanned j hj' p (by rw [hqj]; exact hp1) (by rw [hqj]; exact hp2)
          (by rw [hpadj]; exact e.isLt)
        have heq : (⟨adj.getD p 0, by rw [hpadj]; exact e.isLt⟩ : Fin m) = e := Fin.ext hpadj
        rwa [heq] at hdone
      parent_tree := hinvF.parent_tree }

end BlockFlow.Word.Applications.Multi
