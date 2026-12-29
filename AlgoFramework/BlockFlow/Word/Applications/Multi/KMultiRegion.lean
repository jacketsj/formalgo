import BlockFlow.Word.Applications.Multi.KMultiMath

/-!
# WP7c: Compiled word-RAM solver for `T-k-multiflow` (`Multi/KMultiRegion.lean`)

Compiles and verifies:
1. `kMultiEmitHighKeepRegion`: `O(k · (n + m) + log(m + 2) + 1)` region taking `(prep, raw)` and
   emitting `(Code.encode (PublicInput.encode (kMultiToHigh x hspec hA hm)), (prep, raw))` via a
   single `OwnedTabulate` (retaining `(prep, raw)` linearly with zero aliasing).
2. `kMultiPostRegion`: `O(k · m + m + 1)` exact rescaling post-processor taking `(y, (prep, raw))`
   and outputting `(1, S_{e*} · U, outFlows, [])` when `y.1 = 1` (or `(0, 1, [], [])` otherwise).
3. `tKMultiflow (a : ℕ) : TKMultiflow a`: composes `prepAllCommsKeepRegion`, the trivial zero-flow
   shortcut (`A_cnt = 0 ∨ m = 0`), `kMultiEmitHighKeepRegion`, `highSolverRegion a`, and
   `kMultiPostRegion`, then lifts to `SolvesNearLinear` via `solvesNearLinear_of_region`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Setup
open BlockFlow.Word.Applications
open BlockFlow.Word.Applications.Direct

/-! ## 1. Exact flat-stream emitter `kMultiEmitHighKeep` (`O(k · (n + m) + log(m + 2) + 1)`) -/

/-- Packed scalar parameters for `kMultiEmitHighKeep`:
`(n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)`. -/
private abbrev KMultiParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Total length of `Code.encode (Value := ℕ) (kMultiHighData d hv prep hspec hA hm).sections`. -/
def kMultiHighLen (n k A M K : ℕ) : ℕ :=
  let n_h := k * n + 2
  let m_h := M + 2 * A
  9 + 9 * m_h + (1 + 3 * n_h) + 4 + (1 + 3 * m_h) + (1 + 2 * (K + 1)) + (15 * K + 7) + 5

/-- Closed-form `idx`-th word of `Code.encode (Value := ℕ) (kMultiHighData ...).sections`. -/
def kMultiHighWord (x : (MultiPrepResult × List ℕ) × KMultiParams) (idx : ℕ) : ℕ :=
  let prep := x.1.1
  let raw := x.1.2
  let A := prep.1.1
  let M := prep.1.2.1
  let K := prep.1.2.2
  let ids := prep.2.1
  let kepts := prep.2.2.1
  let gOfE := prep.2.2.2.1
  let eOfG := prep.2.2.2.2.1
  let koi := prep.2.2.2.2.2.1
  let sf := prep.2.2.2.2.2.2
  let n := x.2.1
  let m := x.2.2.1
  let k := x.2.2.2.1
  let S := x.2.2.2.2.2.1
  let U_h := x.2.2.2.2.2.2.1
  let eps_h := x.2.2.2.2.2.2.2.1
  let upper_h := x.2.2.2.2.2.2.2.2.1
  let pExp := x.2.2.2.2.2.2.2.2.2.1
  let hi_h := x.2.2.2.2.2.2.2.2.2.2
  let n_h := k * n + 2
  let m_h := M + 2 * A
  let offDem := 9 + 9 * m_h
  let offBlkHdr := offDem + 1 + 3 * n_h
  let offGrp := offBlkHdr + 4
  let offBlk := offGrp + 1 + 3 * m_h
  let offCirc := offBlk + 1 + 2 * (K + 1)
  let offHi := offCirc + 15 * K + 7
  if idx < 9 then
    if idx = 0 then K + 8
    else if idx = 1 then 1
    else if idx = 2 then 5
    else if idx = 3 then n_h
    else if idx = 4 then m_h
    else if idx = 5 then U_h
    else if idx = 6 then eps_h
    else if idx = 7 then 1
    else m_h
  else if idx < offDem then
    let rel := idx - 9
    let e' := rel / 9
    let r := rel % 9
    if r = 0 then 8
    else if r = 1 then
      if e' < M then
        let orig := koi.getD e' 0
        (orig / m) * n + raw.getD (9 + 4 * (orig % m) + 1) 0
      else if e' < M + A then k * n
      else
        let i := ids.getD (e' - (M + A)) 0
        i * n + raw.getD (9 + 4 * m + 1 + 3 * i + 2) 0
    else if r = 2 then
      if e' < M then
        let orig := koi.getD e' 0
        (orig / m) * n + raw.getD (9 + 4 * (orig % m) + 2) 0
      else if e' < M + A then
        let i := ids.getD (e' - M) 0
        i * n + raw.getD (9 + 4 * m + 1 + 3 * i + 1) 0
      else k * n + 1
    else if r = 3 then 0
    else if r = 4 then 0
    else if r = 5 then upper_h
    else if r = 6 then 0
    else if r = 7 then
      if e' < M then sf.getD (koi.getD e' 0) 0 * S
      else if e' < M + A then kepts.getD (e' - M) 0 * S
      else kepts.getD (e' - (M + A)) 0 * S
    else 0
  else if idx < offBlkHdr then
    let rel := idx - offDem
    if rel = 0 then n_h
    else
      let v' := (rel - 1) / 3
      let r := (rel - 1) % 3
      if r = 0 then 2
      else if r = 1 then if v' = k * n + 1 then M * S else 0
      else if v' = k * n then M * S else 0
  else if idx < offGrp then
    let rel := idx - offBlkHdr
    if rel = 0 then 1
    else if rel = 1 then 2
    else K + 1
  else if idx < offBlk then
    let rel := idx - offGrp
    if rel = 0 then m_h
    else
      let e' := (rel - 1) / 3
      let r := (rel - 1) % 3
      if r = 0 then 2
      else if r = 1 then
        if e' < M then gOfE.getD (koi.getD e' 0 % m) 0 else K
      else U_h
  else if idx < offCirc then
    let rel := idx - offBlk
    if rel = 0 then K + 1
    else
      let b := (rel - 1) / 2
      let r := (rel - 1) % 2
      if r = 0 then 1 else b
  else if idx < offHi then
    let rel := idx - offCirc
    if rel < 15 * K then
      let b := rel / 15
      let r := rel % 15
      if r = 0 then 4
      else if r = 1 then 1
      else if r = 2 then 2
      else if r = 3 then 3
      else if r = 4 then 0
      else if r = 5 then b
      else if r = 6 then 0
      else if r = 7 then 3
      else if r = 8 then 1
      else if r = 9 then raw.getD (9 + 4 * (eOfG.getD b 0) + 3) 0 * S
      else if r = 10 then 0
      else if r = 11 then 3
      else if r = 12 then 4
      else if r = 13 then 0
      else 1
    else
      let r := rel - 15 * K
      if r = 0 then 2
      else if r = 1 then 1
      else if r = 2 then 0
      else if r = 3 then 3
      else if r = 4 then 1
      else 0
  else
    let rel := idx - offHi
    if rel = 0 then 1
    else if rel = 1 then 3
    else if rel = 2 then pExp
    else if rel = 3 then 1
    else hi_h

private def kMultiWordKeepFn (z : ((MultiPrepResult × List ℕ) × KMultiParams) × ℕ) :
    (((MultiPrepResult × List ℕ) × KMultiParams) × ℕ) × ℕ :=
  (z, kMultiHighWord z.1 z.2)

private noncomputable def kMultiWordKeepRegion :
    VerifiedRegion (fun z : ((MultiPrepResult × List ℕ) × KMultiParams) × ℕ =>
      (z, kMultiHighWord z.1 z.2)) :=
  (verified_action(kMultiWordKeepFn)).congr (fun _ => rfl)

private noncomputable def kMultiWordKeepTree :
    InvariantProgram kMultiWordKeepRegion.plan.kernel := .infer _

private noncomputable def kMultiWordKeepBound :
    OutputBound (fun z : ((MultiPrepResult × List ℕ) × KMultiParams) × ℕ =>
      (z, kMultiHighWord z.1 z.2)) :=
  Classical.choice
    (kMultiWordKeepRegion.code.outputBound (ht := kMultiWordKeepRegion.growth)
      kMultiWordKeepRegion.plan.correct)

private def kMultiHighLenOf (x : (MultiPrepResult × List ℕ) × KMultiParams) : ℕ :=
  kMultiHighLen x.2.1 x.2.2.2.1 x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2

private noncomputable def kMultiTabPlan :
    Algorithm (fun x : (MultiPrepResult × List ℕ) × KMultiParams =>
      (x, (List.range (kMultiHighLenOf x)).map (kMultiHighWord x))) :=
  OwnedTabulate.plan kMultiHighWord kMultiWordKeepRegion.plan kMultiHighLenOf

private instance : Growth kMultiTabPlan.cost := by
  letI := kMultiWordKeepRegion.growth
  change Growth (fun x : (MultiPrepResult × List ℕ) × KMultiParams =>
    kMultiHighLenOf x + 1 +
      OwnedTabulate.traverseWork kMultiHighWord kMultiWordKeepRegion.plan kMultiHighLenOf x)
  unfold OwnedTabulate.traverseWork kMultiHighLenOf kMultiHighLen
  infer_instance

private noncomputable def kMultiTabTree : InvariantProgram kMultiTabPlan.kernel :=
  OwnedTabulate.tree kMultiHighWord kMultiWordKeepRegion.plan kMultiHighLenOf
    kMultiWordKeepRegion.code kMultiWordKeepTree kMultiWordKeepBound

private noncomputable def kMultiTabRegion :
    VerifiedRegion (fun x : (MultiPrepResult × List ℕ) × KMultiParams =>
      (x, (List.range (kMultiHighLenOf x)).map (kMultiHighWord x))) :=
  VerifiedRegion.ofPlan kMultiTabPlan (compile_invariant_region(kMultiTabTree))

/-- Pure function computing `Code.encode (PublicInput.encode (kMultiToHigh ...))`. -/
def kMultiEmitHigh (prep : MultiPrepResult) (raw : List ℕ) : List ℕ :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let clogM := (Arith.clogAndPow2 (m + 2)).1
  let M := (k + 1) * (2 * m + 2) * U * U
  let S := 8 * M
  let U_h := S * U
  let eps_h := 4 * M * U
  let upper_h := 2 * k * (2 * m + 1) * U * U_h
  let pExp := 8 * (U / eps + 1) * (clogM + 1)
  let hi_h := 2 * k * (2 * m + 1) * U_h
  let params : KMultiParams := (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h)
  (List.range (kMultiHighLen n k prep.1.1 prep.1.2.1 prep.1.2.2)).map
    (kMultiHighWord ((prep, raw), params))

/-- Retaining version: `(prep, raw) ↦ (kMultiEmitHigh prep raw, (prep, raw))`. -/
def kMultiEmitHighKeep (inp : MultiPrepResult × List ℕ) :
    List ℕ × (MultiPrepResult × List ℕ) :=
  (kMultiEmitHigh inp.1 inp.2, inp)

private def kMultiEmitPrep0 (inp : MultiPrepResult × List ℕ) :
    ℕ × (MultiPrepResult × List ℕ) :=
  (inp.2.getD 4 0 + 2, inp)

private def kMultiEmitPrep1 (z : (ℕ × ℕ) × (MultiPrepResult × List ℕ)) :
    (MultiPrepResult × List ℕ) × KMultiParams :=
  let clogM := z.1.1
  let prep := z.2.1
  let raw := z.2.2
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  let eps := raw.getD 7 0
  let M := (k + 1) * (2 * m + 2) * U * U
  let S := 8 * M
  let U_h := S * U
  let eps_h := 4 * M * U
  let upper_h := 2 * k * (2 * m + 1) * U * U_h
  let pExp := 8 * (U / eps + 1) * (clogM + 1)
  let hi_h := 2 * k * (2 * m + 1) * U_h
  ((prep, raw), (n, m, k, U, S, U_h, eps_h, upper_h, pExp, hi_h))

private def kMultiEmitUnpack (z : ((MultiPrepResult × List ℕ) × KMultiParams) × List ℕ) :
    List ℕ × (MultiPrepResult × List ℕ) :=
  (z.2, z.1.1)

/-- Compiled `O(k · (n + m) + log(m + 2) + 1)` region computing `kMultiEmitHighKeep`. -/
noncomputable def kMultiEmitHighKeepRegion : VerifiedRegion kMultiEmitHighKeep :=
  ((verified_action(kMultiEmitPrep0))
    |>.thenDo (Arith.clogAndPow2Region.first (MultiPrepResult × List ℕ))
    |>.thenDo (verified_action(kMultiEmitPrep1))
    |>.thenDo kMultiTabRegion
    |>.thenDo (verified_action(kMultiEmitUnpack))).congr (fun _ => rfl)

theorem kMultiEmitHighKeepRegion_cost (inp : MultiPrepResult × List ℕ) :
    let n := inp.2.getD 3 0
    let m := inp.2.getD 4 0
    let k := inp.2.getD 5 0
    kMultiEmitHighKeepRegion.plan.cost inp ≤
      6 * kMultiHighLen n k inp.1.1.1 inp.1.1.2.1 inp.1.1.2.2 + 6 * Nat.log2 (m + 2) + 30 := by
  intro n m k
  have hc1 := Arith.clogAndPow2Region_cost (m + 2)
  have hc2 := ownedTabulate_action_cost kMultiHighLenOf kMultiHighWord kMultiWordKeepRegion.plan
    (fun _ => rfl) (kMultiEmitPrep1 (Arith.clogAndPow2 (m + 2), inp))
  change ((((1 + Arith.clogAndPow2Region.plan.cost (m + 2)) + 1) +
    kMultiTabRegion.plan.cost (kMultiEmitPrep1 (Arith.clogAndPow2 (m + 2), inp))) + 1) ≤ _
  have htab : kMultiTabRegion.plan.cost (kMultiEmitPrep1 (Arith.clogAndPow2 (m + 2), inp)) =
      6 * kMultiHighLen n k inp.1.1.1 inp.1.1.2.1 inp.1.1.2.2 + 4 := hc2
  rw [htab]
  omega

private theorem flatMap_ofFn_encodeSec_getD' {k w : ℕ} (f : Fin k → List (List ℕ))
    (hw : ∀ i, (encodeSec (f i)).length = w) (i : Fin k) (off : ℕ) (hoff : off < w) :
    ((List.ofFn f).flatMap encodeSec).getD (i.val * w + off) 0 =
      (encodeSec (f i)).getD off 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hw 0]; exact hoff),
        ← List.getD_eq_getElem?_getD]
    | succ i' =>
      simp only [Fin.val_succ]
      have hge : (encodeSec (f 0)).length ≤ (i'.val + 1) * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
      have hsub : (i'.val + 1) * w + off - (encodeSec (f 0)).length = i'.val * w + off := by
        rw [hw 0, Nat.add_mul, Nat.one_mul]; omega
      rw [hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun x => f x.succ) (fun x => hw x.succ) i'

private theorem flatMap_ofFn_len_at {k w : ℕ} (f : Fin k → List ℕ)
    (hw : ∀ a, (f a).length = w) (a : Fin k) :
    ((List.ofFn f).flatMap (fun row => row.length :: row)).getD (a.val * (w + 1)) 0 = w := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    rw [List.ofFn_succ, List.flatMap_cons]
    cases a using Fin.cases with
    | zero => simp [hw 0]
    | succ a' =>
      have hlen0 : ((f 0).length :: f 0).length = w + 1 := by simp [hw 0]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen0, Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega)]
      have hsub : (a'.val + 1) * (w + 1) - ((f 0).length :: f 0).length = a'.val * (w + 1) := by
        rw [hlen0, Nat.add_mul, Nat.one_mul]; omega
      rw [Fin.val_succ, hsub, ← List.getD_eq_getElem?_getD]
      exact ih (fun z => f z.succ) (fun z => hw z.succ) a'

set_option maxHeartbeats 1600000 in
/-- Exactness of `kMultiEmitHigh`: emits `Code.encode (PublicInput.encode (kMultiToHigh ...))`. -/
theorem kMultiEmitHigh_eq (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    kMultiEmitHigh (prepAllComms raw) raw =
      Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (kMultiToHigh x hspec hA hm)) := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hA hm ⊢
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set prep := prepAllComms raw
  set h := kMultiHighData d hv prep hspec hA hm
  have hU : 1 ≤ d.U := kMulti_U_pos hv
  have hS_pos : 1 ≤ kMultiScale d := kMultiScale_pos hv
  have hUh_pos : 1 ≤ kMultiUh d := kMultiUh_pos hv
  have hhdr := kMultiHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧
    raw.getD 6 0 = d.U ∧ raw.getD 7 0 = d.eps at hhdr
  set A := prep.1.1
  set M := prep.1.2.1
  set K := prep.1.2.2
  set S := kMultiScale d
  set U_h := kMultiUh d
  set eps_h := 4 * kMultiMult d * d.U
  set upper_h := 2 * d.k * (2 * d.m + 1) * d.U * U_h
  set hi_h := 2 * d.k * (2 * d.m + 1) * U_h
  set n_h := d.k * d.n + 2
  set m_h := M + 2 * A
  let secHdr : List ℕ := [K + 8, 1, 5, n_h, m_h, U_h, eps_h, 1, m_h]
  let secEdge : List ℕ := (List.ofFn h.toNetData.edgeRow).flatMap (fun r => r.length :: r)
  let secDem : List ℕ := encodeSec (List.ofFn fun v => NetData.signed (h.demand v))
  let secBlkHdr : List ℕ := [1, 2, K + 1, K + 1]
  let secGrp : List ℕ := encodeSec (List.ofFn fun e' : Fin h.m => [(h.group e').val, h.coeff e'])
  let secBlk : List ℕ := encodeSec (List.ofFn fun j : Fin h.J => [(h.block j).val])
  let secCircAct : List ℕ :=
    (List.ofFn fun b : Fin K =>
      circuitRows h.U (h.cost ⟨b.val, by dsimp only [h, kMultiHighData]; omega⟩).circuit).flatMap
      encodeSec
  let secCircZero : List ℕ := [2, 1, 0, 3, 1, 0, 0]
  let secHi : List ℕ := [1, 3, d.pExp, 1, hi_h]
  have hcirc_act (b : Fin K) :
      encodeSec (circuitRows h.U (h.cost ⟨b.val, by dsimp only [h, kMultiHighData]; omega⟩).circuit) =
        [4, 1, 2, 3, 0, b.val, 0, 3, 1,
          d.cap ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩ * S, 0, 3, 4, 0, 1] := by
    dsimp only [h, kMultiHighData]
    rw [dif_pos b.isLt]
    dsimp only [divBlockCost]
    rw [divCircuit_rows U_h hUh_pos (K + 1) ⟨b.val, by omega⟩ _]
    rfl
  have hcirc_zero :
      encodeSec (circuitRows h.U (h.cost ⟨K, by dsimp only [h, kMultiHighData]; omega⟩).circuit) =
        secCircZero := by
    dsimp only [h, kMultiHighData]
    rw [dif_neg (by omega)]
    dsimp only [zeroBlockCost]
    rw [zeroCircuit_rows U_h (K + 1)]
    rfl
  have hsecCirc_split :
      (List.ofFn fun B : Fin h.K => circuitRows h.U (h.cost B).circuit).flatMap encodeSec =
        secCircAct ++ secCircZero := by
    change (List.ofFn fun B : Fin (K + 1) => circuitRows h.U (h.cost B).circuit).flatMap encodeSec = _
    have hofFn : (List.ofFn fun B : Fin (K + 1) => circuitRows h.U (h.cost B).circuit) =
        (List.ofFn fun b : Fin K =>
          circuitRows h.U (h.cost ⟨b.val, by dsimp only [h, kMultiHighData]; omega⟩).circuit) ++
        [circuitRows h.U (h.cost ⟨K, by dsimp only [h, kMultiHighData]; omega⟩).circuit] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hlt : i < K
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
        · have hiK : i = K := by simp at hi1; omega
          subst hiK
          rw [List.getElem_append_right (by simp)]
          simp; rfl
    rw [hofFn, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hcirc_zero]
  have htarget : Formalgo.Code.encode (Value := ℕ) h.sections =
      secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++
        secCircAct ++ secCircZero ++ secHi := by
    rw [code_encode_sections]
    have hseclen : h.sections.length = K + 8 := by
      unfold HighData.sections CircData.sections NetData.sections
      simp [h, kMultiHighData, K]
    rw [hseclen]
    unfold HighData.sections CircData.sections NetData.sections
    simp only [List.append_assoc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hsecCirc_split]
    dsimp only [secHdr, secEdge, secDem, secBlkHdr, secGrp, secBlk, secCircAct, secCircZero, secHi]
    have h1 : encodeSec [[h.n, h.m, h.U, h.eps, h.delta]] =
        [1, 5, n_h, m_h, U_h, eps_h, 1] := rfl
    have h2 : encodeSec (List.ofFn h.toNetData.edgeRow) = m_h :: secEdge := by
      unfold encodeSec; simp [secEdge, h, kMultiHighData, m_h, M, A]
    have h3 : encodeSec [[h.J, h.K]] = [1, 2, K + 1, K + 1] := rfl
    have h4 : encodeSec [[h.p, h.lo, h.hi]] = [1, 3, d.pExp, 1, hi_h] := rfl
    rw [h1, h2, h3, h4]
    simp [List.cons_append]; rfl
  have hlenHdr : secHdr.length = 9 := rfl
  have hlenEdge : secEdge.length = 9 * m_h := by
    have := flatMap_ofFn_uniform_length (w := 8) h.toNetData.edgeRow
      (fun e => by simp [NetData.edgeRow, NetData.signed])
    dsimp only [secEdge]; rw [this]; dsimp only [h, kMultiHighData, m_h, M, A]; ring
  have hlenDem : secDem.length = 1 + 3 * n_h := by
    unfold secDem encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => by simp [NetData.signed])]
    dsimp only [h, kMultiHighData, n_h]; ring
  have hlenBlkHdr : secBlkHdr.length = 4 := rfl
  have hlenGrp : secGrp.length = 1 + 3 * m_h := by
    unfold secGrp encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 2) _ (fun _ => rfl)]
    dsimp only [h, kMultiHighData, m_h, M, A]; ring
  have hlenBlk : secBlk.length = 1 + 2 * (K + 1) := by
    unfold secBlk encodeSec
    rw [List.length_cons, flatMap_ofFn_uniform_length (w := 1) _ (fun _ => rfl)]
    dsimp only [h, kMultiHighData, K]; ring
  have hlenCircAct : secCircAct.length = 15 * K := by
    dsimp only [secCircAct]; rw [List.length_flatMap]
    have hmap : (List.ofFn fun b : Fin K =>
        circuitRows h.U (h.cost ⟨b.val, by dsimp only [h, kMultiHighData]; omega⟩).circuit).map
        (fun s => (encodeSec s).length) = List.replicate K 15 := by
      apply List.ext_getElem
      · simp
      · intro idx _ h2
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
        exact congrArg List.length (hcirc_act ⟨idx, by simpa using h2⟩)
    rw [hmap, List.sum_replicate, smul_eq_mul]; ring
  have hlenCircZero : secCircZero.length = 7 := rfl
  have hlenHi : secHi.length = 5 := rfl
  have htarget_len :
      (Formalgo.Code.encode (Value := ℕ) h.sections).length =
        kMultiHighLen d.n d.k A M K := by
    rw [htarget]
    simp only [List.length_append, hlenHdr, hlenEdge, hlenDem, hlenBlkHdr, hlenGrp, hlenBlk,
      hlenCircAct, hlenCircZero, hlenHi]
    unfold kMultiHighLen; dsimp only [n_h, m_h]; omega
  -- Rewrite LHS `kMultiEmitHigh prep raw` cleanly
  have hlhs_eq : kMultiEmitHigh prep raw =
      (List.range (kMultiHighLen d.n d.k A M K)).map
        (kMultiHighWord ((prep, raw), (d.n, d.m, d.k, d.U, S, U_h, eps_h, upper_h, d.pExp, hi_h))) := by
    unfold kMultiEmitHigh
    dsimp only
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2, Arith.clogAndPow2_fst]
    have hM_eq : (d.k + 1) * (2 * d.m + 2) * d.U * d.U = kMultiMult d := by
      unfold kMultiMult; ring
    have hS_eq : 8 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) = S := by rw [hM_eq]; rfl
    have heps_eq : 4 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) * d.U = eps_h := by rw [hM_eq]
    have hp_eq : 8 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1) = d.pExp := rfl
    have htuple :
        (d.n, d.m, d.k, d.U, 8 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U),
          8 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) * d.U,
          4 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) * d.U,
          2 * d.k * (2 * d.m + 1) * d.U * (8 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) * d.U),
          8 * (d.U / d.eps + 1) * (Nat.clog 2 (d.m + 2) + 1),
          2 * d.k * (2 * d.m + 1) * (8 * ((d.k + 1) * (2 * d.m + 2) * d.U * d.U) * d.U)) =
        (d.n, d.m, d.k, d.U, S, U_h, eps_h, upper_h, d.pExp, hi_h) := by
      rw [hS_eq, heps_eq, hp_eq]; rfl
    rw [htuple]
  change kMultiEmitHigh prep raw = Formalgo.Code.encode (Value := ℕ) h.sections
  rw [hlhs_eq]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, htarget_len]
  · intro idx hidx1 hidx2
    have hidx : idx < kMultiHighLen d.n d.k A M K := by simpa using hidx1
    rw [List.getElem_map, List.getElem_range]
    have hrhs_getD : (Formalgo.Code.encode (Value := ℕ) h.sections)[idx]'hidx2 =
        (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++
          secCircAct ++ secCircZero ++ secHi).getD idx 0 := by
      rw [← List.getD_eq_getElem _ 0 hidx2]; simp only [htarget]
    rw [hrhs_getD]
    set offDem := 9 + 9 * m_h
    set offBlkHdr := offDem + 1 + 3 * n_h
    set offGrp := offBlkHdr + 4
    set offBlk := offGrp + 1 + 3 * m_h
    set offCirc := offBlk + 1 + 2 * (K + 1)
    set offHi := offCirc + 15 * K + 7
    have hget_l : ∀ (a b : List ℕ) (t : ℕ), t < a.length → (a ++ b).getD t 0 = a.getD t 0 := by
      intro a b t hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    have hget_r : ∀ (a b : List ℕ) (t : ℕ), a.length ≤ t →
        (a ++ b).getD t 0 = b.getD (t - a.length) 0 := by
      intro a b t hle
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, ← List.getD_eq_getElem?_getD]
    have hlen1 : secHdr.length = 9 := hlenHdr
    have hlen2 : (secHdr ++ secEdge).length = offDem := by
      rw [List.length_append, hlen1, hlenEdge]
    have hlen3 : (secHdr ++ secEdge ++ secDem).length = offBlkHdr := by
      rw [List.length_append, hlen2, hlenDem]; omega
    have hlen4 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr).length = offGrp := by
      rw [List.length_append, hlen3, hlenBlkHdr]
    have hlen5 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp).length = offBlk := by
      rw [List.length_append, hlen4, hlenGrp]; omega
    have hlen6 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk).length =
        offCirc := by
      rw [List.length_append, hlen5, hlenBlk]; omega
    have hlen7 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++
        secCircAct).length = offCirc + 15 * K := by
      rw [List.length_append, hlen6, hlenCircAct]
    have hlen8 : (secHdr ++ secEdge ++ secDem ++ secBlkHdr ++ secGrp ++ secBlk ++
        secCircAct ++ secCircZero).length = offHi := by
      rw [List.length_append, hlen7, hlenCircZero]
    unfold kMultiHighWord
    dsimp only
    by_cases h1 : idx < 9
    · rw [if_pos h1]
      rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
        hget_l _ _ _ (by rw [hlen6]; omega), hget_l _ _ _ (by rw [hlen5]; omega),
        hget_l _ _ _ (by rw [hlen4]; omega), hget_l _ _ _ (by rw [hlen3]; omega),
        hget_l _ _ _ (by rw [hlen2]; omega), hget_l _ _ _ (by rw [hlen1]; omega)]
      interval_cases idx <;> rfl
    · rw [if_neg h1]
      by_cases h2 : idx < offDem
      · rw [if_pos h2]
        rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
          hget_l _ _ _ (by rw [hlen6]; omega), hget_l _ _ _ (by rw [hlen5]; omega),
          hget_l _ _ _ (by rw [hlen4]; omega), hget_l _ _ _ (by rw [hlen3]; omega),
          hget_l _ _ _ (by rw [hlen2]; omega), hget_r _ _ _ (by rw [hlen1]; omega), hlen1]
        set rel := idx - 9
        set e'Val := rel / 9
        set r := rel % 9
        have he'Lt : e'Val < m_h := by omega
        let e' : Fin h.m := ⟨e'Val, he'Lt⟩
        have hrel_eq : rel = e'.val * 9 + r := by
          dsimp only [e', e'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod rel 9).symm
        have hr_lt : r < 9 := Nat.mod_lt rel (by decide)
        by_cases hr0 : r = 0
        · rw [if_pos hr0, show rel = e'.val * 9 by omega]
          exact (flatMap_ofFn_len_at (w := 8) h.toNetData.edgeRow
            (fun z => by simp [NetData.edgeRow, NetData.signed]) e').symm
        · rw [if_neg hr0, show rel = e'.val * (8 + 1) + 1 + (r - 1) by omega]
          have huni := flatMap_ofFn_uniform_getD (w := 8) h.toNetData.edgeRow
            (fun z => by simp [NetData.edgeRow, NetData.signed]) e' (r - 1) (by omega)
          change _ = ((List.ofFn h.toNetData.edgeRow).flatMap (fun row => row.length :: row)).getD
            (e'.val * (8 + 1) + 1 + (r - 1)) 0
          rw [huni]
          have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
          rcases hr_cases with hr | hr | hr | hr | hr | hr | hr | hr
          · -- r = 1: tail
            rw [hr, if_pos rfl]
            change _ = (h.tail e').val
            dsimp only [h, kMultiHighData, e']
            by_cases heM : e'Val < M
            · rw [if_pos heM, dif_pos heM]
              let e0 : Fin d.m := ⟨prep.2.2.2.2.2.1.getD e'Val 0 % d.m, Nat.mod_lt _ hm⟩
              have hedg := kMultiEdge_getD d e0
              change raw.getD (9 + 4 * e0.val + 1) 0 = (d.tail e0).val ∧ _ at hedg
              rw [hedg.1]
            · rw [if_neg heM, dif_neg heM]
              by_cases heA : e'Val < M + A
              · rw [if_pos heA, dif_pos heA]
              · rw [if_neg heA, dif_neg heA]
                let i0 : Fin d.k := ⟨prep.2.1.getD (e'Val - (M + A)) 0,
                  hspec.ids_lt _ (by omega)⟩
                have htm := kMultiTerm_getD d i0
                change _ ∧ raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 2) 0 = (d.sink i0).val at htm
                rw [htm.2]
          · -- r = 2: head
            rw [hr, if_neg (by decide : ¬ (2 = 1)), if_pos rfl]
            change _ = (h.head e').val
            dsimp only [h, kMultiHighData, e']
            by_cases heM : e'Val < M
            · rw [if_pos heM, dif_pos heM]
              let e0 : Fin d.m := ⟨prep.2.2.2.2.2.1.getD e'Val 0 % d.m, Nat.mod_lt _ hm⟩
              have hedg := kMultiEdge_getD d e0
              change _ ∧ raw.getD (9 + 4 * e0.val + 2) 0 = (d.head e0).val ∧ _ at hedg
              rw [hedg.2.1]
            · rw [if_neg heM, dif_neg heM]
              by_cases heA : e'Val < M + A
              · rw [if_pos heA, dif_pos heA]
                let i0 : Fin d.k := ⟨prep.2.1.getD (e'Val - M) 0, hspec.ids_lt _ (by omega)⟩
                have htm := kMultiTerm_getD d i0
                change raw.getD (9 + 4 * d.m + 1 + 3 * i0.val + 1) 0 = (d.src i0).val ∧ _ at htm
                rw [htm.1]
              · rw [if_neg heA, dif_neg heA]
          · rw [hr, if_neg (by decide : ¬ (3 = 1)), if_neg (by decide : ¬ (3 = 2)), if_pos rfl]; rfl
          · rw [hr, if_neg (by decide : ¬ (4 = 1)), if_neg (by decide : ¬ (4 = 2)),
              if_neg (by decide : ¬ (4 = 3)), if_pos rfl]; rfl
          · rw [hr, if_neg (by decide : ¬ (5 = 1)), if_neg (by decide : ¬ (5 = 2)),
              if_neg (by decide : ¬ (5 = 3)), if_neg (by decide : ¬ (5 = 4)), if_pos rfl]
            change upper_h = (h.upper e').toNat
            dsimp only [h, kMultiHighData, upper_h]
            have hz : (2 * (d.k : ℤ) * (2 * (d.m : ℤ) + 1) * (d.U : ℤ) * (kMultiUh d : ℤ)) =
                ((2 * d.k * (2 * d.m + 1) * d.U * kMultiUh d : ℕ) : ℤ) := by push_cast; ring
            rw [hz, Int.toNat_natCast]
          · rw [hr, if_neg (by decide : ¬ (6 = 1)), if_neg (by decide : ¬ (6 = 2)),
              if_neg (by decide : ¬ (6 = 3)), if_neg (by decide : ¬ (6 = 4)),
              if_neg (by decide : ¬ (6 = 5)), if_pos rfl]
            change 0 = (-h.upper e').toNat
            dsimp only [h, kMultiHighData]
            have hz : -(2 * (d.k : ℤ) * (2 * (d.m : ℤ) + 1) * (d.U : ℤ) * (kMultiUh d : ℤ)) ≤ 0 :=
              neg_nonpos.mpr (by positivity)
            exact (Int.toNat_of_nonpos hz).symm
          · -- r = 7: start pos
            rw [hr, if_neg (by decide : ¬ (7 = 1)), if_neg (by decide : ¬ (7 = 2)),
              if_neg (by decide : ¬ (7 = 3)), if_neg (by decide : ¬ (7 = 4)),
              if_neg (by decide : ¬ (7 = 5)), if_neg (by decide : ¬ (7 = 6)), if_pos rfl]
            change _ = (h.start e').toNat
            dsimp only [h, kMultiHighData, e']
            by_cases heM : e'Val < M
            · rw [if_pos heM, dif_pos heM, Int.toNat_natCast]
            · rw [if_neg heM, dif_neg heM]
              by_cases heA : e'Val < M + A
              · rw [if_pos heA, dif_pos heA, Int.toNat_natCast]
              · rw [if_neg heA, dif_neg heA, Int.toNat_natCast]
          · -- r = 8: start neg = 0
            rw [hr, if_neg (by decide : ¬ (8 = 1)), if_neg (by decide : ¬ (8 = 2)),
              if_neg (by decide : ¬ (8 = 3)), if_neg (by decide : ¬ (8 = 4)),
              if_neg (by decide : ¬ (8 = 5)), if_neg (by decide : ¬ (8 = 6)),
              if_neg (by decide : ¬ (8 = 7))]
            change 0 = (-h.start e').toNat
            dsimp only [h, kMultiHighData, e']
            by_cases heM : e'Val < M
            · rw [dif_pos heM]
              exact (Int.toNat_of_nonpos (neg_nonpos.mpr
                (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
            · rw [dif_neg heM]
              by_cases heA : e'Val < M + A
              · rw [dif_pos heA]
                exact (Int.toNat_of_nonpos (neg_nonpos.mpr
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
              · rw [dif_neg heA]
                exact (Int.toNat_of_nonpos (neg_nonpos.mpr
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
      · rw [if_neg h2]
        by_cases h3 : idx < offBlkHdr
        · rw [if_pos h3]
          rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
            hget_l _ _ _ (by rw [hlen6]; omega), hget_l _ _ _ (by rw [hlen5]; omega),
            hget_l _ _ _ (by rw [hlen4]; omega), hget_l _ _ _ (by rw [hlen3]; omega),
            hget_r _ _ _ (by rw [hlen2]; omega), hlen2]
          set rel := idx - offDem
          by_cases hrel0 : rel = 0
          · rw [if_pos hrel0, hrel0]
            simp only [secDem, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
          · rw [if_neg hrel0]
            set v'Val := (rel - 1) / 3
            set r := (rel - 1) % 3
            have hv'Lt : v'Val < n_h := by omega
            let v' : Fin h.n := ⟨v'Val, hv'Lt⟩
            have hsec_sub : secDem.getD rel 0 =
                ((List.ofFn fun u : Fin h.n => NetData.signed (h.demand u)).flatMap
                  (fun row => row.length :: row)).getD (rel - 1) 0 := by
              unfold secDem encodeSec
              conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
              rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
            rw [hsec_sub]
            have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
            have hrel_eq : rel - 1 = v'.val * 3 + r := by
              dsimp only [v', v'Val, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod (rel - 1) 3).symm
            by_cases hr0 : r = 0
            · rw [if_pos hr0, show rel - 1 = v'.val * 3 by omega]
              exact (flatMap_ofFn_len_at (w := 2) _ (fun _ => rfl) v').symm
            · rw [if_neg hr0, show rel - 1 = v'.val * (2 + 1) + 1 + (r - 1) by omega]
              rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) v' (r - 1) (by omega)]
              rcases (by omega : r = 1 ∨ r = 2) with hr | hr
              · rw [hr, if_pos rfl]
                change (if v'Val = d.k * d.n + 1 then M * S else 0) = (h.demand v').toNat
                dsimp only [h, kMultiHighData, v']
                by_cases hvS : v'Val = d.k * d.n
                · rw [if_neg (by omega), if_pos hvS]
                  exact (Int.toNat_of_nonpos (neg_nonpos.mpr
                    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
                · rw [if_neg hvS]
                  by_cases hvT : v'Val = d.k * d.n + 1
                  · rw [if_pos hvT, if_pos hvT, Int.toNat_natCast]
                  · rw [if_neg hvT, if_neg hvT]; rfl
              · rw [hr, if_neg (by decide : ¬ (2 = 1))]
                change (if v'Val = d.k * d.n then M * S else 0) = (-h.demand v').toNat
                dsimp only [h, kMultiHighData, v']
                by_cases hvS : v'Val = d.k * d.n
                · rw [if_pos hvS, if_pos hvS, neg_neg, Int.toNat_natCast]
                · rw [if_neg hvS, if_neg hvS]
                  by_cases hvT : v'Val = d.k * d.n + 1
                  · rw [if_pos hvT]
                    exact (Int.toNat_of_nonpos (neg_nonpos.mpr
                      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).symm
                  · rw [if_neg hvT]; rfl
        · rw [if_neg h3]
          by_cases h4 : idx < offGrp
          · rw [if_pos h4]
            rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
              hget_l _ _ _ (by rw [hlen6]; omega), hget_l _ _ _ (by rw [hlen5]; omega),
              hget_l _ _ _ (by rw [hlen4]; omega), hget_r _ _ _ (by rw [hlen3]; omega), hlen3]
            have hrel_lt : idx - offBlkHdr < 4 := by omega
            generalize idx - offBlkHdr = rel at hrel_lt ⊢
            interval_cases rel <;> rfl
          · rw [if_neg h4]
            by_cases h5 : idx < offBlk
            · rw [if_pos h5]
              rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
                hget_l _ _ _ (by rw [hlen6]; omega), hget_l _ _ _ (by rw [hlen5]; omega),
                hget_r _ _ _ (by rw [hlen4]; omega), hlen4]
              set rel := idx - offGrp
              by_cases hrel0 : rel = 0
              · rw [if_pos hrel0, hrel0]
                simp only [secGrp, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
              · rw [if_neg hrel0]
                set e'Val := (rel - 1) / 3
                set r := (rel - 1) % 3
                have he'Lt : e'Val < m_h := by omega
                let e' : Fin h.m := ⟨e'Val, he'Lt⟩
                have hsec_sub : secGrp.getD rel 0 =
                    ((List.ofFn fun u : Fin h.m => [(h.group u).val, h.coeff u]).flatMap
                      (fun row => row.length :: row)).getD (rel - 1) 0 := by
                  unfold secGrp encodeSec
                  conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                    ← List.getD_eq_getElem?_getD]
                rw [hsec_sub]
                have hr_lt : r < 3 := Nat.mod_lt _ (by decide)
                have hrel_eq : rel - 1 = e'.val * 3 + r := by
                  dsimp only [e', e'Val, r]; rw [Nat.mul_comm]
                  exact (Nat.div_add_mod (rel - 1) 3).symm
                by_cases hr0 : r = 0
                · rw [if_pos hr0, show rel - 1 = e'.val * 3 by omega]
                  exact (flatMap_ofFn_len_at (w := 2) _ (fun _ => rfl) e').symm
                · rw [if_neg hr0, show rel - 1 = e'.val * (2 + 1) + 1 + (r - 1) by omega]
                  rw [flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) e' (r - 1) (by omega)]
                  rcases (by omega : r = 1 ∨ r = 2) with hr | hr
                  · rw [hr, if_pos rfl]
                    change (if e'Val < M then _ else K) = (h.group e').val
                    dsimp only [h, kMultiHighData, e']
                    by_cases heM : e'Val < M
                    · rw [if_pos heM, dif_pos heM]
                    · rw [if_neg heM, dif_neg heM]
                  · rw [hr, if_neg (by decide : ¬ (2 = 1))]; rfl
            · rw [if_neg h5]
              by_cases h6 : idx < offCirc
              · rw [if_pos h6]
                rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
                  hget_l _ _ _ (by rw [hlen6]; omega), hget_r _ _ _ (by rw [hlen5]; omega), hlen5]
                set rel := idx - offBlk
                by_cases hrel0 : rel = 0
                · rw [if_pos hrel0, hrel0]
                  simp only [secBlk, encodeSec, List.getD_cons_zero, List.length_ofFn]; rfl
                · rw [if_neg hrel0]
                  set bVal := (rel - 1) / 2
                  set r := (rel - 1) % 2
                  have hbLt : bVal < K + 1 := by omega
                  let b : Fin h.J := ⟨bVal, hbLt⟩
                  have hsec_sub : secBlk.getD rel 0 =
                      ((List.ofFn fun j : Fin h.J => [(h.block j).val]).flatMap
                        (fun row => row.length :: row)).getD (rel - 1) 0 := by
                    unfold secBlk encodeSec
                    conv_lhs => rw [show rel = (rel - 1) + 1 by omega]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                      ← List.getD_eq_getElem?_getD]
                  rw [hsec_sub]
                  have hr_lt : r < 2 := Nat.mod_lt _ (by decide)
                  have hrel_eq : rel - 1 = b.val * 2 + r := by
                    dsimp only [b, bVal, r]; rw [Nat.mul_comm]
                    exact (Nat.div_add_mod (rel - 1) 2).symm
                  by_cases hr0 : r = 0
                  · rw [if_pos hr0, show rel - 1 = b.val * 2 by omega]
                    exact (flatMap_ofFn_len_at (w := 1) _ (fun _ => rfl) b).symm
                  · rw [if_neg hr0, show rel - 1 = b.val * (1 + 1) + 1 + 0 by omega]
                    rw [flatMap_ofFn_uniform_getD (w := 1) _ (fun _ => rfl) b 0 (by decide)]
                    rfl
              · rw [if_neg h6]
                by_cases h7 : idx < offHi
                · rw [if_pos h7]
                  set rel := idx - offCirc
                  by_cases hrelA : rel < 15 * K
                  · rw [if_pos hrelA]
                    rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_l _ _ _ (by rw [hlen7]; omega),
                      hget_r _ _ _ (by rw [hlen6]; omega), hlen6]
                    set bVal := rel / 15
                    set r := rel % 15
                    have hbLt : bVal < K := by omega
                    let b : Fin K := ⟨bVal, hbLt⟩
                    have hr_lt : r < 15 := Nat.mod_lt _ (by decide)
                    have hrel_eq : rel = b.val * 15 + r := by
                      dsimp only [b, bVal, r]; rw [Nat.mul_comm]
                      exact (Nat.div_add_mod rel 15).symm
                    have hcirc_get : secCircAct.getD rel 0 =
                        ([4, 1, 2, 3, 0, b.val, 0, 3, 1,
                          d.cap ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩ * S,
                          0, 3, 4, 0, 1]).getD r 0 := by
                      rw [hrel_eq]
                      have hw15 : ∀ b' : Fin K,
                          (encodeSec (circuitRows h.U
                            (h.cost ⟨b'.val, by dsimp only [h, kMultiHighData]; omega⟩).circuit)).length = 15 :=
                        fun b' => by rw [hcirc_act b']; rfl
                      have hfm := flatMap_ofFn_encodeSec_getD' _ hw15 b r hr_lt
                      dsimp only [secCircAct]
                      rw [hfm, hcirc_act b]
                    rw [hcirc_get]
                    let eb : Fin d.m := ⟨prep.2.2.2.2.1.getD b.val 0, hspec.eOfG_lt b.val b.isLt⟩
                    have hedg := kMultiEdge_getD d eb
                    change _ ∧ _ ∧ raw.getD (9 + 4 * eb.val + 3) 0 = d.cap eb at hedg
                    rw [hedg.2.2]
                    interval_cases r <;> rfl
                  · rw [if_neg hrelA]
                    rw [hget_l _ _ _ (by rw [hlen8]; omega), hget_r _ _ _ (by rw [hlen7]; omega),
                      hlen7, show idx - (offCirc + 15 * K) = rel - 15 * K by omega]
                    have hr_lt : rel - 15 * K < 7 := by omega
                    generalize rel - 15 * K = r at hr_lt ⊢
                    interval_cases r <;> rfl
                · rw [if_neg h7]
                  rw [hget_r _ _ _ (by rw [hlen8]; omega), hlen8]
                  have hrel_lt : idx - offHi < 5 := by
                    unfold kMultiHighLen at hidx; dsimp only [n_h, m_h] at hidx ⊢; omega
                  generalize idx - offHi = rel at hrel_lt ⊢
                  interval_cases rel <;> rfl

/-! ## 2. Exact Rescaling Post-Processor `kMultiPostRegion` (`O(k · m + m + 1)`) -/

/-! ### Pass 1: Accumulate per-edge total numerator `S_arr[e] = ∑_{t : e} (pos_t - neg_t)` -/

/-- State: `((rem, t, m), (S_arr, koi, flows_y))`. -/
private abbrev PostSumState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))

private def postSumRem (s : PostSumState) : ℕ := s.1.1
private def postSumDone (_ : PostSumState) : ℕ := 0

private def postSumStep (s : PostSumState) : PostSumState :=
  let rem := s.1.1
  let t := s.1.2.1
  let m := s.1.2.2
  let S_arr := s.2.1
  let koi := s.2.2.1
  let flows_y := s.2.2.2
  let e := koi.getD t 0 % m
  let p := flows_y.getD t (0, 0)
  let num := p.1 - p.2
  let S_arr' := S_arr.set e (S_arr.getD e 0 + num)
  ((rem - 1, t + 1, m), (S_arr', koi, flows_y))

private noncomputable def postSumStepRegion : VerifiedRegion postSumStep :=
  verified_action(postSumStep)

private noncomputable def postSumProbe : CheckedProbe (Countdown.more postSumRem postSumDone) :=
  compile_checked_probe(Countdown.more postSumRem postSumDone)

private def postSumBound :
    IterationBound (Kernel.call postSumStep postSumStepRegion.plan.cost) where
  cap := bilinearEnv
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK ((k + 1) * m) s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, h122, by simpa using h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hrem, ht, hm, hS, hkoi, hfl⟩ := hst
    have hm1 : 0 < m := by
      have := SizeOK.nat_iff.mp hm; omega
    have hremv := SizeOK.nat_iff.mp hrem
    have htv := SizeOK.nat_iff.mp ht
    have hp1 : (s.2.2.2.getD s.1.2.1 (0, 0)).1 < m := by
      rw [List.getD_eq_getElem?_getD]
      have hpair : SizeOK m (s.2.2.2[s.1.2.1]?.getD (0, 0)) := SizeOK.rowGet hfl
        (SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm1, SizeOK.nat_iff.mpr hm1⟩)
      exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hpair).1
    have hsub : (s.2.2.2.getD s.1.2.1 (0, 0)).1 - (s.2.2.2.getD s.1.2.1 (0, 0)).2 < m := by omega
    have hSold : s.2.1.getD (s.2.2.1.getD s.1.2.1 0 % s.1.2.2) 0 < (k + 1) * m := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.nat_iff.mp (SizeOK.rowGet hS (SizeOK.nat_iff.mpr (by nlinarith)))
    have hSnew : SizeOK ((k + 1 + 1) * m)
        (s.2.1.set (s.2.2.1.getD s.1.2.1 0 % s.1.2.2)
          (s.2.1.getD (s.2.2.1.getD s.1.2.1 0 % s.1.2.2) 0 +
            ((s.2.2.2.getD s.1.2.1 (0, 0)).1 - (s.2.2.2.getD s.1.2.1 (0, 0)).2))) :=
      SizeOK.rowSet (hS.widen (by nlinarith)) (SizeOK.nat_iff.mpr (by nlinarith only [hSold, hsub]))
    exact ⟨SizeOK.nat_iff.mpr (by unfold postSumStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold postSumStep; dsimp only; omega),
      hm, hSnew, hkoi, hfl⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hrem, ht, hm, hS, hkoi, hfl⟩ := hst
    have hcap : m + k ≤ bilinearEnv.eval m k ∧ (k + 1) * m ≤ bilinearEnv.eval m k := by
      dsimp only [bilinearEnv]; constructor <;> nlinarith
    have hm_le : m ≤ bilinearEnv.eval m k := by dsimp only [bilinearEnv]; nlinarith
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
          ⟨hrem.widen hcap.1, SizeOK.pair_iff.mpr ⟨ht.widen hcap.1, hm.widen hm_le⟩⟩,
       SizeOK.pair_iff.mpr
          ⟨hS.widen hcap.2, SizeOK.pair_iff.mpr ⟨hkoi.widen hm_le, hfl.widen hm_le⟩⟩⟩

private instance : Growth postSumRem := by unfold postSumRem; infer_instance

private noncomputable def postSumLoopRegion :
    VerifiedRegion (Countdown.output postSumRem postSumDone postSumStep) :=
  VerifiedRegion.countdown postSumRem postSumDone postSumStep postSumStepRegion postSumProbe
    (fun _ _ => rfl) postSumBound

/-! ### Pass 2: Find `eStar` maximizing `S_e / cap e` via cross-multiplication -/

/-- State: `((rem, e, bestE, bestS, bestCap), (S_arr, raw))`. -/
private abbrev PostMaxState := (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def postMaxRem (s : PostMaxState) : ℕ := s.1.1
private def postMaxDone (_ : PostMaxState) : ℕ := 0

private def postMaxStep (s : PostMaxState) : PostMaxState :=
  let rem := s.1.1
  let e := s.1.2.1
  let bestE := s.1.2.2.1
  let bestS := s.1.2.2.2.1
  let bestCap := s.1.2.2.2.2
  let S_arr := s.2.1
  let raw := s.2.2
  let sCur := S_arr.getD e 0
  let cCur := raw.getD (9 + 4 * e + 3) 0
  if bestS * cCur < sCur * bestCap then
    ((rem - 1, e + 1, e, sCur, cCur), (S_arr, raw))
  else
    ((rem - 1, e + 1, bestE, bestS, bestCap), (S_arr, raw))

private noncomputable def postMaxStepRegion : VerifiedRegion postMaxStep :=
  verified_action(postMaxStep)

private noncomputable def postMaxProbe : CheckedProbe (Countdown.more postMaxRem postMaxDone) :=
  compile_checked_probe(Countdown.more postMaxRem postMaxDone)

private def postMaxBound :
    IterationBound (Kernel.call postMaxStep postMaxStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h1221, h12221, h12222, h21, h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hrem, he, hbE, hbS, hbC, hS, hraw⟩ := hst
    have hm1 : 0 < m := by have := SizeOK.nat_iff.mp hbS; omega
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hbEv := SizeOK.nat_iff.mp hbE
    have hsCur : SizeOK m (s.2.1.getD s.1.2.1 0) := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.rowGet hS (SizeOK.nat_iff.mpr hm1)
    have hcCur : SizeOK m (s.2.2.getD (9 + 4 * s.1.2.1 + 3) 0) := by
      rw [List.getD_eq_getElem?_getD]
      exact SizeOK.rowGet hraw (SizeOK.nat_iff.mpr hm1)
    unfold postMaxStep; dsimp only
    split_ifs <;> dsimp only
    · exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hsCur, hcCur, hS, hraw⟩
    · exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hbS, hbC, hS, hraw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hrem, he, hbE, hbS, hbC, hS, hraw⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨he.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hbE.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hbS.widen (by omega), hbC.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hS.widen (by omega), hraw.widen (by omega)⟩⟩

private instance : Growth postMaxRem := by unfold postMaxRem; infer_instance

private noncomputable def postMaxLoopRegion :
    VerifiedRegion (Countdown.output postMaxRem postMaxDone postMaxStep) :=
  VerifiedRegion.countdown postMaxRem postMaxDone postMaxStep postMaxStepRegion postMaxProbe
    (fun s _ => by unfold postMaxRem postMaxStep; dsimp only; split_ifs <;> rfl) postMaxBound

/-! ### Pass 3: Scatter `outNums[koi[t]] := (pos_t - neg_t) * bestCap` -/

/-- Quadratic envelope `m * m + m + i` for constant-product loop writes. -/
private def quadEnv : Envelope where
  eval m i := m * m + m + i
  mono hm hi := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hm hm) hm) hi
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    exact Growth.add (f := fun x => f x * f x + f x) (g := g)

/-- State: `((rem, t, bestCap), (outNums, koi, flows_y))`. -/
private abbrev PostFillState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))

private def postFillRem (s : PostFillState) : ℕ := s.1.1
private def postFillDone (_ : PostFillState) : ℕ := 0

private def postFillStep (s : PostFillState) : PostFillState :=
  let rem := s.1.1
  let t := s.1.2.1
  let bestCap := s.1.2.2
  let outNums := s.2.1
  let koi := s.2.2.1
  let flows_y := s.2.2.2
  let orig := koi.getD t 0
  let p := flows_y.getD t (0, 0)
  let num := p.1 - p.2
  let outNums' := outNums.set orig (num * bestCap)
  ((rem - 1, t + 1, bestCap), (outNums', koi, flows_y))

private noncomputable def postFillStepRegion : VerifiedRegion postFillStep :=
  verified_action(postFillStep)

private noncomputable def postFillProbe : CheckedProbe (Countdown.more postFillRem postFillDone) :=
  compile_checked_probe(Countdown.more postFillRem postFillDone)

private def postFillBound :
    IterationBound (Kernel.call postFillStep postFillStepRegion.plan.cost) where
  cap := quadEnv
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK (m * m + m) s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, h122, h21.widen (by nlinarith), h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hrem, ht, hbC, hOut, hkoi, hfl⟩ := hst
    have hbCv := SizeOK.nat_iff.mp hbC
    have hm1 : 0 < m := by omega
    have hremv := SizeOK.nat_iff.mp hrem
    have htv := SizeOK.nat_iff.mp ht
    have hp1 : (s.2.2.2.getD s.1.2.1 (0, 0)).1 < m := by
      rw [List.getD_eq_getElem?_getD]
      have hpair : SizeOK m (s.2.2.2[s.1.2.1]?.getD (0, 0)) := SizeOK.rowGet hfl
        (SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hm1, SizeOK.nat_iff.mpr hm1⟩)
      exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hpair).1
    have hprod : ((s.2.2.2.getD s.1.2.1 (0, 0)).1 - (s.2.2.2.getD s.1.2.1 (0, 0)).2) * s.1.2.2 <
        m * m + m := by
      have h1 : (s.2.2.2.getD s.1.2.1 (0, 0)).1 - (s.2.2.2.getD s.1.2.1 (0, 0)).2 < m := by omega
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hbCv
      omega
    have hOutNew : SizeOK (m * m + m)
        (s.2.1.set (s.2.2.1.getD s.1.2.1 0)
          (((s.2.2.2.getD s.1.2.1 (0, 0)).1 - (s.2.2.2.getD s.1.2.1 (0, 0)).2) * s.1.2.2)) :=
      SizeOK.rowSet hOut (SizeOK.nat_iff.mpr hprod)
    exact ⟨SizeOK.nat_iff.mpr (by unfold postFillStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold postFillStep; dsimp only; omega),
      hbC, hOutNew, hkoi, hfl⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hrem, ht, hbC, hOut, hkoi, hfl⟩ := hst
    have h1 : m + k ≤ quadEnv.eval m k := by dsimp only [quadEnv]; omega
    have h2 : m * m + m ≤ quadEnv.eval m k := by dsimp only [quadEnv]; omega
    have hm_le : m ≤ quadEnv.eval m k := by dsimp only [quadEnv]; omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr
          ⟨hrem.widen h1, SizeOK.pair_iff.mpr ⟨ht.widen h1, hbC.widen hm_le⟩⟩,
       SizeOK.pair_iff.mpr
          ⟨hOut.widen h2, SizeOK.pair_iff.mpr ⟨hkoi.widen hm_le, hfl.widen hm_le⟩⟩⟩

private instance : Growth postFillRem := by unfold postFillRem; infer_instance

private noncomputable def postFillLoopRegion :
    VerifiedRegion (Countdown.output postFillRem postFillDone postFillStep) :=
  VerifiedRegion.countdown postFillRem postFillDone postFillStep postFillStepRegion postFillProbe
    (fun _ _ => rfl) postFillBound

/-! ### Pass 4: Convert `outNums : List ℕ` into `outFlows : List (ℕ × ℕ)` via `OwnedTabulate` -/

private def postPairEntry (x : List ℕ × ℕ) (idx : ℕ) : ℕ × ℕ :=
  (x.1.getD idx 0, 0)

private def postPairKeepFn (z : (List ℕ × ℕ) × ℕ) : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) :=
  (z, postPairEntry z.1 z.2)

private noncomputable def postPairKeepRegion :
    VerifiedRegion (fun z : (List ℕ × ℕ) × ℕ => (z, postPairEntry z.1 z.2)) :=
  (verified_action(postPairKeepFn)).congr (fun _ => rfl)

private noncomputable def postPairKeepTree :
    InvariantProgram postPairKeepRegion.plan.kernel := .infer _

private noncomputable def postPairKeepBound :
    OutputBound (fun z : (List ℕ × ℕ) × ℕ => (z, postPairEntry z.1 z.2)) :=
  Classical.choice
    (postPairKeepRegion.code.outputBound (ht := postPairKeepRegion.growth)
      postPairKeepRegion.plan.correct)

private def postPairLen (x : List ℕ × ℕ) : ℕ := x.2

private noncomputable def postPairTabPlan :
    Algorithm (fun x : List ℕ × ℕ => (x, (List.range (postPairLen x)).map (postPairEntry x))) :=
  OwnedTabulate.plan postPairEntry postPairKeepRegion.plan postPairLen

private instance : Growth postPairTabPlan.cost := by
  letI := postPairKeepRegion.growth
  change Growth (fun x : List ℕ × ℕ =>
    postPairLen x + 1 +
      OwnedTabulate.traverseWork postPairEntry postPairKeepRegion.plan postPairLen x)
  unfold OwnedTabulate.traverseWork postPairLen
  infer_instance

private noncomputable def postPairTabTree : InvariantProgram postPairTabPlan.kernel :=
  OwnedTabulate.tree postPairEntry postPairKeepRegion.plan postPairLen
    postPairKeepRegion.code postPairPairTreeFix postPairKeepBound
where
  postPairPairTreeFix := postPairKeepTree

private noncomputable def postPairTabRegion :
    VerifiedRegion
      (fun x : List ℕ × ℕ => (x, (List.range (postPairLen x)).map (postPairEntry x))) :=
  VerifiedRegion.ofPlan postPairTabPlan (compile_invariant_region(postPairTabTree))

/-! ### Full Post-Processor `kMultiPost` & `kMultiPostRegion` -/

/-- Exact rescaling post-processor: on `(y, (prep, raw))`, returns `(0, 1, [], [])` if `y.1 ≠ 1`,
and otherwise computes `S_arr`, `eStar`, `outNums`, and `(1, bestS * U, outFlows, [])`. -/
def kMultiPost (inp : Output × (MultiPrepResult × List ℕ)) : Output :=
  let y := inp.1
  let prep := inp.2.1
  let raw := inp.2.2
  if y.1 ≠ 1 then (0, 1, [], [])
  else
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    let U := raw.getD 6 0
    let M := prep.1.2.1
    let koi := prep.2.2.2.2.2.1
    let flows_y := y.2.2.1
    let s1 := Countdown.output postSumRem postSumDone postSumStep
      ((M, 0, m), (List.replicate m 0, koi, flows_y))
    let S_arr := s1.2.1
    let s2 := Countdown.output postMaxRem postMaxDone postMaxStep
      ((m, 0, 0, S_arr.getD 0 0, raw.getD 12 0), (S_arr, raw))
    let bestS := s2.1.2.2.2.1
    let bestCap := s2.1.2.2.2.2
    let s3 := Countdown.output postFillRem postFillDone postFillStep
      ((M, 0, bestCap), (List.replicate (k * m) 0, s1.2.2.1, s1.2.2.2))
    let outNums := s3.2.1
    let outFlows := (List.range (k * m)).map (postPairEntry (outNums, k * m))
    (1, bestS * U, outFlows, [])

private abbrev PostIn := Output × (MultiPrepResult × List ℕ)
private def postFailTest (z : PostIn) : Prop := z.1.1 ≠ 1
private instance : DecidablePred postFailTest := fun z => inferInstanceAs (Decidable (z.1.1 ≠ 1))
private noncomputable def postFailProbe : CheckedProbe postFailTest :=
  compile_checked_probe(postFailTest)

private def postFail0 (z : PostIn) : ℕ × PostIn := (0, z)
private def postFail1 (z : List (ℕ × ℕ) × PostIn) : ℕ × (List (ℕ × ℕ) × PostIn) := (0, z)
private def postFail2 (z : List (ℕ × ℕ) × (List (ℕ × ℕ) × PostIn)) : Output := (0, 1, z.2.1, z.1)

private def postOk0 (z : PostIn) :
    ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List ℕ)) :=
  let y := z.1
  let prep := z.2.1
  let raw := z.2.2
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let U := raw.getD 6 0
  (m, ((prep.1.2.1, k, m, U), (prep.2.2.2.2.2.1, y.2.2.1, raw)))

private def postOk1 (z : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List ℕ))) :
    PostSumState × ((ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let S_arr := z.1
  let M := z.2.1.1
  let k := z.2.1.2.1
  let m := z.2.1.2.2.1
  let U := z.2.1.2.2.2
  let koi := z.2.2.1
  let flows_y := z.2.2.2.1
  let raw := z.2.2.2.2
  (((M, 0, m), (S_arr, koi, flows_y)), ((M, k, m, U), raw))

private def postOk2 (z : PostSumState × ((ℕ × ℕ × ℕ × ℕ) × List ℕ)) :
    PostMaxState × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))) :=
  let S_arr := z.1.2.1
  let koi := z.1.2.2.1
  let flows_y := z.1.2.2.2
  let M := z.2.1.1
  let k := z.2.1.2.1
  let m := z.2.1.2.2.1
  let U := z.2.1.2.2.2
  let raw := z.2.2
  (((m, 0, 0, S_arr.getD 0 0, raw.getD 12 0), (S_arr, raw)), ((M, k, m, U), (koi, flows_y)))

private def postOk3 (z : PostMaxState × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ)))) :
    ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))) :=
  let bestS := z.1.1.2.2.2.1
  let bestCap := z.1.1.2.2.2.2
  let M := z.2.1.1
  let k := z.2.1.2.1
  let m := z.2.1.2.2.1
  let U := z.2.1.2.2.2
  (k * m, ((M, k * m, bestS * U, bestCap), z.2.2))

private def postOk4 (z : List ℕ × ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ)))) :
    PostFillState × (ℕ × ℕ) :=
  let outNums := z.1
  let M := z.2.1.1
  let km := z.2.1.2.1
  let dOut := z.2.1.2.2.1
  let bestCap := z.2.1.2.2.2
  (((M, 0, bestCap), (outNums, z.2.2.1, z.2.2.2)), (km, dOut))

private def postOk5 (z : PostFillState × (ℕ × ℕ)) : (List ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) :=
  ((z.1.2.1, z.2.1), (z.2.2, z.1.2.2.2))

private def postOk6 (z : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) :
    ℕ × (ℕ × List (ℕ × ℕ)) :=
  (0, (z.2.1, z.1.2))

private def postOk7 (z : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) : Output :=
  (1, z.2.1, z.2.2, z.1)

private noncomputable def kMultiPostFailRegion :
    VerifiedRegion (fun _ : PostIn => ((0, 1, [], []) : Output)) :=
  ((verified_action(postFail0))
    |>.thenDo (zeroPairsRegion.first PostIn)
    |>.thenDo (verified_action(postFail1))
    |>.thenDo (zeroPairsRegion.first (List (ℕ × ℕ) × PostIn))
    |>.thenDo (verified_action(postFail2))).congr (fun _ => rfl)

private noncomputable def kMultiPostOkRegion : VerifiedRegion (fun z : PostIn =>
    let y := z.1
    let prep := z.2.1
    let raw := z.2.2
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    let U := raw.getD 6 0
    let M := prep.1.2.1
    let s1 := Countdown.output postSumRem postSumDone postSumStep
      ((M, 0, m), (List.replicate m 0, prep.2.2.2.2.2.1, y.2.2.1))
    let S_arr := s1.2.1
    let s2 := Countdown.output postMaxRem postMaxDone postMaxStep
      ((m, 0, 0, S_arr.getD 0 0, raw.getD 12 0), (S_arr, raw))
    let bestS := s2.1.2.2.2.1
    let bestCap := s2.1.2.2.2.2
    let s3 := Countdown.output postFillRem postFillDone postFillStep
      ((M, 0, bestCap), (List.replicate (k * m) 0, s1.2.2.1, s1.2.2.2))
    let outNums := s3.2.1
    let outFlows := (List.range (k * m)).map (postPairEntry (outNums, k * m))
    ((1, bestS * U, outFlows, []) : Output)) :=
  ((verified_action(postOk0))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List ℕ)))
    |>.thenDo (verified_action(postOk1))
    |>.thenDo (postSumLoopRegion.first ((ℕ × ℕ × ℕ × ℕ) × List ℕ))
    |>.thenDo (verified_action(postOk2))
    |>.thenDo (postMaxLoopRegion.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))))
    |>.thenDo (verified_action(postOk3))
    |>.thenDo (zerosRegion.first ((ℕ × ℕ × ℕ × ℕ) × (List ℕ × List (ℕ × ℕ))))
    |>.thenDo (verified_action(postOk4))
    |>.thenDo (postFillLoopRegion.first (ℕ × ℕ))
    |>.thenDo (verified_action(postOk5))
    |>.thenDo (postPairTabRegion.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_action(postOk6))
    |>.thenDo (zeroPairsRegion.first (ℕ × List (ℕ × ℕ)))
    |>.thenDo (verified_action(postOk7))).congr (fun _ => rfl)

/-- Compiled `O(k · m + m + 1)` region computing `kMultiPost`. -/
noncomputable def kMultiPostRegion : VerifiedRegion kMultiPost :=
  (VerifiedRegion.branch postFailTest postFailProbe kMultiPostFailRegion kMultiPostOkRegion).congr
    (fun _ => rfl)

theorem kMultiPost_flag (inp : Output × (MultiPrepResult × List ℕ)) :
    (kMultiPost inp).1 = if inp.1.1 = 1 then 1 else 0 := by
  unfold kMultiPost
  dsimp only
  split_ifs with h1 h2 <;> simp_all

theorem kMultiPostRegion_cost (inp : Output × (MultiPrepResult × List ℕ)) :
    let m := inp.2.2.getD 4 0
    let k := inp.2.2.getD 5 0
    let M := inp.2.1.1.2.1
    kMultiPostRegion.plan.cost inp ≤ 20 * (M + k * m + m) + 60 := by
  intro m k M
  dsimp only [kMultiPostRegion, kMultiPostFailRegion, kMultiPostOkRegion,
    VerifiedRegion.congr, VerifiedRegion.branch, VerifiedRegion.thenDo,
    VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr, Algorithm.branchMetered,
    Algorithm.thenDo, Algorithm.first, Algorithm.act, postFailTest, postFail0, postFail1, postFail2,
    postOk0, postOk1, postOk2, postOk3, postOk4, postOk5, postOk6, postOk7]
  split_ifs
  · have hzp : zeroPairsRegion.plan.cost 0 = 5 := zeroPairsRegion_cost 0
    rw [hzp]; omega
  · have hz1 : zerosRegion.plan.cost m = 6 * m + 5 := zerosRegion_cost m
    have hz2 : zerosRegion.plan.cost (k * m) = 6 * (k * m) + 5 := zerosRegion_cost (k * m)
    have hzp : zeroPairsRegion.plan.cost 0 = 5 := zeroPairsRegion_cost 0
    have hc1 : ∀ st : PostSumState, st.1.1 = M → postSumLoopRegion.plan.cost st ≤ 3 * M + 1 := by
      intro st hst
      change Countdown.charge postSumDone postSumStep (fun _ => 1) st.1.1 st ≤ 3 * M + 1
      rw [hst]
      exact countdown_charge_le_const_one postSumDone postSumStep M st
    have hc2 : ∀ st : PostMaxState, st.1.1 = m → postMaxLoopRegion.plan.cost st ≤ 3 * m + 1 := by
      intro st hst
      change Countdown.charge postMaxDone postMaxStep (fun _ => 1) st.1.1 st ≤ 3 * m + 1
      rw [hst]
      exact countdown_charge_le_const_one postMaxDone postMaxStep m st
    have hc3 : ∀ st : PostFillState, st.1.1 = M → postFillLoopRegion.plan.cost st ≤ 3 * M + 1 := by
      intro st hst
      change Countdown.charge postFillDone postFillStep (fun _ => 1) st.1.1 st ≤ 3 * M + 1
      rw [hst]
      exact countdown_charge_le_const_one postFillDone postFillStep M st
    have htab : ∀ x : List ℕ × ℕ, x.2 = k * m → postPairTabRegion.plan.cost x ≤ 6 * (k * m) + 4 := by
      intro x hx
      have h := ownedTabulate_action_cost postPairLen postPairEntry postPairKeepRegion.plan
        (fun _ => rfl) x
      change (OwnedTabulate.plan postPairEntry postPairKeepRegion.plan postPairLen).cost x ≤ _
      rw [h, postPairLen, hx]
    rw [hz1, hz2, hzp]
    have hcomb : ∀ a b c d : ℕ, a ≤ 3 * M + 1 → b ≤ 3 * m + 1 → c ≤ 3 * M + 1 →
        d ≤ 6 * (k * m) + 4 →
        1 + (1 + (6 * m + 5) + 1 + a + 1 + b + 1 + (6 * (k * m) + 5) + 1 + c + 1 + d + 1 + 5 + 1) ≤
          20 * (M + k * m + m) + 60 := by omega
    refine hcomb _ _ _ _ ?_ ?_ ?_ ?_
    · apply hc1; rfl
    · apply hc2; rfl
    · apply hc3; rfl
    · apply htab; rfl

/-! ### Exact Specification of `kMultiPost` on Valid Active High-Solver Outputs -/

private theorem postSum_inv (d : KMultiflowData) (hm : 1 ≤ d.m)
    (koi : List ℕ) (flows_y : List (ℕ × ℕ)) (rem t : ℕ) (S_arr : List ℕ)
    (hSlen : S_arr.length = d.m) :
    let fin := Countdown.run postSumDone postSumStep rem ((rem, t, d.m), (S_arr, koi, flows_y))
    fin.2.1.length = d.m ∧
    fin.2.2.1 = koi ∧
    fin.2.2.2 = flows_y ∧
    (∀ e : Fin d.m, fin.2.1.getD e.val 0 =
      S_arr.getD e.val 0 +
      ∑ j ∈ Finset.range rem,
        if koi.getD (t + j) 0 % d.m = e.val then
          (flows_y.getD (t + j) (0, 0)).1 - (flows_y.getD (t + j) (0, 0)).2
        else 0) := by
  induction rem generalizing t S_arr with
  | zero =>
    intro fin
    refine ⟨hSlen, rfl, rfl, fun e => by simp [fin, Countdown.run]⟩
  | succ rem ih =>
    intro fin
    have hstep : fin = Countdown.run postSumDone postSumStep rem
        ((rem, t + 1, d.m),
          (S_arr.set (koi.getD t 0 % d.m)
            (S_arr.getD (koi.getD t 0 % d.m) 0 +
              ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2)),
           koi, flows_y)) := by
      simp [fin, Countdown.run, postSumDone, postSumStep]
    rw [hstep]
    let v_new := S_arr.getD (koi.getD t 0 % d.m) 0 +
      ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2)
    have hlen' : (S_arr.set (koi.getD t 0 % d.m) v_new).length = d.m := by
      rw [List.length_set]; exact hSlen
    have hrec := ih (t + 1) (S_arr.set (koi.getD t 0 % d.m) v_new) hlen'
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun e => ?_⟩
    rw [hrec.2.2.2 e, Finset.sum_range_succ']
    have hlt_mod : koi.getD t 0 % d.m < S_arr.length := by rw [hSlen]; exact Nat.mod_lt _ hm
    have hset : (S_arr.set (koi.getD t 0 % d.m)
        (S_arr.getD (koi.getD t 0 % d.m) 0 +
          ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2))).getD e.val 0 =
        S_arr.getD e.val 0 +
        if koi.getD t 0 % d.m = e.val then
          (flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2
        else 0 := by
      have heLt : e.val < S_arr.length := by rw [hSlen]; exact e.isLt
      have heLt' : e.val < (S_arr.set (koi.getD t 0 % d.m)
          (S_arr.getD (koi.getD t 0 % d.m) 0 +
            ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2))).length := by
        rw [List.length_set]; exact heLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heLt', Option.getD_some,
        List.getElem_set]
      split_ifs with hEq
      · rw [hEq]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heLt, Option.getD_some,
          Nat.add_zero]
    rw [hset]
    have hshift : (∑ j ∈ Finset.range rem,
        if koi.getD (t + 1 + j) 0 % d.m = e.val then
          (flows_y.getD (t + 1 + j) (0, 0)).1 - (flows_y.getD (t + 1 + j) (0, 0)).2
        else 0) =
        ∑ j ∈ Finset.range rem,
          if koi.getD (t + (j + 1)) 0 % d.m = e.val then
            (flows_y.getD (t + (j + 1)) (0, 0)).1 - (flows_y.getD (t + (j + 1)) (0, 0)).2
          else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [show t + 1 + j = t + (j + 1) by omega]
    rw [hshift, Nat.add_zero]
    omega

private theorem postMax_inv (d : KMultiflowData) (hv : d.Valid)
    (S_arr : List ℕ) (rem e bestE bestS bestCap : ℕ)
    (he_sum : e + rem = d.m)
    (hbE_lt : bestE < d.m)
    (hbS_eq : bestS = S_arr.getD bestE 0)
    (hbC_eq : bestCap = d.cap ⟨bestE, hbE_lt⟩)
    (hprev : ∀ j < e, (hj : j < d.m) → S_arr.getD j 0 * bestCap ≤ bestS * d.cap ⟨j, hj⟩) :
    let raw := Formalgo.Code.encode (Value := ℕ) d.sections
    let fin := Countdown.run postMaxDone postMaxStep rem
      ((rem, e, bestE, bestS, bestCap), (S_arr, raw))
    ∃ (hbFin : fin.1.2.2.1 < d.m),
      fin.1.2.2.2.1 = S_arr.getD fin.1.2.2.1 0 ∧
      fin.1.2.2.2.2 = d.cap ⟨fin.1.2.2.1, hbFin⟩ ∧
      (∀ e' : Fin d.m, S_arr.getD e'.val 0 * fin.1.2.2.2.2 ≤ fin.1.2.2.2.1 * d.cap e') := by
  intro raw
  induction rem generalizing e bestE bestS bestCap with
  | zero =>
    intro fin
    have he_eq : e = d.m := by omega
    exact ⟨hbE_lt, hbS_eq, hbC_eq, fun e' => hprev e'.val (by omega) e'.isLt⟩
  | succ rem ih =>
    intro fin
    have he_lt : e < d.m := by omega
    let eFin : Fin d.m := ⟨e, he_lt⟩
    have hedg := kMultiEdge_getD d eFin
    change _ ∧ _ ∧ raw.getD (9 + 4 * e + 3) 0 = d.cap eFin at hedg
    have hstep : fin = Countdown.run postMaxDone postMaxStep rem
        (if bestS * d.cap eFin < S_arr.getD e 0 * bestCap then
          ((rem, e + 1, e, S_arr.getD e 0, d.cap eFin), (S_arr, raw))
        else
          ((rem, e + 1, bestE, bestS, bestCap), (S_arr, raw))) := by
      simp only [fin, Countdown.run, postMaxDone, ↓reduceIte, postMaxStep, Nat.add_sub_cancel,
        hedg.2.2]
    rw [hstep]
    by_cases hlt : bestS * d.cap eFin < S_arr.getD e 0 * bestCap
    · rw [if_pos hlt]
      refine ih (e + 1) e (S_arr.getD e 0) (d.cap eFin) (by omega) he_lt rfl rfl ?_
      intro j hj hj_m
      by_cases hje : j = e
      · subst hje; exact le_rfl
      · have h1 := hprev j (by omega) hj_m
        have hcap_pos : 0 < bestCap := by rw [hbC_eq]; exact hv.cap_pos ⟨bestE, hbE_lt⟩
        have hmul : S_arr.getD j 0 * d.cap eFin * bestCap ≤
            S_arr.getD e 0 * d.cap ⟨j, hj_m⟩ * bestCap := by
          calc S_arr.getD j 0 * d.cap eFin * bestCap
              = (S_arr.getD j 0 * bestCap) * d.cap eFin := by ring
            _ ≤ (bestS * d.cap ⟨j, hj_m⟩) * d.cap eFin := Nat.mul_le_mul_right _ h1
            _ = (bestS * d.cap eFin) * d.cap ⟨j, hj_m⟩ := by ring
            _ ≤ (S_arr.getD e 0 * bestCap) * d.cap ⟨j, hj_m⟩ := Nat.mul_le_mul_right _ hlt.le
            _ = S_arr.getD e 0 * d.cap ⟨j, hj_m⟩ * bestCap := by ring
        exact Nat.le_of_mul_le_mul_right hmul hcap_pos
    · rw [if_neg hlt]
      refine ih (e + 1) bestE bestS bestCap (by omega) hbE_lt hbS_eq hbC_eq ?_
      intro j hj hj_m
      by_cases hje : j = e
      · have hEqF : (⟨j, hj_m⟩ : Fin d.m) = eFin := Fin.ext hje
        rw [hEqF, hje]; omega
      · exact hprev j (by omega) hj_m

private theorem postFill_inv (d : KMultiflowData) (prep : MultiPrepResult)
    (hspec : MultiPrepSpec d prep) (flows_y : List (ℕ × ℕ)) (bestCap : ℕ)
    (rem t : ℕ) (outNums : List ℕ)
    (hsum : t + rem = prep.1.2.1)
    (hlen : outNums.length = d.k * d.m)
    (hprev : ∀ orig < d.k * d.m,
      (∀ j < t, prep.2.2.2.2.2.1.getD j 0 = orig →
        outNums.getD orig 0 =
          ((flows_y.getD j (0, 0)).1 - (flows_y.getD j (0, 0)).2) * bestCap) ∧
      ((∀ j < t, prep.2.2.2.2.2.1.getD j 0 ≠ orig) → outNums.getD orig 0 = 0)) :
    let koi := prep.2.2.2.2.2.1
    let fin := Countdown.run postFillDone postFillStep rem
      ((rem, t, bestCap), (outNums, koi, flows_y))
    fin.2.1.length = d.k * d.m ∧
    (∀ orig < d.k * d.m,
      (∀ j < prep.1.2.1, koi.getD j 0 = orig →
        fin.2.1.getD orig 0 =
          ((flows_y.getD j (0, 0)).1 - (flows_y.getD j (0, 0)).2) * bestCap) ∧
      ((∀ j < prep.1.2.1, koi.getD j 0 ≠ orig) → fin.2.1.getD orig 0 = 0)) := by
  intro koi
  induction rem generalizing t outNums with
  | zero =>
    intro fin
    have ht_eq : t = prep.1.2.1 := by omega
    subst ht_eq
    exact ⟨hlen, hprev⟩
  | succ rem ih =>
    intro fin
    have ht_lt : t < prep.1.2.1 := by omega
    have hstep : fin = Countdown.run postFillDone postFillStep rem
        ((rem, t + 1, bestCap),
          (outNums.set (koi.getD t 0)
            (((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2) * bestCap),
           koi, flows_y)) := by
      simp [fin, Countdown.run, postFillDone, postFillStep]
    rw [hstep]
    let v_new := ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2) * bestCap
    have hlen' : (outNums.set (koi.getD t 0) v_new).length = d.k * d.m := by
      rw [List.length_set]; exact hlen
    refine ih (t + 1) (outNums.set (koi.getD t 0) v_new) (by omega) hlen' ?_
    intro orig horig
    have horig_len : orig < outNums.length := by rw [hlen]; exact horig
    have hset : (outNums.set (koi.getD t 0)
        (((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2) * bestCap)).getD orig 0 =
        if koi.getD t 0 = orig then
          ((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2) * bestCap
        else outNums.getD orig 0 := by
      have horig_len' : orig < (outNums.set (koi.getD t 0)
          (((flows_y.getD t (0, 0)).1 - (flows_y.getD t (0, 0)).2) * bestCap)).length := by
        rw [List.length_set]; exact horig_len
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem horig_len', Option.getD_some,
        List.getElem_set]
      split_ifs
      · rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem horig_len, Option.getD_some]
    rw [hset]
    constructor
    · intro j hj hkoi_j
      by_cases hjt : j = t
      · subst hjt; rw [if_pos hkoi_j]
      · have hne : koi.getD t 0 ≠ orig := by
          intro hEq
          have hkeq : koi.getD t 0 = koi.getD j 0 := hEq.trans hkoi_j.symm
          rcases Nat.lt_or_gt_of_ne (Ne.symm hjt) with hlt | hgt
          · exact absurd hkeq (ne_of_lt (hspec.koi_strict t j hlt (by omega)))
          · exact absurd hkeq.symm (ne_of_lt (hspec.koi_strict j t hgt ht_lt))
        rw [if_neg hne]
        exact (hprev orig horig).1 j (by omega) hkoi_j
    · intro hnone
      rw [if_neg (hnone t (by omega))]
      exact (hprev orig horig).2 (fun j hj => hnone j (by omega))

/-- Exact specification of `kMultiPost`: on any valid active `KMultiflowInput` `x` and any
high-solver output `y` accepted by `kMultiToHigh x hspec hA hm` with `y.1 = 1`, `kMultiPost`
produces an output accepted by `KMultiflowInput.accepts x`. -/
theorem kMultiPost_accepts_output (x : KMultiflowInput)
    (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
    (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
    (hm : 1 ≤ x.1.m)
    (y : Output) (hy_flag : y.1 = 1)
    (hy : HighInput.accepts (kMultiToHigh x hspec hA hm) y) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    KMultiflowInput.accepts x (kMultiPost (y, (prepAllComms raw, raw))) := by
  rcases x with ⟨d, hv⟩
  dsimp only at hspec hA hm hy ⊢
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  set prep := prepAllComms raw
  set h := kMultiHighData d hv prep hspec hA hm
  have hhdr := kMultiHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧
    raw.getD 6 0 = d.U ∧ raw.getD 7 0 = d.eps at hhdr
  have hcap0 : raw.getD 12 0 = d.cap ⟨0, hm⟩ := by
    have hedg := kMultiEdge_getD d ⟨0, hm⟩
    exact hedg.2.2
  have hy' := hy
  obtain ⟨hden_y, _hlen_y, hfy_feas, _hfy_opt⟩ := hy
  have hden_pos : (0 : ℝ) < (y.2.1 : ℝ) := by exact_mod_cast hden_y
  -- Nonnegativity of `y` on kept edges implies `p.2 ≤ p.1` and exact `ℕ` subtraction matches `Output.flow`
  have hnum_eq : ∀ t : Fin prep.1.2.1,
      let p := y.2.2.1.getD t.val (0, 0)
      (((p.1 - p.2 : ℕ) : ℝ)) / (y.2.1 : ℝ) =
        Output.flow (m := (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m) y
          ⟨t.val, by dsimp only [kMultiToHigh, kMultiHighData, prep, raw]; omega⟩ := by
    intro t
    have hlow := (hfy_feas.1 ⟨t.val, by dsimp only [kMultiToHigh, kMultiHighData, prep, raw]; omega⟩).1
    have h0 : (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.toNetData.val
        ((kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.lower
          ⟨t.val, by dsimp only [kMultiToHigh, kMultiHighData, prep, raw]; omega⟩) = 0 := by
      unfold NetData.val; dsimp only [kMultiToHigh, kMultiHighData]; simp
    rw [h0] at hlow
    unfold Output.flow readNumber at hlow ⊢
    dsimp only at hlow ⊢
    have hdiff_nn : (0 : ℝ) ≤ (y.2.2.1.getD t.val (0, 0)).1 - (y.2.2.1.getD t.val (0, 0)).2 := by
      by_contra hlt; push Not at hlt
      have : ((y.2.2.1.getD t.val (0, 0)).1 - (y.2.2.1.getD t.val (0, 0)).2 : ℝ) / (y.2.1 : ℝ) < 0 :=
        div_neg_of_neg_of_pos hlt hden_pos
      linarith
    have hle_nat : (y.2.2.1.getD t.val (0, 0)).2 ≤ (y.2.2.1.getD t.val (0, 0)).1 := by
      have : ((y.2.2.1.getD t.val (0, 0)).2 : ℝ) ≤ ((y.2.2.1.getD t.val (0, 0)).1 : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hle_nat]
  -- Unfold `kMultiPost`
  set s1 := Countdown.output postSumRem postSumDone postSumStep
    ((prep.1.2.1, 0, d.m), (List.replicate d.m 0, prep.2.2.2.2.2.1, y.2.2.1))
  set S_arr := s1.2.1
  set s2 := Countdown.output postMaxRem postMaxDone postMaxStep
    ((d.m, 0, 0, S_arr.getD 0 0, d.cap ⟨0, hm⟩), (S_arr, raw))
  set bestS := s2.1.2.2.2.1
  set bestCap := s2.1.2.2.2.2
  set s3 := Countdown.output postFillRem postFillDone postFillStep
    ((prep.1.2.1, 0, bestCap), (List.replicate (d.k * d.m) 0, s1.2.2.1, s1.2.2.2))
  set outNums := s3.2.1
  set outFlows := (List.range (d.k * d.m)).map (postPairEntry (outNums, d.k * d.m))
  have hpost_eq : kMultiPost (y, (prep, raw)) = (1, bestS * d.U, outFlows, []) := by
    unfold kMultiPost
    dsimp only
    rw [if_neg (by omega), hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hcap0]
  change KMultiflowInput.accepts ⟨d, hv⟩ (kMultiPost (y, (prep, raw)))
  rw [hpost_eq]
  -- Pass 1 invariants
  have hs1 := postSum_inv d hm prep.2.2.2.2.2.1 y.2.2.1 prep.1.2.1 0 (List.replicate d.m 0)
    (List.length_replicate)
  -- Pass 2 invariants
  have hs2 := postMax_inv d hv S_arr d.m 0 0 (S_arr.getD 0 0) (d.cap ⟨0, hm⟩)
    (by omega) hm rfl rfl (fun j hj _ => by omega)
  obtain ⟨hbFin, hbS_eq, hbC_eq, hbMax⟩ := hs2
  let eStar : Fin d.m := ⟨s2.1.2.2.1, hbFin⟩
  change bestS = S_arr.getD eStar.val 0 at hbS_eq
  change bestCap = d.cap eStar at hbC_eq
  change ∀ e' : Fin d.m, S_arr.getD e'.val 0 * bestCap ≤ bestS * d.cap e' at hbMax
  let S_edge : Fin d.m → ℕ := fun e => S_arr.getD e.val 0
  have hS_edge : ∀ e : Fin d.m,
      (S_edge e : ℝ) / (y.2.1 : ℝ) =
        ∑ i : Fin d.k, kMultiExtractFlow d prep
          (Output.flow (m := (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m) y) i e := by
    intro e
    have heS := hs1.2.2.2 e
    have hrep0 : (List.replicate d.m 0).getD e.val 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact e.isLt),
        List.getElem_replicate]
    rw [hrep0, Nat.zero_add] at heS
    change (S_arr.getD e.val 0 : ℝ) / (y.2.1 : ℝ) = _
    dsimp only [S_arr, s1, Countdown.output, postSumRem]
    rw [heS]
    simp only [Nat.zero_add]
    rw [Nat.cast_sum, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    unfold kMultiExtractFlow
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    set orig := prep.2.2.2.2.2.1.getD t.val 0
    have horig : orig < d.k * d.m := hspec.koi_lt t.val t.isLt
    let i0 : Fin d.k := ⟨orig / d.m, kMulti_div_lt hm horig⟩
    by_cases hmod : orig % d.m = e.val
    · rw [if_pos hmod]
      have hflat : orig = i0.val * d.m + e.val := by
        dsimp only [i0]; rw [← hmod, Nat.mul_comm]; exact (Nat.div_add_mod orig d.m).symm
      symm
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hflat]; exact (hnum_eq t).symm
      · intro i _ hne
        rw [if_neg]; intro hEq
        have hq : orig / d.m = i.val := by
          rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_div hm, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
        exact hne (Fin.ext hq.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hmod, Nat.cast_zero, zero_div]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; intro hEq
      have hr : orig % d.m = e.val := by
        rw [hEq, Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
      exact hmod hr
  -- Pass 3 invariants
  have hs3 : outNums.length = d.k * d.m ∧
      (∀ orig < d.k * d.m,
        (∀ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 = orig →
          outNums.getD orig 0 =
            ((y.2.2.1.getD j (0, 0)).1 - (y.2.2.1.getD j (0, 0)).2) * bestCap) ∧
        ((∀ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 ≠ orig) → outNums.getD orig 0 = 0)) := by
    have hbase := postFill_inv d prep hspec y.2.2.1 bestCap prep.1.2.1 0
      (List.replicate (d.k * d.m) 0) (by omega) (List.length_replicate)
      (fun orig horig => ⟨fun _ hj _ => by omega, fun _ => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact horig),
          List.getElem_replicate]⟩)
    dsimp only [outNums, s3, s1, Countdown.output, postFillRem, postSumRem]
    rw [hs1.2.1, hs1.2.2.1]
    exact hbase
  -- Apply `kMultiPost_accepts`!
  refine kMultiPost_accepts ⟨d, hv⟩ hspec hA hm y hy' eStar S_edge hS_edge
    (fun e => by dsimp only [S_edge]; rw [← hbS_eq, ← hbC_eq]; exact hbMax e)
    (1, bestS * d.U, outFlows, [])
    (by change bestS * d.U = S_edge eStar * d.U; rw [hbS_eq])
    (by simp [outFlows])
    (fun i e => ?_)
  have hflat_lt : i.val * d.m + e.val < d.k * d.m := kMulti_flat_lt i.isLt e.isLt
  have hcomm_read : Output.commFlow (k := d.k) (m := d.m) (1, bestS * d.U, outFlows, []) i e =
      (outNums.getD (i.val * d.m + e.val) 0 : ℝ) / ((S_edge eStar : ℝ) * (d.U : ℝ)) := by
    unfold Output.commFlow readNumber
    dsimp only [outFlows]
    rw [List.getD_eq_getElem _ _ (by simp [hflat_lt]), List.getElem_map, List.getElem_range]
    dsimp only [postPairEntry]
    rw [Nat.cast_zero, sub_zero, hbS_eq]
    push_cast; rfl
  rw [hcomm_read]
  by_cases hex : ∃ j < prep.1.2.1, prep.2.2.2.2.2.1.getD j 0 = i.val * d.m + e.val
  · obtain ⟨j, hj, hkoi_j⟩ := hex
    rw [(hs3.2 (i.val * d.m + e.val) hflat_lt).1 j hj hkoi_j]
    have hfl_at : kMultiExtractFlow d prep
        (Output.flow (m := (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m) y) i e =
        Output.flow (m := (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m) y
          ⟨j, by
            have hm_eq : (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m = prep.1.2.1 + 2 * prep.1.1 := rfl
            omega⟩ := by
      unfold kMultiExtractFlow
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin prep.1.2.1)]
      · rw [if_pos hkoi_j]; rfl
      · intro t _ hne
        rw [if_neg]; intro hEq
        have hkeq : prep.2.2.2.2.2.1.getD t.val 0 = prep.2.2.2.2.2.1.getD j 0 :=
          hEq.trans hkoi_j.symm
        have hteq : t.val = j := by
          by_contra hne'
          rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
          · exact absurd hkeq (ne_of_lt (hspec.koi_strict t.val j hlt hj))
          · exact absurd hkeq.symm (ne_of_lt (hspec.koi_strict j t.val hgt t.isLt))
        exact hne (Fin.ext hteq)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hfl_at, ← hnum_eq ⟨j, hj⟩, hbC_eq]
    push_cast
    field_simp [ne_of_gt hden_pos]
  · push Not at hex
    rw [(hs3.2 (i.val * d.m + e.val) hflat_lt).2 hex]
    have hfl0 : kMultiExtractFlow d prep
        (Output.flow (m := (kMultiToHigh ⟨d, hv⟩ hspec hA hm).1.m) y) i e = 0 := by
      unfold kMultiExtractFlow
      exact Finset.sum_eq_zero fun t _ => by rw [if_neg (hex t.val t.isLt)]
    rw [hfl0]; simp

/-! ## 3. Full `T-k-multiflow` theorem (`tKMultiflow`) -/

private abbrev KMultiBranchIn := (MultiPrepResult × List ℕ) × List ℕ
private def kMultiTrivTest (z : KMultiBranchIn) : Prop :=
  z.1.1.1.1 = 0 ∨ z.1.2.getD 4 0 = 0
private instance : DecidablePred kMultiTrivTest :=
  fun z => inferInstanceAs (Decidable (z.1.1.1.1 = 0 ∨ z.1.2.getD 4 0 = 0))
private noncomputable def kMultiTrivProbe : CheckedProbe kMultiTrivTest :=
  compile_checked_probe(kMultiTrivTest)

private def kMultiTriv0 (z : KMultiBranchIn) : ℕ × KMultiBranchIn :=
  (z.1.2.getD 5 0 * z.1.2.getD 4 0, z)
private def kMultiTriv1 (z : List (ℕ × ℕ) × KMultiBranchIn) :
    ℕ × (List (ℕ × ℕ) × KMultiBranchIn) := (0, z)
private def kMultiTriv2 (z : List (ℕ × ℕ) × (List (ℕ × ℕ) × KMultiBranchIn)) : Output :=
  (1, 1, z.2.1, z.1)

private def kMultiAssocIn (z : (List ℕ × (MultiPrepResult × List ℕ)) × List ℕ) :
    (List ℕ × List ℕ) × (MultiPrepResult × List ℕ) :=
  ((z.1.1, z.2), z.1.2)

/-- **T-k-multiflow:** `(1 - ε)`-approximate maximum `k`-multiflow in
`Õ(k · (n + m) / ε)` word-RAM time. -/
theorem tKMultiflow (a : ℕ) : TKMultiflow a := by
  obtain ⟨highRun, R_high, C_tapeH, d_tapeH, C_costH, d_costH, _C_metH, _d_metH, hHigh⟩ :=
    highSolverRegion a
  let run : List ℕ × List ℕ → Output := fun inp =>
    let prep := prepAllComms inp.1
    if prep.1.1 = 0 ∨ inp.1.getD 4 0 = 0 then
      (1, 1, List.replicate (inp.1.getD 5 0 * inp.1.getD 4 0) (0, 0), [])
    else
      kMultiPost (highRun (kMultiEmitHigh prep inp.1, inp.2), (prep, inp.1))
  let R_triv : VerifiedRegion (fun z : KMultiBranchIn =>
      ((1, 1, List.replicate (z.1.2.getD 5 0 * z.1.2.getD 4 0) (0, 0), []) : Output)) :=
    ((verified_action(kMultiTriv0))
      |>.thenDo (zeroPairsRegion.first KMultiBranchIn)
      |>.thenDo (verified_action(kMultiTriv1))
      |>.thenDo (zeroPairsRegion.first (List (ℕ × ℕ) × KMultiBranchIn))
      |>.thenDo (verified_action(kMultiTriv2))).congr (fun _ => rfl)
  let R_act : VerifiedRegion (fun z : KMultiBranchIn =>
      kMultiPost (highRun (kMultiEmitHigh z.1.1 z.1.2, z.2), z.1)) :=
    ((kMultiEmitHighKeepRegion.first (List ℕ))
      |>.thenDo (verified_action(kMultiAssocIn))
      |>.thenDo (R_high.first (MultiPrepResult × List ℕ))
      |>.thenDo kMultiPostRegion).congr (fun _ => rfl)
  let R_reg : VerifiedRegion run :=
    ((prepAllCommsKeepRegion.first (List ℕ))
      |>.thenDo (VerifiedRegion.branch kMultiTrivTest kMultiTrivProbe R_triv R_act)).congr
      (fun inp => by
        change (if (prepAllComms inp.1).1.1 = 0 ∨ inp.1.getD 4 0 = 0 then _ else _) = run inp
        rfl)
  -- Scale ratio `logScale h ≤ C_log * logScale x` where `C_log = 77` (`64 + 2*5 + 3`)
  let C_log : ℕ := 77
  have hlog_ratio : ∀ (x : KMultiflowInput)
      (hspec : MultiPrepSpec x.1 (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)))
      (hA : 1 ≤ (prepAllComms (Formalgo.Code.encode (Value := ℕ) x.1.sections)).1.1)
      (hm : 1 ≤ x.1.m),
      logScale (kMultiToHigh x hspec hA hm) ≤ C_log * logScale x := fun x hspec hA hm => by
    unfold logScale
    exact clog_le_mul_of_poly (kMulti_R_two x) (kMultiToHigh_R_poly x hspec hA hm)
  let C_tape : ℕ := 8 * C_tapeH * C_log ^ d_tapeH + 1
  let d_tape : ℕ := d_tapeH
  let C_cost : ℕ := 8 * C_costH * C_log ^ d_costH + 2000
  let d_cost : ℕ := max d_costH 1
  refine solvesNearLinear_of_region R_reg C_tape d_tape C_cost d_cost 20 2 5
    kMulti_size_pos kMulti_R_two kMulti_size_le_R
    (fun x => by
      have h1 := kMulti_encode_len_bound x
      rw [pow_zero, Nat.mul_one] at h1
      have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ hlog1)))
    kMulti_encode_metric_bound
    ?_ ?_ ?_ ?_
  · -- Soundness
    intro x xs hfl
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hprep := prepAllComms_spec x.1 x.2
    have hhdr := kMultiHeader_getD x.1
    change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
      raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
    dsimp only [run] at hfl ⊢
    split_ifs with htriv
    · rw [hhdr.2.1, hhdr.2.2.1]
      rw [hhdr.2.1] at htriv
      exact kMulti_trivial_accepts x hprep htriv
    · rw [if_neg htriv] at hfl
      rw [hhdr.2.1] at htriv
      have hA : 1 ≤ (prepAllComms raw).1.1 := by omega
      have hm : 1 ≤ x.1.m := by omega
      have hy_flag : (highRun (kMultiEmitHigh (prepAllComms raw) raw, xs)).1 = 1 := by
        rw [kMultiPost_flag] at hfl
        split_ifs at hfl with h1
        exact h1
      have hy_acc : HighInput.accepts (kMultiToHigh x hprep hA hm)
          (highRun (kMultiEmitHigh (prepAllComms raw) raw, xs)) := by
        rw [kMultiEmitHigh_eq x hprep hA hm] at hy_flag ⊢
        exact (hHigh (kMultiToHigh x hprep hA hm)).1 xs hy_flag
      exact kMultiPost_accepts_output x hprep hA hm _ hy_flag hy_acc
  · -- Binary flag
    intro x xs
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    dsimp only [run]
    split_ifs with htriv
    · right; rfl
    · rw [kMultiPost_flag]
      split_ifs
      · right; rfl
      · left; rfl
  · -- Cost
    intro x xs
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hprep := prepAllComms_spec x.1 x.2
    have hhdr := kMultiHeader_getD x.1
    change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
      raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
    have hdims := kMulti_dims_le_size x
    have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
    have hlog_ge1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    have hcost_prep := prepAllCommsKeepRegion_cost raw
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at hcost_prep
    dsimp only [R_reg, R_triv, R_act, VerifiedRegion.congr, VerifiedRegion.first, VerifiedRegion.branch,
      VerifiedRegion.thenDo, VerifiedRegion.action, Algorithm.congr, Algorithm.first,
      Algorithm.branchMetered, Algorithm.thenDo, Algorithm.act, kMultiTrivTest,
      prepAllCommsKeep, kMultiTriv0, kMultiTriv1, kMultiTriv2, kMultiAssocIn, kMultiEmitHighKeep]
    split_ifs with htriv
    · rw [hhdr.2.1, hhdr.2.2.1, zeroPairsRegion_cost, zeroPairsRegion_cost]
      have h1 : prepAllCommsKeepRegion.plan.cost raw +
          (1 + (1 + (6 * (x.1.k * x.1.m) + 5) + 1 + (6 * 0 + 5) + 1)) ≤
          2000 * (PublicInput.size x + xs.length + 1) := by omega
      calc _ ≤ 2000 * (PublicInput.size x + xs.length + 1) := h1
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) :=
            Nat.mul_le_mul_right _ (by dsimp only [C_cost]; omega)
        _ ≤ C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
            Nat.le_mul_of_pos_right _ hlog_ge1
    · rw [hhdr.2.1] at htriv
      have hA : 1 ≤ (prepAllComms raw).1.1 := by omega
      have hm : 1 ≤ x.1.m := by omega
      set h := kMultiToHigh x hprep hA hm
      have hemit_c := kMultiEmitHighKeepRegion_cost (prepAllComms raw, raw)
      dsimp only at hemit_c
      rw [hhdr.1, hhdr.2.1, hhdr.2.2.1] at hemit_c
      have hpost_c := kMultiPostRegion_cost
        (highRun (kMultiEmitHigh (prepAllComms raw) raw, xs), (prepAllComms raw, raw))
      dsimp only at hpost_c
      rw [hhdr.2.1, hhdr.2.2.1] at hpost_c
      have hlogm : Nat.log2 (x.1.m + 2) ≤ x.1.m + 2 := Nat.log2_le_self _
      have hM_le : (prepAllComms raw).1.2.1 ≤ x.1.k * x.1.m := hprep.mKeep_le
      have hA_le : (prepAllComms raw).1.1 ≤ x.1.k := hprep.aCnt_le
      have hK_le : (prepAllComms raw).1.2.2 ≤ x.1.m := hprep.kAct_le
      have hlen_le : kMultiHighLen x.1.n x.1.k (prepAllComms raw).1.1
          (prepAllComms raw).1.2.1 (prepAllComms raw).1.2.2 ≤
          60 * (PublicInput.size x + 1) := by
        unfold kMultiHighLen; dsimp only; omega
      have hhigh_c := (hHigh h).2.2.1 xs
      rw [kMultiEmitHigh_eq x hprep hA hm]
      have hsz_h : PublicInput.size h ≤ 8 * PublicInput.size x :=
        kMultiToHigh_size_le x hprep hA hm
      have hlog_h : logScale h ≤ C_log * logScale x := hlog_ratio x hprep hA hm
      have hhigh_scaled :
          R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs) ≤
          (8 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost := by
        have hsum : PublicInput.size h + xs.length + 1 ≤
            8 * (PublicInput.size x + xs.length + 1) := by omega
        have hlp : (logScale h) ^ d_costH ≤ C_log ^ d_costH * (logScale x) ^ d_cost := by
          calc (logScale h) ^ d_costH
              ≤ (C_log * logScale x) ^ d_costH := Nat.pow_le_pow_left hlog_h _
            _ = C_log ^ d_costH * (logScale x) ^ d_costH := mul_pow _ _ _
            _ ≤ C_log ^ d_costH * (logScale x) ^ d_cost :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _))
        calc R_high.plan.cost _
            ≤ C_costH * (PublicInput.size h + xs.length + 1) * (logScale h) ^ d_costH := hhigh_c
          _ ≤ C_costH * (8 * (PublicInput.size x + xs.length + 1)) *
                (C_log ^ d_costH * (logScale x) ^ d_cost) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum) hlp
          _ = (8 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
                (logScale x) ^ d_cost := by ring
      have hpre_le : prepAllCommsKeepRegion.plan.cost raw +
          (1 + (kMultiEmitHighKeepRegion.plan.cost (prepAllComms raw, raw) + 1 +
            kMultiPostRegion.plan.cost
              (highRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs),
                (prepAllComms raw, raw)))) ≤
          2000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        rw [← kMultiEmitHigh_eq x hprep hA hm]
        have h0 : prepAllCommsKeepRegion.plan.cost raw +
            (1 + (kMultiEmitHighKeepRegion.plan.cost (prepAllComms raw, raw) + 1 +
              kMultiPostRegion.plan.cost
                (highRun (kMultiEmitHigh (prepAllComms raw) raw, xs),
                  (prepAllComms raw, raw)))) ≤
            2000 * (PublicInput.size x + xs.length + 1) := by omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlog_ge1)
      have hdist : C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
          (8 * C_costH * C_log ^ d_costH) * (PublicInput.size x + xs.length + 1) *
            (logScale x) ^ d_cost +
          2000 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        dsimp only [C_cost]; ring
      change prepAllCommsKeepRegion.plan.cost raw +
        (1 + (kMultiEmitHighKeepRegion.plan.cost (prepAllComms raw, raw) + 1 +
          R_high.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs) +
          kMultiPostRegion.plan.cost
            (highRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode h), xs),
              (prepAllComms raw, raw)))) ≤ _
      omega
  · -- Risk
    intro x N hN
    set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    have hprep := prepAllComms_spec x.1 x.2
    have hhdr := kMultiHeader_getD x.1
    change raw.getD 3 0 = x.1.n ∧ raw.getD 4 0 = x.1.m ∧ raw.getD 5 0 = x.1.k ∧
      raw.getD 6 0 = x.1.U ∧ raw.getD 7 0 = x.1.eps at hhdr
    by_cases htriv : (prepAllComms raw).1.1 = 0 ∨ raw.getD 4 0 = 0
    · refine ⟨fun _ => False, ?_, fun bs _ _ => ?_⟩
      · have htf : tapeFraction N (fun _ => False) = 0 := by
          unfold tapeFraction; simp
        rw [htf]; simp only [Rat.cast_zero]; positivity
      · dsimp only [run]; rw [if_pos htriv]
    · have htriv' := htriv
      rw [hhdr.2.1] at htriv'
      have hA : 1 ≤ (prepAllComms raw).1.1 := by omega
      have hm : 1 ≤ x.1.m := by omega
      set h := kMultiToHigh x hprep hA hm
      have hneed : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤ N := by
        have hsz_h := kMultiToHigh_size_le x hprep hA hm
        have hlog_h := hlog_ratio x hprep hA hm
        have h1 : C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH ≤
            (8 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
          calc C_tapeH * PublicInput.size h * (logScale h) ^ d_tapeH
              ≤ C_tapeH * (8 * PublicInput.size x) * (C_log * logScale x) ^ d_tapeH :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_h) (Nat.pow_le_pow_left hlog_h _)
            _ = C_tapeH * (8 * PublicInput.size x) * (C_log ^ d_tapeH * (logScale x) ^ d_tapeH) := by
                rw [mul_pow]
            _ = (8 * C_tapeH * C_log ^ d_tapeH) * PublicInput.size x * (logScale x) ^ d_tape := by
                dsimp only [d_tape]; ring
        refine h1.trans (le_trans ?_ hN)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tape]; omega))
      obtain ⟨bad, hbad_frac, hbad_ok⟩ := (hHigh h).2.2.2.2 N hneed
      refine ⟨bad, ?_, fun bs hbs hnb => ?_⟩
      · refine hbad_frac.trans ?_
        have hRpos : (0 : ℝ) < (PublicInput.R x : ℝ) ^ a := by
          have : (0 : ℝ) < (PublicInput.R x : ℝ) := by
            exact_mod_cast (by have := kMulti_R_two x; omega : 0 < PublicInput.R x)
          positivity
        have hRle : (PublicInput.R x : ℝ) ^ a ≤ (PublicInput.R h : ℝ) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast kMultiToHigh_R_ge x hprep hA hm) a
        exact one_div_le_one_div_of_le hRpos hRle
      · dsimp only [run]
        rw [if_neg htriv, kMultiPost_flag, kMultiEmitHigh_eq x hprep hA hm]
        rw [hbad_ok bs hbs hnb, if_pos rfl]

end BlockFlow.Word.Applications.Multi
