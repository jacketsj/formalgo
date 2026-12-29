import BlockFlow.Word.BlockStep.Region.Gather.Passes
import MachineKit.VerifiedCountdown
import MachineKit.MobileOutput
import MachineKit.RowChanges

/-! # Assembled gather region via countdown loops

Composes the compiled passes from `Passes.lean` into the two indexed loops
(`colsLoopRegion` and `membersLoopRegion`) and the complete store-free
`gatherRegion : VerifiedRegion (fun x : In => (x, x.packet))`. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode reduce reduceWork)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word.BlockStep

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## `SizeOK` helpers for flat records and packed row arrays -/

private theorem sizeOK_nat_zero {m : ℕ} (hm : 0 < m) : SizeOK m (0 : ℕ) :=
  SizeOK.nat_iff.mpr hm

private theorem sizeOK_parts_zero {m : ℕ} (hm : 0 < m) : SizeOK m ((0, 0) : Parts) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_nat_zero hm, sizeOK_nat_zero hm⟩

private theorem sizeOK_ratio_zero {m : ℕ} (hm : 0 < m) : SizeOK m (default : Ratio) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_parts_zero hm, sizeOK_nat_zero hm⟩

private theorem sizeOK_row_zero {m : ℕ} (hm : 0 < m) : SizeOK m (default : Incident.Row) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_nat_zero hm,
    SizeOK.pair_iff.mpr ⟨sizeOK_nat_zero hm, sizeOK_parts_zero hm⟩⟩

private theorem sizeOK_ctxMember_zero {m : ℕ} (hm : 0 < m) : SizeOK m (default : CtxMember) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_nat_zero hm,
    SizeOK.pair_iff.mpr ⟨sizeOK_ratio_zero hm,
      SizeOK.pair_iff.mpr ⟨sizeOK_ratio_zero hm,
        SizeOK.pair_iff.mpr ⟨sizeOK_ratio_zero hm, sizeOK_ratio_zero hm⟩⟩⟩⟩

private theorem sizeOK_priceCol_zero {m : ℕ} (hm : 0 < m) :
    SizeOK m (default : Storage.Column) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_parts_zero hm, sizeOK_nat_zero hm⟩

private theorem sizeOK_colState_zero {m : ℕ} (hm : 0 < m) :
    SizeOK m (default : Parts × Parts × ℕ) :=
  SizeOK.pair_iff.mpr ⟨sizeOK_parts_zero hm,
    SizeOK.pair_iff.mpr ⟨sizeOK_parts_zero hm, sizeOK_nat_zero hm⟩⟩

private theorem sizeOK_nz {m : ℕ} (hm : 0 < m) (n : ℕ) {p : Parts} (hp : SizeOK m p) :
    SizeOK m (nz n p) := by
  obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hp
  replace h1 := SizeOK.nat_iff.mp h1
  replace h2 := SizeOK.nat_iff.mp h2
  unfold nz
  by_cases h : n = 0
  · simp only [h, if_true]
    exact sizeOK_parts_zero hm
  · simp only [h, if_false]
    exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr h1, SizeOK.nat_iff.mpr h2⟩

private theorem sizeOK_nzn {m : ℕ} (hm : 0 < m) (n : ℕ) {a : ℕ} (ha : SizeOK m a) :
    SizeOK m (nzn n a) := by
  unfold nzn
  by_cases h : n = 0
  · simp only [h, if_true]
    exact sizeOK_nat_zero hm
  · simp only [h, if_false]
    exact ha

private theorem sizeOK_read {R : Type} [Inhabited R] [Layout R] [Layout (List R)]
    [Layout.RowForm R] {m : ℕ} {xs : List R} (hxs : SizeOK m xs) (hdef : SizeOK m (default : R))
    (i : ℕ) : SizeOK m (Storage.read xs i) :=
  SizeOK.rowGet hxs hdef

private theorem sizeOK_wk_pos {m : ℕ} {w : Wk} (hw : SizeOK m w) : 0 < m := by
  have h0 := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hw).1).1
  omega

private theorem sizeOK_wk_env {m : ℕ} {w : Wk} (hw : SizeOK m w) :
    w.1.n < m ∧ w.1.m < m ∧ w.1.fuel < m ∧ w.1.len < m ∧ w.1.mStart < m ∧
      w.1.ncols < m ∧ w.1.hStart < m ∧ w.1.nends < m ∧ w.1.nrows < m ∧ w.1.rStart < m := by
  obtain ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩, x⟩ := w
  have he := (SizeOK.pair_iff.mp hw).1
  simp only [SizeOK.pair_iff, SizeOK.nat_iff] at he
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2⟩

private theorem sizeOK_wk_arrays {m : ℕ} {w : Wk} (hw : SizeOK m w) :
    SizeOK m w.2.1.2.2.2 ∧ SizeOK m w.2.state.1.1 ∧ SizeOK m w.2.state.1.2.1 ∧
      SizeOK m w.2.prices.2.1 ∧ SizeOK m w.2.prices.2.2 ∧
      SizeOK m w.2.headers.2 ∧ SizeOK m w.2.rows.2 := by
  have hin := (SizeOK.pair_iff.mp hw).2
  have hbd := (SizeOK.pair_iff.mp hin).1
  have hsel := (SizeOK.pair_iff.mp hin).2
  have hmem := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hbd).2).2).2
  have hmut := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hsel).1).2).2
  have hmut1 := (SizeOK.pair_iff.mp hmut).1
  have hstat := (SizeOK.pair_iff.mp hsel).2
  have hpt := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hstat).2).1
  have hbt := (SizeOK.pair_iff.mp hstat).1
  have hbt2 := (SizeOK.pair_iff.mp hbt).2
  exact ⟨hmem, (SizeOK.pair_iff.mp hmut1).1,
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hmut1).2).1,
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hpt).2).1,
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hpt).2).2,
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hbt2).1).2,
    (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hbt2).2).2).2⟩

private theorem sizeOK_qOf {m : ℕ} {y : ColIn} (hw : SizeOK m y.1) : SizeOK m (qOf y) := by
  have hm := sizeOK_wk_pos hw
  have henv := sizeOK_wk_env hw
  obtain ⟨_, _, hcols, hmu, hpt, _, _⟩ := sizeOK_wk_arrays hw
  have hcol := sizeOK_read hpt (sizeOK_priceCol_zero hm) (y.1.header y.2.2).1
  have hz := sizeOK_read hcols (sizeOK_colState_zero hm) (y.1.header y.2.2).1
  have hmu' : SizeOK m y.1.2.mu := sizeOK_nz hm y.1.2.n hmu
  unfold qOf
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr henv.2.2.1,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr henv.1,
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr henv.2.1,
        SizeOK.pair_iff.mpr ⟨hmu',
          SizeOK.pair_iff.mpr ⟨sizeOK_nz hm y.1.1.n (SizeOK.pair_iff.mp hcol).1,
            SizeOK.pair_iff.mpr ⟨sizeOK_nz hm y.1.1.n (SizeOK.pair_iff.mp hz).1,
              SizeOK.pair_iff.mpr
                ⟨sizeOK_nz hm y.1.1.n (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hz).2).1,
                  sizeOK_nzn hm y.1.1.n (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hz).2).2⟩⟩⟩⟩⟩⟩⟩

private theorem sizeOK_hOf {m : ℕ} {y : MemIn} (he : SizeOK m y.1) : SizeOK m (hOf y) := by
  have hw := (SizeOK.pair_iff.mp he).1
  have hm := sizeOK_wk_pos hw
  have henv := sizeOK_wk_env hw
  obtain ⟨_, hpr, _, _, _, _, _⟩ := sizeOK_wk_arrays hw
  unfold hOf Wk.primal
  refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr henv.2.2.1,
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr henv.2.1,
      sizeOK_nz hm y.1.1.1.n (sizeOK_read hpr (sizeOK_parts_zero hm) _)⟩⟩

/-! ## Countdown helper -/

private theorem range_succ_cons (k : ℕ) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  rw [List.range_succ_eq_map]

private theorem iterate_step_foldl {A B : Type} (step : A → B → ℕ → B) (a : A)
    (rem c j : ℕ) (acc : B) (hj : j ≤ rem) :
    (fun s : ℕ × ℕ × B × A => (s.1 - 1, s.2.1 + 1, step s.2.2.2 s.2.2.1 s.2.1, s.2.2.2))^[j]
        (rem, c, acc, a) =
      (rem - j, c + j, (List.range j).foldl (fun s i => step a s (c + i)) acc, a) := by
  induction j generalizing rem c acc with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    dsimp only
    rw [ih (rem - 1) (c + 1) (step a acc c) (by omega), range_succ_cons, List.foldl_cons]
    simp only [Nat.add_zero]
    have hfold : (List.range j).foldl (fun s i => step a s (c + 1 + i)) (step a acc c) =
        ((List.range j).map (· + 1)).foldl (fun s i => step a s (c + i)) (step a acc c) := by
      rw [List.foldl_map]
      congr 1
      funext s i
      have : c + 1 + i = c + (i + 1) := by omega
      rw [this]
    rw [hfold]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)

private theorem absP_le_of_le {p : Parts} {m : ℕ} (h1 : p.1 ≤ m) (h2 : p.2 ≤ m) :
    absP p ≤ m := by
  unfold absP
  omega

private theorem run_never {A : Type} (f : A → A) (k : ℕ) (x : A) :
    Countdown.run (fun _ => 0) f k x = f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run, if_pos rfl, ih]
    rfl

theorem charge_le {A : Type} (f : A → A) (price : A → ℕ) (k : ℕ) (x : A)
    (c : ℕ → ℕ) (h : ∀ j < k, price (f^[j] x) ≤ c j) :
    Countdown.charge (fun _ => 0) f price k x ≤
      ((List.range k).map fun j => c j + 2).sum + 1 := by
  induction k generalizing x c with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge, if_pos rfl, range_succ_cons, List.map_cons, List.sum_cons]
    have h0 := h 0 (Nat.succ_pos _)
    have h1 := ih (f x) (fun j => c (j + 1)) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    simp only [Function.iterate_zero, id_eq] at h0
    have hmap : (List.range k).map (fun j => c (j + 1) + 2) =
        ((List.range k).map (· + 1)).map (fun j => c j + 2) := by
      rw [List.map_map]; rfl
    rw [← hmap]
    omega

/-! ## The column loop (`colsLoopRegion`) -/

/-- Remaining columns, current column index, `(massSum, bank)`, read-only `Wk`. -/
abbrev ColsState := ℕ × ℕ × (ℕ × List Parts) × Wk

def colsRem (s : ColsState) : ℕ := s.1
def colsNever (_ : ColsState) : ℕ := 0

instance : Growth colsRem := by unfold colsRem; infer_instance

def colsStepF (s : ColsState) : ColsState :=
  (s.1 - 1, s.2.1 + 1, colBody (s.2.2.2, s.2.2.1, s.2.1), s.2.2.2)

private noncomputable def colsStepPrep :
    VerifiedRegion (fun s : ColsState => ((s.2.2.2, s.2.2.1, s.2.1), (s.1, s.2.1))) :=
  verified_action(fun s : ColsState => ((s.2.2.2, s.2.2.1, s.2.1), (s.1, s.2.1)))

private noncomputable def colsStepDone :
    VerifiedRegion (fun z : (Wk × (ℕ × List Parts)) × (ℕ × ℕ) =>
      (z.2.1 - 1, z.2.2 + 1, z.1.2, z.1.1)) :=
  verified_action(fun z : (Wk × (ℕ × List Parts)) × (ℕ × ℕ) =>
    (z.2.1 - 1, z.2.2 + 1, z.1.2, z.1.1))

noncomputable def colsStepRegion : VerifiedRegion colsStepF :=
  ((colsStepPrep.thenDo (colRetRegion.first (ℕ × ℕ))).thenDo colsStepDone).congr (fun _ => rfl)

theorem colsStepRegion_cost (s : ColsState) :
    colsStepRegion.plan.cost s = colRetRegion.plan.cost (s.2.2.2, s.2.2.1, s.2.1) + 2 := by
  unfold colsStepRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + colRetRegion.plan.cost (s.2.2.2, s.2.2.1, s.2.1) + 1 = _
  omega

private noncomputable def colsProbe : CheckedProbe (Countdown.more colsRem colsNever) := by
  have h : Countdown.more colsRem colsNever = fun s : ColsState => 0 < s.1 := by
    funext s
    simp [Countdown.more, colsRem, colsNever]
  rw [h]
  exact compile_checked_probe(fun s : ColsState => 0 < s.1)

private noncomputable def obQ : OutputBound pricePred :=
  letI := qRegion.growth
  Classical.choice (qRegion.code.outputBound qRegion.plan.correct)

section ColsBound
variable (ob : OutputBound pricePred)

private def colsStepCap (m : ℕ) : ℕ :=
  2 * m * m * ob.cap.eval m 0 + 2 * m * m + 1

private theorem colsStepCap_mono {m n : ℕ} (h : m ≤ n) : colsStepCap ob m ≤ colsStepCap ob n := by
  unfold colsStepCap
  have hq := ob.cap.mono (i := 0) (j := 0) h le_rfl
  have h2 : 2 * m ≤ 2 * n := Nat.mul_le_mul_left 2 h
  have h2m : 2 * m * m ≤ 2 * n * n := Nat.mul_le_mul h2 h
  have h1 : 2 * m * m * ob.cap.eval m 0 ≤ 2 * n * n * ob.cap.eval n 0 := Nat.mul_le_mul h2m hq
  omega

private def colsCap : Envelope where
  eval m k := (k + 1) * colsStepCap ob m + m
  mono hm hi := Nat.add_le_add (Nat.mul_le_mul (by omega) (colsStepCap_mono ob hm)) hm
  covers _ _ := Nat.le_add_left _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI hq : Growth (fun x => ob.cap.eval (f x) 0) :=
      ob.cap.small (f := f) (g := fun _ => 0) hf inferInstance
    letI h2 : Growth (fun x => 2 * f x) := Growth.mul (f := fun _ => 2) (g := f)
    letI h2m : Growth (fun x => 2 * f x * f x) := Growth.mul (g := f)
    letI h3 : Growth (fun x => 2 * f x * f x * ob.cap.eval (f x) 0) := Growth.mul
    letI h4 : Growth (fun x => 2 * f x * f x * ob.cap.eval (f x) 0 + 2 * f x * f x) :=
      Growth.add
    letI hsc : Growth (fun x => colsStepCap ob (f x)) := by
      unfold colsStepCap
      exact Growth.add (g := fun _ => 1)
    letI hg1 : Growth (fun x => g x + 1) := Growth.add (f := g) (g := fun _ => 1)
    letI hm : Growth (fun x => (g x + 1) * colsStepCap ob (f x)) :=
      Growth.mul (f := fun x => g x + 1)
    exact Growth.add (g := f)

private def ColsInv (m k : ℕ) (s : ColsState) : Prop :=
  SizeOK m s.2.2.2 ∧ s.1 < m ∧ s.2.1 ≤ m + k ∧ s.2.2.1.1 ≤ m + k * colsStepCap ob m ∧
    2 * s.2.2.1.2.length < m ∧
    ∀ p ∈ s.2.2.1.2, p.1 ≤ m + k * colsStepCap ob m ∧ p.2 ≤ m + k * colsStepCap ob m

private theorem scatter_bound (w : Wk) (P : Parts) {m B D : ℕ}
    (hP : P.1 ≤ D ∧ P.2 ≤ D) (hw : SizeOK m w) (cs : ℕ) (ks : List ℕ)
    (bank : List Parts) (hb : ∀ p ∈ bank, p.1 ≤ B ∧ p.2 ≤ B) :
    (ks.foldl (fun b k => w.scatter P b (w.row cs k)) bank).length = bank.length ∧
      ∀ p ∈ ks.foldl (fun b k => w.scatter P b (w.row cs k)) bank,
        p.1 ≤ B + ks.length * (2 * m * D) ∧ p.2 ≤ B + ks.length * (2 * m * D) := by
  have hm := sizeOK_wk_pos hw
  obtain ⟨_, _, _, _, _, _, hrows⟩ := sizeOK_wk_arrays hw
  induction ks generalizing bank B with
  | nil =>
    exact ⟨rfl, fun p hp => by simpa using hb p hp⟩
  | cons k ks ih =>
    have hrow : SizeOK m (w.row cs k) := sizeOK_read hrows (sizeOK_row_zero hm) _
    have hrp : SizeOK m (nz w.1.n (w.row cs k).2.2) :=
      sizeOK_nz hm w.1.n (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hrow).2).2
    have hr1 := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hrp).1
    have hr2 := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hrp).2
    have h2mD : 2 * m * D = m * D + m * D := by ring
    have hmul1 : (rawMul (nz w.1.n (w.row cs k).2.2) P).1 ≤ 2 * m * D := by
      have hsub : (rawMul (nz w.1.n (w.row cs k).2.2) P).1 ≤
          (nz w.1.n (w.row cs k).2.2).1 * P.1 + (nz w.1.n (w.row cs k).2.2).2 * P.2 :=
        Nat.sub_le _ _
      have a1 : (nz w.1.n (w.row cs k).2.2).1 * P.1 ≤ m * D := Nat.mul_le_mul hr1.le hP.1
      have a2 : (nz w.1.n (w.row cs k).2.2).2 * P.2 ≤ m * D := Nat.mul_le_mul hr2.le hP.2
      omega
    have hmul2 : (rawMul (nz w.1.n (w.row cs k).2.2) P).2 ≤ 2 * m * D := by
      have hsub : (rawMul (nz w.1.n (w.row cs k).2.2) P).2 ≤
          (nz w.1.n (w.row cs k).2.2).1 * P.2 + (nz w.1.n (w.row cs k).2.2).2 * P.1 :=
        Nat.sub_le _ _
      have a1 : (nz w.1.n (w.row cs k).2.2).1 * P.2 ≤ m * D := Nat.mul_le_mul hr1.le hP.2
      have a2 : (nz w.1.n (w.row cs k).2.2).2 * P.1 ≤ m * D := Nat.mul_le_mul hr2.le hP.1
      omega
    have hread : (Storage.read bank (w.row cs k).2.1).1 ≤ B ∧
        (Storage.read bank (w.row cs k).2.1).2 ≤ B := by
      unfold Storage.read Coordinates.read
      cases he : bank[(w.row cs k).2.1]? with
      | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      | some p => exact hb p (List.mem_of_getElem? he)
    have hnext : ∀ p ∈ w.scatter P bank (w.row cs k),
        p.1 ≤ B + 2 * m * D ∧ p.2 ≤ B + 2 * m * D := by
      intro p hp
      unfold Wk.scatter at hp
      rcases List.mem_or_eq_of_mem_set hp with hmem | rfl
      · exact ⟨(hb p hmem).1.trans (Nat.le_add_right _ _),
          (hb p hmem).2.trans (Nat.le_add_right _ _)⟩
      · have h1 : (FixedGrid.add (Storage.read bank (w.row cs k).2.1)
            (rawMul (nz w.1.n (w.row cs k).2.2) P)).1 ≤
            (Storage.read bank (w.row cs k).2.1).1 +
              (rawMul (nz w.1.n (w.row cs k).2.2) P).1 := Nat.sub_le _ _
        have h2 : (FixedGrid.add (Storage.read bank (w.row cs k).2.1)
            (rawMul (nz w.1.n (w.row cs k).2.2) P)).2 ≤
            (Storage.read bank (w.row cs k).2.1).2 +
              (rawMul (nz w.1.n (w.row cs k).2.2) P).2 := Nat.sub_le _ _
        omega
    obtain ⟨hl, hv⟩ := ih (B := B + 2 * m * D) (w.scatter P bank (w.row cs k)) hnext
    refine ⟨hl.trans (by simp [Wk.scatter]), fun p hp => ?_⟩
    have h' := hv p hp
    rw [List.length_cons, Nat.succ_mul]
    omega

private theorem colBody_eq_gen (y : ColIn) :
    colBody y = (y.2.1.1 + y.1.mass y.2.2, (List.range (y.1.colCount y.2.2)).foldl
      (fun b k => y.1.scatter (pricePred (qOf y)) b (y.1.row (y.1.colStart y.2.2) k))
      y.2.1.2) :=
  colChain_gen y (pricePred (qOf y))

private theorem cols_step_inv {m k : ℕ} {s : ColsState} (h : ColsInv ob m k s) :
    ColsInv ob m (k + 1) (colsStepF s) := by
  obtain ⟨rem, c, ⟨ms, bank⟩, w⟩ := s
  obtain ⟨hw, hrem, hc, hms, hbl, hbank⟩ := h
  dsimp only at hw hrem hc hms hbl hbank
  have hm := sizeOK_wk_pos hw
  have henv := sizeOK_wk_env hw
  obtain ⟨_, _, hcols, _, _, hhdr, _⟩ := sizeOK_wk_arrays hw
  have hP0 : SizeOK (ob.cap.eval m 0) (pricePred (qOf (w, (ms, bank), c))) :=
    ob.size (sizeOK_qOf hw)
  have hmass : w.mass c ≤ 2 * m * m := by
    have hh := sizeOK_read hhdr (SizeOK.pair_iff.mpr ⟨sizeOK_nat_zero hm, sizeOK_nat_zero hm⟩)
      (w.1.hStart + c)
    have h1 : nzn w.1.n (w.header c).2 ≤ m :=
      (SizeOK.nat_iff.mp (sizeOK_nzn hm w.1.n (SizeOK.pair_iff.mp hh).2)).le
    have hzc := sizeOK_read hcols (sizeOK_colState_zero hm) (w.header c).1
    have hv := sizeOK_nz hm w.1.n (SizeOK.pair_iff.mp hzc).1
    have hv1 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hv).1).le
    have hv2 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hv).2).le
    have habs : absP (nz w.1.n (Storage.read w.2.state.1.2.1 (w.header c).1).1) ≤ m :=
      absP_le_of_le hv1 hv2
    have hsum :
        w.1.m + absP (nz w.1.n (Storage.read w.2.state.1.2.1 (w.header c).1).1) ≤ 2 * m := by
      have hm_lt : w.1.m < m := henv.2.1
      omega
    unfold Wk.mass
    calc nzn w.1.n (w.header c).2 *
          (w.1.m + absP (nz w.1.n (Storage.read w.2.state.1.2.1 (w.header c).1).1))
        ≤ m * (2 * m) := Nat.mul_le_mul h1 hsum
      _ = 2 * m * m := by ring
  have hcnt : w.colCount c ≤ m := by
    unfold Wk.colCount
    exact (Nat.min_le_right _ _).trans ((Nat.sub_le _ _).trans henv.2.2.2.2.2.2.2.2.1.le)
  unfold ColsInv colsStepF
  dsimp only
  rw [colBody_eq_gen (w, (ms, bank), c)]
  dsimp only
  generalize pricePred (qOf (w, (ms, bank), c)) = P at hP0 ⊢
  have hP1 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hP0).1).le
  have hP2 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hP0).2).le
  have hsc := scatter_bound w P ⟨hP1, hP2⟩ hw
    (w.colStart c) (List.range (w.colCount c)) bank hbank
  have hsc_len : (List.range (w.colCount c)).length = w.colCount c := List.length_range
  have hcap_def : colsStepCap ob m = 2 * m * m * ob.cap.eval m 0 + 2 * m * m + 1 := rfl
  generalize ob.cap.eval m 0 = Q at hsc hcap_def ⊢
  refine ⟨hw, by omega, by omega, ?_, ?_, ?_⟩
  · have : (k + 1) * colsStepCap ob m = k * colsStepCap ob m + colsStepCap ob m := Nat.succ_mul _ _
    omega
  · rw [hsc.1]
    exact hbl
  · intro p hp
    have h1 := hsc.2 p hp
    rw [hsc_len] at h1
    have hmul : w.colCount c * (2 * m * Q) ≤ m * (2 * m * Q) := Nat.mul_le_mul_right _ hcnt
    have heq : m * (2 * m * Q) = 2 * m * m * Q := by ring
    have hsucc : (k + 1) * colsStepCap ob m = k * colsStepCap ob m + colsStepCap ob m :=
      Nat.succ_mul _ _
    omega

private def colsLoopBound (price : ColsState → ℕ) :
    IterationBound (Kernel.call colsStepF price) where
  cap := colsCap ob
  inv := ColsInv ob
  start := by
    intro m s hs
    obtain ⟨rem, c, ⟨ms, bank⟩, w⟩ := s
    obtain ⟨hrem, hs⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hc, hs⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hacc, hw⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hms, hbank⟩ := SizeOK.pair_iff.mp hacc
    obtain ⟨_, hbl, hrow⟩ := Layout.RowForm.size_iff.mp hbank
    refine ⟨hw, SizeOK.nat_iff.mp hrem, by simpa using (SizeOK.nat_iff.mp hc).le,
      by simpa using (SizeOK.nat_iff.mp hms).le, hbl, fun p hp => ?_⟩
    have h1 := SizeOK.pair_iff.mp (hrow p hp)
    exact ⟨by simpa using (SizeOK.nat_iff.mp h1.1).le, by simpa using (SizeOK.nat_iff.mp h1.2).le⟩
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    exact cols_step_inv ob hx
  fits := by
    intro m k s _ h
    obtain ⟨rem, c, ⟨ms, bank⟩, w⟩ := s
    obtain ⟨hw, hrem, hc, hms, hbl, hbank⟩ := h
    dsimp only at hw hrem hc hms hbl hbank
    have hcap : (colsCap ob).eval m k = k * colsStepCap ob m + colsStepCap ob m + m := by
      change (k + 1) * colsStepCap ob m + m = _
      rw [Nat.succ_mul]
    have hsc : 1 ≤ colsStepCap ob m := by unfold colsStepCap; omega
    have hk : k ≤ k * colsStepCap ob m := Nat.le_mul_of_pos_right k hsc
    have hcov : m ≤ (colsCap ob).eval m k := (colsCap ob).covers m k
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
          Layout.RowForm.size_iff.mpr ⟨by omega, by change 2 * bank.length < _; omega,
            fun p hp => SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by have := hbank p hp; omega),
              SizeOK.nat_iff.mpr (by have := hbank p hp; omega)⟩⟩⟩, hw.widen hcov⟩⟩⟩

end ColsBound

noncomputable def colsLoopRegion :
    VerifiedRegion (fun s : ColsState => colsStepF^[s.1] s) :=
  (VerifiedRegion.countdown colsRem colsNever colsStepF colsStepRegion colsProbe
    (fun _ _ => rfl) (colsLoopBound obQ colsStepRegion.plan.cost)).congr
    (fun s => run_never colsStepF s.1 s)

theorem colsLoopRegion_cost (s : ColsState) :
    colsLoopRegion.plan.cost s =
      Countdown.metered colsRem colsNever colsStepF colsStepRegion.plan.cost s := rfl

theorem iterate_colsStep_part (w : Wk) (rem c j : ℕ) (acc : ℕ × List Parts) (hj : j ≤ rem) :
    colsStepF^[j] (rem, c, acc, w) =
      (rem - j, c + j, (List.range j).foldl (fun s i => colBody (w, s, c + i)) acc, w) :=
  iterate_step_foldl (fun w s i => colBody (w, s, i)) w rem c j acc hj

theorem iterate_colsStep (w : Wk) (k c : ℕ) (acc : ℕ × List Parts) :
    colsStepF^[k] (k, c, acc, w) =
      (0, c + k, (List.range k).foldl (fun s i => colBody (w, s, c + i)) acc, w) := by
  simpa only [Nat.sub_self] using iterate_colsStep_part w k c k acc le_rfl

/-! ## The member loop (`membersLoopRegion`) -/

/-- Remaining members, current member index, member array, read-only `Mid`. -/
abbrev MembersState := ℕ × ℕ × List Member × Mid

def membersRem (s : MembersState) : ℕ := s.1
def membersNever (_ : MembersState) : ℕ := 0

instance : Growth membersRem := by unfold membersRem; infer_instance

def membersStepF (s : MembersState) : MembersState :=
  (s.1 - 1, s.2.1 + 1, memberBody (s.2.2.2, s.2.2.1, s.2.1), s.2.2.2)

private noncomputable def membersStepPrep :
    VerifiedRegion (fun s : MembersState => ((s.2.2.2, s.2.2.1, s.2.1), (s.1, s.2.1))) :=
  verified_action(fun s : MembersState => ((s.2.2.2, s.2.2.1, s.2.1), (s.1, s.2.1)))

private noncomputable def membersStepDone :
    VerifiedRegion (fun z : (Mid × List Member) × (ℕ × ℕ) =>
      (z.2.1 - 1, z.2.2 + 1, z.1.2, z.1.1)) :=
  verified_action(fun z : (Mid × List Member) × (ℕ × ℕ) =>
    (z.2.1 - 1, z.2.2 + 1, z.1.2, z.1.1))

noncomputable def membersStepRegion : VerifiedRegion membersStepF :=
  ((membersStepPrep.thenDo (memberRetRegion.first (ℕ × ℕ))).thenDo membersStepDone).congr
    (fun _ => rfl)

theorem membersStepRegion_cost (s : MembersState) :
    membersStepRegion.plan.cost s = memberRetRegion.plan.cost (s.2.2.2, s.2.2.1, s.2.1) + 2 := by
  unfold membersStepRegion
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]
  change 1 + memberRetRegion.plan.cost (s.2.2.2, s.2.2.1, s.2.1) + 1 = _
  omega

private noncomputable def membersProbe : CheckedProbe (Countdown.more membersRem membersNever) := by
  have h : Countdown.more membersRem membersNever = fun s : MembersState => 0 < s.1 := by
    funext s
    simp [Countdown.more, membersRem, membersNever]
  rw [h]
  exact compile_checked_probe(fun s : MembersState => 0 < s.1)

private noncomputable def obH : OutputBound hqFull :=
  letI := hRegion.growth
  Classical.choice (hRegion.code.outputBound hRegion.plan.correct)

private noncomputable def memValCap (m : ℕ) : ℕ :=
  6 * m * m * m * obH.cap.eval m 0 + m + 2

private theorem memValCap_mono {m n : ℕ} (h : m ≤ n) : memValCap m ≤ memValCap n := by
  unfold memValCap
  have hh := obH.cap.mono (i := 0) (j := 0) h le_rfl
  have h6 : 6 * m ≤ 6 * n := Nat.mul_le_mul_left 6 h
  have h62 : 6 * m * m ≤ 6 * n * n := Nat.mul_le_mul h6 h
  have h63 : 6 * m * m * m ≤ 6 * n * n * n := Nat.mul_le_mul h62 h
  have h1 : 6 * m * m * m * obH.cap.eval m 0 ≤ 6 * n * n * n * obH.cap.eval n 0 :=
    Nat.mul_le_mul h63 hh
  omega

private noncomputable def membersCap : Envelope where
  eval m k := memValCap m + k + 1
  mono hm hi := Nat.add_le_add (Nat.add_le_add (memValCap_mono hm) hi) le_rfl
  covers m k := by unfold memValCap; omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI hh : Growth (fun x => obH.cap.eval (f x) 0) :=
      obH.cap.small (f := f) (g := fun _ => 0) hf inferInstance
    letI h6 : Growth (fun x => 6 * f x) := Growth.mul (f := fun _ => 6) (g := f)
    letI h62 : Growth (fun x => 6 * f x * f x) := Growth.mul (g := f)
    letI h63 : Growth (fun x => 6 * f x * f x * f x) := Growth.mul (g := f)
    letI h64 : Growth (fun x => 6 * f x * f x * f x * obH.cap.eval (f x) 0) := Growth.mul
    letI h65 : Growth (fun x => 6 * f x * f x * f x * obH.cap.eval (f x) 0 + f x) :=
      Growth.add (g := f)
    letI hm : Growth (fun x => memValCap (f x)) := by
      unfold memValCap
      exact Growth.add (g := fun _ => 2)
    letI hmk : Growth (fun x => memValCap (f x) + g x) := Growth.add (g := g)
    exact Growth.add (g := fun _ => 1)

private def MembersInv (m k : ℕ) (s : MembersState) : Prop :=
  SizeOK m s.2.2.2 ∧ s.1 < m ∧ s.2.1 ≤ m + k ∧ SizeOK (memValCap m) s.2.2.1

private theorem sizeOK_reduce {B : ℕ} (hB : 2 ≤ B) {r : Ratio} (hr : SizeOK B r) :
    SizeOK B (reduce r) := by
  obtain ⟨hp, hd⟩ := SizeOK.pair_iff.mp hr
  obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hp
  replace h1 := SizeOK.nat_iff.mp h1
  replace h2 := SizeOK.nat_iff.mp h2
  replace hd := SizeOK.nat_iff.mp hd
  unfold reduce
  split
  · refine SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by omega)⟩, SizeOK.nat_iff.mpr (by omega)⟩
  · have htr := FixedGrid.trunc_magnitude (FixedGrid.magnitude (FixedGrid.normalize r.1) |>.gcd r.2)
      (FixedGrid.normalize r.1)
    have hnorm := FixedGrid.normalize_magnitude r.1
    have hdiv := Nat.div_le_self r.2 ((FixedGrid.magnitude (FixedGrid.normalize r.1)).gcd r.2)
    have hmag1 : (FixedGrid.trunc ((FixedGrid.magnitude (FixedGrid.normalize r.1)).gcd r.2)
        (FixedGrid.normalize r.1)).1 < B := by
      unfold FixedGrid.trunc FixedGrid.normalize
      exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) h1
    have hmag2 : (FixedGrid.trunc ((FixedGrid.magnitude (FixedGrid.normalize r.1)).gcd r.2)
        (FixedGrid.normalize r.1)).2 < B := by
      unfold FixedGrid.trunc FixedGrid.normalize
      exact lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) h2
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hmag1,
      SizeOK.nat_iff.mpr hmag2⟩, SizeOK.nat_iff.mpr (lt_of_le_of_lt hdiv hd)⟩

private theorem members_step_inv {m k : ℕ} {s : MembersState} (h : MembersInv m k s) :
    MembersInv m (k + 1) (membersStepF s) := by
  obtain ⟨rem, j, ms, e⟩ := s
  obtain ⟨he, hrem, hj, hms⟩ := h
  obtain ⟨hw, he2⟩ := SizeOK.pair_iff.mp he
  obtain ⟨hRn, hbank⟩ := SizeOK.pair_iff.mp he2
  have hm := sizeOK_wk_pos hw
  have henv := sizeOK_wk_env hw
  obtain ⟨hmem, _, _, hmu, _, _, _⟩ := sizeOK_wk_arrays hw
  have hRn' := SizeOK.nat_iff.mp hRn
  have hc := sizeOK_read hmem (sizeOK_ctxMember_zero hm) (e.1.1.mStart + j)
  have hc2 := (SizeOK.pair_iff.mp hc).2
  have hH : SizeOK (obH.cap.eval m 0) (hqFull (hOf (e, ms, j))) := obH.size (sizeOK_hOf he)
  obtain ⟨hH1, hH2⟩ := SizeOK.pair_iff.mp hH
  obtain ⟨hH11, hH12⟩ := SizeOK.pair_iff.mp hH1
  obtain ⟨hHmD, hHD⟩ := SizeOK.pair_iff.mp hH2
  set C := obH.cap.eval m 0 with hCdef
  have ha1 := (SizeOK.nat_iff.mp hH11).le
  have ha2 := (SizeOK.nat_iff.mp hH12).le
  have hmD := (SizeOK.nat_iff.mp hHmD).le
  have hD := (SizeOK.nat_iff.mp hHD).le
  have hbj := sizeOK_read hbank (sizeOK_parts_zero hm) j
  have hbj1 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hbj).1).le
  have hbj2 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hbj).2).le
  have hmu' := sizeOK_nz hm e.1.2.n hmu
  have hmu1 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hmu').1).le
  have hmu2 := (SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hmu').2).le
  have hratio : SizeOK (memValCap m) (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1 := by
    set H := (hqFull (hOf (e, ms, j))).1
    set mD := (hqFull (hOf (e, ms, j))).2.1
    set D := (hqFull (hOf (e, ms, j))).2.2
    have h_m : e.1.1.m ≤ m := henv.2.1.le
    have h_Rn : e.2.1 ≤ m := hRn'.le
    have h_m1 : 1 ≤ m := hm
    have h_1C : m * C ≤ m * m * m * C := by
      have : 1 ≤ m * m := Nat.mul_pos hm hm
      calc m * C = 1 * (m * C) := (one_mul _).symm
        _ ≤ (m * m) * (m * C) := Nat.mul_le_mul_right _ this
        _ = m * m * m * C := by ring
    have h_2C : m * m * C ≤ m * m * m * C := by
      calc m * m * C = 1 * (m * m * C) := (one_mul _).symm
        _ ≤ m * (m * m * C) := Nat.mul_le_mul_right _ hm
        _ = m * m * m * C := by ring
    have h3mC : 3 * m * C = m * C + m * C + m * C := by ring
    have h6m3C : 6 * m * m * m * C = 4 * (m * m * m * C) + 2 * (m * m * m * C) := by ring
    have hsub1 : (FixedGrid.sub (scale D (Storage.read e.2.2 j)) (rawMul e.1.2.mu H)).1 ≤
        3 * m * C := by
      have t1 : (FixedGrid.sub (scale D (Storage.read e.2.2 j)) (rawMul e.1.2.mu H)).1 ≤
          D * (Storage.read e.2.2 j).1 + (rawMul e.1.2.mu H).2 := Nat.sub_le _ _
      have t2 : D * (Storage.read e.2.2 j).1 ≤ C * m := Nat.mul_le_mul hD hbj1
      have t3 : (rawMul e.1.2.mu H).2 ≤ e.1.2.mu.1 * H.2 + e.1.2.mu.2 * H.1 := Nat.sub_le _ _
      have t4 : e.1.2.mu.1 * H.2 ≤ m * C := Nat.mul_le_mul hmu1 ha2
      have t5 : e.1.2.mu.2 * H.1 ≤ m * C := Nat.mul_le_mul hmu2 ha1
      have t6 : C * m = m * C := Nat.mul_comm C m
      omega
    have hsub2 : (FixedGrid.sub (scale D (Storage.read e.2.2 j)) (rawMul e.1.2.mu H)).2 ≤
        3 * m * C := by
      have t1 : (FixedGrid.sub (scale D (Storage.read e.2.2 j)) (rawMul e.1.2.mu H)).2 ≤
          D * (Storage.read e.2.2 j).2 + (rawMul e.1.2.mu H).1 := Nat.sub_le _ _
      have t2 : D * (Storage.read e.2.2 j).2 ≤ C * m := Nat.mul_le_mul hD hbj2
      have t3 : (rawMul e.1.2.mu H).1 ≤ e.1.2.mu.1 * H.1 + e.1.2.mu.2 * H.2 := Nat.sub_le _ _
      have t4 : e.1.2.mu.1 * H.1 ≤ m * C := Nat.mul_le_mul hmu1 ha1
      have t5 : e.1.2.mu.2 * H.2 ≤ m * C := Nat.mul_le_mul hmu2 ha2
      have t6 : C * m = m * C := Nat.mul_comm C m
      omega
    have hr1 : (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1.1.1 < memValCap m := by
      have t1 : (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1.1.1 ≤
          e.2.1 * H.1 + e.1.1.m * (FixedGrid.sub (scale D (Storage.read e.2.2 j))
            (rawMul e.1.2.mu H)).1 := Nat.sub_le _ _
      have t2 : e.2.1 * H.1 ≤ m * C := Nat.mul_le_mul h_Rn ha1
      have t3 : e.1.1.m * (FixedGrid.sub (scale D (Storage.read e.2.2 j))
          (rawMul e.1.2.mu H)).1 ≤ m * (3 * m * C) := Nat.mul_le_mul h_m hsub1
      have t4 : m * (3 * m * C) = 3 * (m * m * C) := by ring
      unfold memValCap
      rw [← hCdef]
      omega
    have hr2 : (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1.1.2 < memValCap m := by
      have t1 : (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1.1.2 ≤
          e.2.1 * H.2 + e.1.1.m * (FixedGrid.sub (scale D (Storage.read e.2.2 j))
            (rawMul e.1.2.mu H)).2 := Nat.sub_le _ _
      have t2 : e.2.1 * H.2 ≤ m * C := Nat.mul_le_mul h_Rn ha2
      have t3 : e.1.1.m * (FixedGrid.sub (scale D (Storage.read e.2.2 j))
          (rawMul e.1.2.mu H)).2 ≤ m * (3 * m * C) := Nat.mul_le_mul h_m hsub2
      have t4 : m * (3 * m * C) = 3 * (m * m * C) := by ring
      unfold memValCap
      rw [← hCdef]
      omega
    have hden : (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1.2 < memValCap m := by
      change mD * e.2.1 < memValCap m
      have t1 : mD * e.2.1 ≤ C * m := Nat.mul_le_mul hmD h_Rn
      have t2 : C * m = m * C := Nat.mul_comm C m
      unfold memValCap
      rw [← hCdef]
      omega
    exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr hr1,
      SizeOK.nat_iff.mpr hr2⟩, SizeOK.nat_iff.mpr hden⟩
  have hred : SizeOK (memValCap m) (reduce (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1) :=
    sizeOK_reduce (by unfold memValCap; omega) hratio
  have hmc : m ≤ memValCap m := by unfold memValCap; omega
  have hv : SizeOK (memValCap m)
      ((e.1.member j).2.1, (e.1.member j).2.2.1, (e.1.member j).2.2.2.1,
        (e.1.member j).2.2.2.2,
        reduce (ratioOf (hqFull (hOf (e, ms, j)), (e, ms, j))).1) := by
    obtain ⟨r1, r2, r3, r4⟩ := (SizeOK.pair_iff.mp hc2).1,
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc2).2).1,
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc2).2).2).1,
      (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hc2).2).2).2
    exact SizeOK.pair_iff.mpr ⟨r1.widen hmc, SizeOK.pair_iff.mpr ⟨r2.widen hmc,
      SizeOK.pair_iff.mpr ⟨r3.widen hmc, SizeOK.pair_iff.mpr ⟨r4.widen hmc, hred⟩⟩⟩⟩
  unfold MembersInv membersStepF
  dsimp only at hrem hj ⊢
  refine ⟨he, by omega, by omega, ?_⟩
  exact SizeOK.rowSet hms hv

private noncomputable def membersLoopBound :
    IterationBound (Kernel.call membersStepF membersStepRegion.plan.cost) where
  cap := membersCap
  inv := MembersInv
  start := by
    intro m s hs
    obtain ⟨rem, j, ms, e⟩ := s
    obtain ⟨hrem, hs⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hj, hs⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hms, he⟩ := SizeOK.pair_iff.mp hs
    exact ⟨he, SizeOK.nat_iff.mp hrem, by simpa using (SizeOK.nat_iff.mp hj).le,
      hms.widen (by unfold memValCap; omega)⟩
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    exact members_step_inv hx
  fits := by
    intro m k s _ h
    obtain ⟨rem, j, ms, e⟩ := s
    obtain ⟨he, hrem, hj, hms⟩ := h
    dsimp only at he hrem hj hms
    have hcov : m ≤ membersCap.eval m k := membersCap.covers m k
    have hmc : memValCap m ≤ membersCap.eval m k := by
      change memValCap m ≤ memValCap m + k + 1; omega
    have hlt : m + k < membersCap.eval m k := by
      change m + k < memValCap m + k + 1
      unfold memValCap
      omega
    exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
      SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨hms.widen hmc, he.widen hcov⟩⟩⟩

noncomputable def membersLoopRegion :
    VerifiedRegion (fun s : MembersState => membersStepF^[s.1] s) :=
  (VerifiedRegion.countdown membersRem membersNever membersStepF membersStepRegion membersProbe
    (fun _ _ => rfl) membersLoopBound).congr (fun s => run_never membersStepF s.1 s)

theorem membersLoopRegion_cost (s : MembersState) :
    membersLoopRegion.plan.cost s =
      Countdown.metered membersRem membersNever membersStepF membersStepRegion.plan.cost s := rfl

theorem iterate_membersStep_part (e : Mid) (rem j t : ℕ) (ms : List Member) (ht : t ≤ rem) :
    membersStepF^[t] (rem, j, ms, e) =
      (rem - t, j + t, (List.range t).foldl (fun s i => memberBody (e, s, j + i)) ms, e) :=
  iterate_step_foldl (fun e s i => memberBody (e, s, i)) e rem j t ms ht

theorem iterate_membersStep (e : Mid) (k j : ℕ) (ms : List Member) :
    membersStepF^[k] (k, j, ms, e) =
      (0, j + k, (List.range k).foldl (fun s i => memberBody (e, s, j + i)) ms, e) := by
  simpa only [Nat.sub_self] using iterate_membersStep_part e k j k ms le_rfl

/-! ## Complete store-free `gatherRegion` -/

private def colsInitF (z : R1) : ColsState × ℕ :=
  ((z.1.1.1.ncols, 0, (0, z.2), z.1.1), z.1.2)

private def colsUnpackF (z : ColsState × ℕ) : Wk × (ℕ × List Parts) × ℕ :=
  (z.1.2.2.2, z.1.2.2.1, z.2)

private def membersInitF (z : (Mid × List Member) × Ratio) : MembersState × Ratio :=
  ((z.1.1.1.1.len, 0, z.1.2, z.1.1), z.2)

private def membersUnpackF (z : MembersState × Ratio) : (Mid × List Member) × Ratio :=
  ((z.1.2.2.2, z.1.2.2.1), z.2)

private noncomputable def colsInitRegion : VerifiedRegion colsInitF :=
  verified_action(colsInitF)

private noncomputable def colsUnpackRegion : VerifiedRegion colsUnpackF :=
  verified_action(colsUnpackF)

private noncomputable def outStartRegion : VerifiedRegion outStart :=
  verified_action(outStart)

private noncomputable def membersInitRegion : VerifiedRegion membersInitF :=
  verified_action(membersInitF)

private noncomputable def membersUnpackRegion : VerifiedRegion membersUnpackF :=
  verified_action(membersUnpackF)

/-- First half: `env`, `primal`, `bank`, `colsLoop`. -/
private noncomputable def gatherPreRegion :
    VerifiedRegion (fun x : In =>
      colsUnpackF ((colsStepF^[x.ncols] (x.ncols, 0, (0, x.bank0), wk x)), x.primalSum)) :=
  (((((envRegion.thenDo primalRegion).thenDo bankRegion).thenDo colsInitRegion).thenDo
    (colsLoopRegion.first ℕ)).thenDo colsUnpackRegion).congr (fun _ => rfl)

/-- Second half: `rate`, `alloc`, `membersLoop`, `finish`. -/
private noncomputable def gatherPostRegion :
    VerifiedRegion (fun y : Wk × (ℕ × List Parts) × ℕ =>
      let r := rateF y
      finish ((r.2, (membersStepF^[r.2.1.1.len]
        (r.2.1.1.len, 0, List.replicate r.2.1.1.len default, r.2)).2.2.1), r.1)) :=
  ((((((rateRegion.thenDo outStartRegion).thenDo allocRegion).thenDo membersInitRegion).thenDo
    (membersLoopRegion.first Ratio)).thenDo membersUnpackRegion).thenDo finishRegion).congr
    (fun z => by
      dsimp only [outStart, membersInitF, membersUnpackF, finish]
      have h := iterate_membersStep (rateF z).2 (rateF z).2.1.1.len 0
        (List.replicate (rateF z).2.1.1.len default)
      rw [h])

theorem gather_pre_eq (x : In) :
    colsUnpackF ((colsStepF^[x.ncols] (x.ncols, 0, (0, x.bank0), wk x)), x.primalSum) =
      (wk x, x.cols, x.primalSum) := by
  unfold colsUnpackF
  rw [iterate_colsStep]
  simp only [Nat.zero_add, colsBody_eq]
  rfl

theorem gather_full_eq (x : In) :
    (let y := colsUnpackF ((colsStepF^[x.ncols] (x.ncols, 0, (0, x.bank0), wk x)), x.primalSum)
     let r := rateF y
     finish ((r.2, (membersStepF^[r.2.1.1.len]
       (r.2.1.1.len, 0, List.replicate r.2.1.1.len default, r.2)).2.2.1), r.1)) =
      (x, x.packet) := by
  rw [gather_pre_eq]
  dsimp only
  have hm := iterate_membersStep (rateF (wk x, x.cols, x.primalSum)).2 x.len 0
    (List.replicate x.len default)
  change finish (((rateF (wk x, x.cols, x.primalSum)).2,
    (membersStepF^[x.len] (x.len, 0, List.replicate x.len default,
      (rateF (wk x, x.cols, x.primalSum)).2)).2.2.1),
    (rateF (wk x, x.cols, x.primalSum)).1) = (x, x.packet)
  rw [hm]
  simp only [Nat.zero_add]
  have hc := chain_eq x
  unfold chain at hc
  dsimp only at hc
  have hcols : (List.range (wk x).1.ncols).foldl (fun s c => colBody (wk x, s, c))
      (0, List.replicate (wk x).1.len (0, 0)) = x.cols := by
    rw [colsBody_eq]; rfl
  rw [hcols] at hc
  exact hc

/-- The compiled store-free gather region computing `(x, x.packet)`. -/
noncomputable def gatherRegion : VerifiedRegion (fun x : In => (x, x.packet)) :=
  (gatherPreRegion.thenDo gatherPostRegion).congr gather_full_eq

/-- Exact source-charge decomposition of `gatherRegion`. -/
theorem gatherRegion_cost (x : In) :
    gatherRegion.plan.cost x =
      6 * x.len + 14 +
        colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) +
        reduceWork ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m) +
        membersLoopRegion.plan.cost
          (x.len, 0, List.replicate x.len default,
            (wk x, x.rateN x.primalSum x.cols.1, x.cols.2)) := by
  unfold gatherRegion
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  rw [gather_pre_eq]
  have h1 : gatherPreRegion.plan.cost x =
      5 * x.len + 8 + colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) := by
    unfold gatherPreRegion
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      envRegion_cost, primalRegion_cost, bankRegion_cost, primalWork, bankWork]
    change 1 + (4 * x.len + 4) + (x.len + 1) + 1 +
      colsLoopRegion.plan.cost (x.ncols, 0, (0, x.bank0), wk x) + 1 = _
    omega
  have h2 : gatherPostRegion.plan.cost (wk x, x.cols, x.primalSum) =
      x.len + 6 + reduceWork ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m) +
        membersLoopRegion.plan.cost
          (x.len, 0, List.replicate x.len default,
            (wk x, x.rateN x.primalSum x.cols.1, x.cols.2)) := by
    unfold gatherPostRegion
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      rateRegion_cost, allocRegion_cost, finishRegion_cost, allocWork]
    change reduceWork ((x.rateN x.primalSum x.cols.1, 0), x.m * x.m) + 1 + 1 +
      (x.len + 1) + 1 +
      membersLoopRegion.plan.cost
        (x.len, 0, List.replicate x.len default, (wk x, x.rateN x.primalSum x.cols.1, x.cols.2)) +
      1 + 1 = _
    omega
  rw [h1, h2]
  omega

end BlockFlow.Word.BlockStep.Region.Gather
