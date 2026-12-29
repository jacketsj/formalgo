import BlockFlow.Word.Setup.Tables
import BlockFlow.Word.Setup.Build
import BlockFlow.Word.Setup.BlocksProof
import BlockFlow.Word.Setup.MatrixProof
import BlockFlow.Word.BlockStep.Sizes

/-!
# Mathematical correctness of Setup Stage D2 (`Tables`) and master volume helpers

Proves:
1. `buildPrimalAndGbt_spec`: `Tables.buildPrimalAndGbt` produces exact
   `(PrimalTable.canonical c.saddle nG, GlobalBlockTable.pack (LocalBlock.rowsWith c.saddle nG (ascSlot c) (offsetWords primalFn)))`.
2. `leavesList_spec`: `Tables.leavesList` matches `List.ofFn (Seed.leaf ...)` verbatim.
3. `buildHeadTail_spec`: `Tables.buildHeadTail` matches `(Trial.headOf ctx l (ascSlot c)).2`.
4. `cuts_length_le_volume_part` and `cutNnz_add_le_nnz`: volume bounds on `c.cuts.length` and `nnz`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.TablesProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.NaturalSampler
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Nonlinear.Words.Sampler BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Trial
open BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts BlockFlow.Word.Setup.Matrix
open BlockFlow.Word.Setup.Tables
open BlockFlow.Word.Setup.BlocksProof BlockFlow.Word.Setup.CutsProof
open BlockFlow.Word.Setup.CutsSweepProof BlockFlow.Word.Setup.MatrixProof
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

noncomputable section

/-! ## Step 0: Generic list, array-set, and pure matrix helpers -/

private theorem fin_list_eq_of_pairwise_lt {n : ℕ} {l₁ l₂ : List (Fin n)}
    (h1 : (l₁.map Fin.val).Pairwise (· < ·))
    (h2 : (l₂.map Fin.val).Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  apply List.map_injective_iff.mpr Fin.val_injective
  apply list_eq_of_pairwise_lt h1 h2
  intro k
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hmem x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hmem x).mpr hx, rfl⟩

private theorem read2_set_ne (xs : List ℕ) (i p v0 v1 : ℕ) (hne : i ≠ p) :
    (Coordinates.read ((xs.set (2 * i) v0).set (2 * i + 1) v1) (2 * p),
     Coordinates.read ((xs.set (2 * i) v0).set (2 * i + 1) v1) (2 * p + 1)) =
    (Coordinates.read xs (2 * p), Coordinates.read xs (2 * p + 1)) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 2 * i + 1 ≠ 2 * p),
    List.getElem?_set_ne (by omega : 2 * i ≠ 2 * p),
    List.getElem?_set_ne (by omega : 2 * i + 1 ≠ 2 * p + 1),
    List.getElem?_set_ne (by omega : 2 * i ≠ 2 * p + 1)]

private theorem read2_set_self (xs : List ℕ) (i v0 v1 : ℕ) (h : 2 * i + 1 < xs.length) :
    (Coordinates.read ((xs.set (2 * i) v0).set (2 * i + 1) v1) (2 * i),
     Coordinates.read ((xs.set (2 * i) v0).set (2 * i + 1) v1) (2 * i + 1)) = (v0, v1) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 2 * i + 1 ≠ 2 * i),
    List.getElem?_set_self (by omega : 2 * i < xs.length),
    List.getElem?_set_self (by simp; omega : 2 * i + 1 < (xs.set (2 * i) v0).length),
    Option.getD_some]

private theorem read3_set_ne (xs : List ℕ) (i p v0 v1 v2 : ℕ) (hne : i ≠ p) :
    (Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * p),
      (Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * p + 1),
       Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * p + 2))) =
    (Coordinates.read xs (3 * p), (Coordinates.read xs (3 * p + 1), Coordinates.read xs (3 * p + 2))) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 3 * i + 2 ≠ 3 * p),
    List.getElem?_set_ne (by omega : 3 * i + 1 ≠ 3 * p),
    List.getElem?_set_ne (by omega : 3 * i ≠ 3 * p),
    List.getElem?_set_ne (by omega : 3 * i + 2 ≠ 3 * p + 1),
    List.getElem?_set_ne (by omega : 3 * i + 1 ≠ 3 * p + 1),
    List.getElem?_set_ne (by omega : 3 * i ≠ 3 * p + 1),
    List.getElem?_set_ne (by omega : 3 * i + 2 ≠ 3 * p + 2),
    List.getElem?_set_ne (by omega : 3 * i + 1 ≠ 3 * p + 2),
    List.getElem?_set_ne (by omega : 3 * i ≠ 3 * p + 2)]

private theorem read3_set_self (xs : List ℕ) (i v0 v1 v2 : ℕ) (h : 3 * i + 2 < xs.length) :
    (Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * i),
      (Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * i + 1),
       Coordinates.read (((xs.set (3 * i) v0).set (3 * i + 1) v1).set (3 * i + 2) v2) (3 * i + 2))) =
    (v0, (v1, v2)) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 3 * i + 2 ≠ 3 * i),
    List.getElem?_set_ne (by omega : 3 * i + 1 ≠ 3 * i),
    List.getElem?_set_ne (by omega : 3 * i + 2 ≠ 3 * i + 1),
    List.getElem?_set_self (by omega : 3 * i < xs.length),
    List.getElem?_set_self (by simp; omega : 3 * i + 1 < (xs.set (3 * i) v0).length),
    List.getElem?_set_self (by simp; omega : 3 * i + 2 < ((xs.set (3 * i) v0).set (3 * i + 1) v1).length),
    Option.getD_some]

private theorem read4_set_ne (xs : List ℕ) (i p v0 v1 v2 v3 : ℕ) (hne : i ≠ p) :
    (Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * p),
     Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * p + 1),
      (Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * p + 2),
       Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * p + 3))) =
    (Coordinates.read xs (4 * p), Coordinates.read xs (4 * p + 1),
      (Coordinates.read xs (4 * p + 2), Coordinates.read xs (4 * p + 3))) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * p),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * p),
    List.getElem?_set_ne (by omega : 4 * i + 1 ≠ 4 * p),
    List.getElem?_set_ne (by omega : 4 * i ≠ 4 * p),
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * p + 1),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * p + 1),
    List.getElem?_set_ne (by omega : 4 * i + 1 ≠ 4 * p + 1),
    List.getElem?_set_ne (by omega : 4 * i ≠ 4 * p + 1),
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * p + 2),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * p + 2),
    List.getElem?_set_ne (by omega : 4 * i + 1 ≠ 4 * p + 2),
    List.getElem?_set_ne (by omega : 4 * i ≠ 4 * p + 2),
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * p + 3),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * p + 3),
    List.getElem?_set_ne (by omega : 4 * i + 1 ≠ 4 * p + 3),
    List.getElem?_set_ne (by omega : 4 * i ≠ 4 * p + 3)]

private theorem read4_set_self (xs : List ℕ) (i v0 v1 v2 v3 : ℕ) (h : 4 * i + 3 < xs.length) :
    (Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * i),
     Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * i + 1),
      (Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * i + 2),
       Coordinates.read ((((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).set (4 * i + 3) v3) (4 * i + 3))) =
    (v0, v1, (v2, v3)) := by
  simp only [Coordinates.read,
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * i),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * i),
    List.getElem?_set_ne (by omega : 4 * i + 1 ≠ 4 * i),
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * i + 1),
    List.getElem?_set_ne (by omega : 4 * i + 2 ≠ 4 * i + 1),
    List.getElem?_set_ne (by omega : 4 * i + 3 ≠ 4 * i + 2),
    List.getElem?_set_self (by omega : 4 * i < xs.length),
    List.getElem?_set_self (by simp; omega : 4 * i + 1 < (xs.set (4 * i) v0).length),
    List.getElem?_set_self (by simp; omega : 4 * i + 2 < ((xs.set (4 * i) v0).set (4 * i + 1) v1).length),
    List.getElem?_set_self (by simp; omega : 4 * i + 3 < (((xs.set (4 * i) v0).set (4 * i + 1) v1).set (4 * i + 2) v2).length),
    Option.getD_some]

/-- Pure formulas for `c.saddle.M` on load columns and cut-vs-load entries, requiring only `hM`. -/
private theorem M_cut_load_zero {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) (l : Fin I.J) :
    c.saddle.M (coordIx c (.inr (.inr l))) (priceIx c (.inl kk)) = 0 := by
  rw [hM (.inr (.inr l)) (.inl kk)]
  unfold colQ
  rw [(AT_priceOf _ 0).2.2.1 l, mul_zero]

private theorem M_load_pure {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (l : Fin I.J) :
    (∀ e : Fin I.m, c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)) =
      if I.group e = l then c.t.X (.inl e) * (-I.coeff e / (4 * c.t.X (.inr (.inr l)))) else 0) ∧
    (∀ e : Fin I.m, c.saddle.M (coordIx c (.inr (.inl e))) (priceIx c (.inr l)) = 0) ∧
    (∀ l' : Fin I.J, c.saddle.M (coordIx c (.inr (.inr l'))) (priceIx c (.inr l)) =
      if l' = l then 1 / 4 else 0) := by
  have hxl : c.t.X (.inr (.inr l)) ≠ 0 := (c.trimmedInv.pos (.inr (.inr l))).ne'
  refine ⟨fun e => ?_, fun e => ?_, fun l' => ?_⟩
  · rw [hM (.inl e) (.inr l)]
    unfold colQ loadPrice BlockInstance.AT BlockInstance.loadOf
    simp only [sub_zero, zero_add]
    by_cases hg : I.group e = l
    · rw [if_pos hg, if_pos hg]; ring
    · rw [if_neg hg, if_neg hg]; ring
  · rw [hM (.inr (.inl e)) (.inr l)]
    unfold colQ loadPrice BlockInstance.AT
    simp
  · rw [hM (.inr (.inr l')) (.inr l)]
    unfold colQ loadPrice BlockInstance.AT BlockInstance.loadOf
    by_cases hll : l' = l
    · subst hll; simp only [↓reduceIte]; field_simp [hxl]
    · simp [hll]

/-! ## Step 1: Canonical `PrimalTable` rows and `Incident.columns` formulas -/

/-- Expected canonical primal row for coordinate `a : Fin c.saddle.N`. -/
def expectedPrimalRow {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (a : Fin c.saddle.N) : List Storage.Entry :=
  (PrimalTable.rowKeys c.saddle a).map fun j => (j.val, truncateReal nG (c.saddle.M a j))

theorem primalTable_canonical_eq_ofRows {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) :
    PrimalTable.canonical c.saddle nG =
      PrimalTable.ofRows (List.ofFn (expectedPrimalRow c nG)) := rfl

private theorem finRange_p_eq_map_append {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) :
    List.finRange c.saddle.p =
      ((List.finRange c.cuts.length).map fun kk => priceIx c (.inl kk)) ++
      ((List.finRange I.J).map fun l => priceIx c (.inr l)) := by
  apply List.ext_getElem
  · simp [card_p c]
  · intro i hi1 hi2
    simp only [List.length_finRange] at hi1
    simp only [List.getElem_finRange]
    by_cases h : i < c.cuts.length
    · rw [List.getElem_append_left (by simp [h])]
      simp only [List.getElem_map, List.getElem_finRange]
      exact Fin.ext (priceIx_cut_val c ⟨i, h⟩).symm
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      exact Fin.ext (by rw [priceIx_load_val]; simp only [Fin.val_cast, Fin.val_mk]; omega)

private theorem finRange_N_eq_map_append {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) :
    List.finRange c.saddle.N =
      ((List.finRange I.m).map fun e => coordIx c (.inl e)) ++
      ((List.finRange I.m).map fun e => coordIx c (.inr (.inl e))) ++
      ((List.finRange I.J).map fun l => coordIx c (.inr (.inr l))) := by
  apply List.ext_getElem
  · simp [card_N c]
  · intro i hi1 hi2
    simp only [List.length_finRange] at hi1
    simp only [List.getElem_finRange]
    by_cases h1 : i < I.m
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1])]
      simp only [List.getElem_map, List.getElem_finRange]
      exact Fin.ext (coordIx_flow_val c ⟨i, h1⟩).symm
    · by_cases h2 : i < I.m + I.m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
        exact Fin.ext (by rw [coordIx_slack_val]; simp only [Fin.val_cast, Fin.val_mk]; omega)
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_finRange,
          List.getElem_map, List.getElem_finRange]
        exact Fin.ext (by rw [coordIx_load_val]; simp only [Fin.val_cast, Fin.val_mk]; omega)

private theorem cutPart_of_rowKeys {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (r : ℕ) (hr : r < 2 * I.m) :
    let a : Fin c.saddle.N := if h : r < I.m then coordIx c (.inl ⟨r, h⟩)
      else coordIx c (.inr (.inl ⟨r - I.m, by omega⟩))
    (((List.finRange c.cuts.length).map fun kk => priceIx c (.inl kk)).filter fun j =>
      decide (c.saddle.M a j ≠ 0)).map (fun j => (j.val, truncateReal nG (c.saddle.M a j))) =
      expectedCutRow c nG r := by
  intro a
  classical
  rw [List.filter_map, List.map_map]
  unfold expectedCutRow
  have hfeq : (List.finRange c.cuts.length).filter (fun kk => decide (c.saddle.M a (priceIx c (.inl kk)) ≠ 0)) =
      (List.finRange c.cuts.length).filter (fun kk => decide (cutEntryNz c kk r)) := by
    apply List.filter_congr
    intro kk _
    unfold cutEntryNz
    by_cases h : r < I.m
    · have ha : a = coordIx c (.inl ⟨r, h⟩) := dif_pos h
      rw [ha, dif_pos h]; simp only [decide_eq_decide]
    · have ha : a = coordIx c (.inr (.inl ⟨r - I.m, by omega⟩)) := dif_neg h
      rw [ha, dif_neg h, dif_pos hr]; simp only [decide_eq_decide]
  simp only [Function.comp_def]
  rw [hfeq]
  apply List.map_congr_left
  intro kk _
  refine Prod.ext (priceIx_cut_val c kk) ?_
  unfold cutEntryVal
  by_cases h : r < I.m
  · have ha : a = coordIx c (.inl ⟨r, h⟩) := dif_pos h
    rw [ha, dif_pos h]
  · have ha : a = coordIx c (.inr (.inl ⟨r - I.m, by omega⟩)) := dif_neg h
    rw [ha, dif_neg h, dif_pos hr]

theorem expectedPrimalRow_flow {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (e : Fin I.m) :
    expectedPrimalRow c nG (coordIx c (.inl e)) =
      expectedCutRow c nG e.val ++
        [(c.cuts.length + (I.group e).val,
          truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e)))))] := by
  unfold expectedPrimalRow PrimalTable.rowKeys
  rw [finRange_p_eq_map_append c, List.filter_append, List.map_append]
  congr 1
  · have h := cutPart_of_rowKeys c nG e.val (by omega)
    simpa [e.isLt] using h
  · rw [List.filter_map, List.map_map]
    have hfilt : (List.finRange I.J).filter (fun l =>
        decide (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)) ≠ 0)) = [I.group e] := by
      have h1 : (List.finRange I.J).filter (fun l =>
          decide (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)) ≠ 0)) =
          (List.finRange I.J).filter (fun l => decide (l = I.group e)) := by
        apply List.filter_congr
        intro l _
        have hfl := (M_load_pure c hM l).1 e
        simp only [hfl, decide_eq_decide]
        by_cases hg : I.group e = l
        · rw [if_pos hg]
          have hx : 0 < c.t.X (.inl e) := c.trimmedInv.pos (.inl e)
          have hxl : 0 < c.t.X (.inr (.inr l)) := c.trimmedInv.pos (.inr (.inr l))
          have hco : 0 < I.coeff e := I.coeff_pos e
          have hne : c.t.X (.inl e) * (-I.coeff e / (4 * c.t.X (.inr (.inr l)))) ≠ 0 := by
            have : c.t.X (.inl e) * (I.coeff e / (4 * c.t.X (.inr (.inr l)))) > 0 := by positivity
            linarith [show c.t.X (.inl e) * (-I.coeff e / (4 * c.t.X (.inr (.inr l)))) =
              -(c.t.X (.inl e) * (I.coeff e / (4 * c.t.X (.inr (.inr l))))) by ring]
          exact ⟨fun _ => hg.symm, fun _ => hne⟩
        · rw [if_neg hg]
          exact ⟨fun h0 => absurd rfl h0, fun h0 => absurd h0.symm hg⟩
      rw [h1]
      apply fin_list_eq_of_pairwise_lt
      · exact pairwise_lt_filter_finRange_val _ _
      · exact List.pairwise_singleton _ _
      · intro x; simp
    simp only [Function.comp_def]
    rw [hfilt]
    simp [priceIx_load_val]

theorem expectedPrimalRow_slack {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (e : Fin I.m) :
    expectedPrimalRow c nG (coordIx c (.inr (.inl e))) =
      expectedCutRow c nG (I.m + e.val) := by
  unfold expectedPrimalRow PrimalTable.rowKeys
  rw [finRange_p_eq_map_append c, List.filter_append, List.map_append]
  have h2 : (((List.finRange I.J).map fun l => priceIx c (.inr l)).filter fun j =>
      decide (c.saddle.M (coordIx c (.inr (.inl e))) j ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hj
    simp [(M_load_pure c hM l).2.1 e]
  rw [h2, List.map_nil, List.append_nil]
  have h := cutPart_of_rowKeys c nG (I.m + e.val) (by omega)
  have hnot : ¬(I.m + e.val < I.m) := by omega
  have hsub : I.m + e.val - I.m = e.val := by omega
  simpa [hnot, hsub] using h

theorem expectedPrimalRow_load {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (l : Fin I.J) :
    expectedPrimalRow c nG (coordIx c (.inr (.inr l))) =
      [(c.cuts.length + l.val, (nG / 4, 0))] := by
  unfold expectedPrimalRow PrimalTable.rowKeys
  rw [finRange_p_eq_map_append c, List.filter_append, List.map_append]
  have h1 : (((List.finRange c.cuts.length).map fun kk => priceIx c (.inl kk)).filter fun j =>
      decide (c.saddle.M (coordIx c (.inr (.inr l))) j ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨kk, _, rfl⟩ := List.mem_map.mp hj
    simp [M_cut_load_zero c hM kk l]
  rw [h1, List.map_nil, List.nil_append, List.filter_map, List.map_map]
  have hfilt : (List.finRange I.J).filter (fun l' =>
      decide (c.saddle.M (coordIx c (.inr (.inr l))) (priceIx c (.inr l')) ≠ 0)) = [l] := by
    have heq : (List.finRange I.J).filter (fun l' =>
        decide (c.saddle.M (coordIx c (.inr (.inr l))) (priceIx c (.inr l')) ≠ 0)) =
        (List.finRange I.J).filter (fun l' => decide (l' = l)) := by
      apply List.filter_congr
      intro l' _
      have hml := (M_load_pure c hM l').2.2 l
      rw [hml]
      by_cases hll : l = l'
      · rw [if_pos hll]; simp [hll]
      · rw [if_neg hll]; simp [Ne.symm hll]
    rw [heq]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  simp only [Function.comp_def]
  rw [hfilt]
  simp only [List.map_cons, List.map_nil, priceIx_load_val]
  have hml := (M_load_pure c hM l).2.2 l
  rw [if_pos rfl] at hml
  rw [hml, truncateReal_quarter]

/-! ## Step 2: `Incident.columns` and `IncidentWords.tableOf` formulas -/

theorem tableOf_singleton_rows (cols : List Incident.Column) (r : Incident.Column → Incident.Row)
    (hsingle : ∀ col ∈ cols, col.2.2 = [r col]) :
    (IncidentWords.tableOf cols).1 = cols.map (fun col => (col.1, col.2.1)) ∧
    (IncidentWords.tableOf cols).2.1 = (List.range cols.length).map (· + 1) ∧
    (IncidentWords.tableOf cols).2.2 = cols.map r := by
  refine ⟨rfl, ?_, ?_⟩
  · have hends : ∀ (b : ℕ) (cs : List Incident.Column),
        (∀ col ∈ cs, col.2.2 = [r col]) →
        Segments.endsFrom b (cs.map fun c => c.2.2) =
          (List.range cs.length).map (fun i => b + i + 1) := by
      intro b cs
      induction cs generalizing b with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro h
        have hc := h c List.mem_cons_self
        have hrest := ih (b + 1) (fun x hx => h x (List.mem_cons_of_mem c hx))
        simp only [List.map_cons, Segments.endsFrom, hc, List.length_cons, List.length_nil,
          Nat.zero_add]
        rw [hrest]
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          cases i with
          | zero => simp
          | succ i => simp; omega
    unfold IncidentWords.tableOf Segments.encode
    dsimp only
    rw [hends 0 cols hsingle]
    simp
  · unfold IncidentWords.tableOf Segments.encode
    dsimp only
    induction cols with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, hsingle c (List.mem_cons_self),
        List.singleton_append]
      exact congrArg (r c :: ·) (ih fun x hx => hsingle x (List.mem_cons_of_mem c hx))

theorem incident_flow_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (e : Fin I.m) :
    let i := blockIx c (.inl e)
    let a := coordIx c (.inl e)
    Incident.columns c.saddle nG i (slotsBy c.saddle (ascSize c) (ascOrder c) i) =
      (expectedPrimalRow c nG a).map fun p => (p.1, valMag p.2, [(a.val, 0, p.2)]) := by
  intro i a
  have hfib_iff : ∀ b : Fin c.saddle.N, c.saddle.blk b = i ↔ b = a := by
    intro b
    obtain ⟨x, rfl⟩ := exists_coordIx c b
    rw [hblk x, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
    rcases x with e' | e' | l <;> simp [blkOf]
  have hmBlock : ∀ j : Fin c.saddle.p, c.saddle.mBlock i j = |c.saddle.M a j| := by
    intro j
    unfold SaddleSystem.mBlock
    have hfilt : (univ.filter fun b => c.saddle.blk b = i) = {a} := by
      ext b; simp [hfib_iff]
    rw [hfilt, Finset.sum_singleton]
  have hbmass : ∀ j : Fin c.saddle.p,
      blockGridMass c.saddle nG i j = valMag (truncateReal nG (c.saddle.M a j)) := by
    intro j
    unfold blockGridMass
    have hfilt : (univ.filter fun b => c.saddle.blk b = i) = {a} := by
      ext b; simp [hfib_iff]
    rw [hfilt, Finset.sum_singleton, valMag_truncateReal]
  have hsupp : Incident.support c.saddle i = PrimalTable.rowKeys c.saddle a := by
    unfold Incident.support PrimalTable.rowKeys
    apply List.filter_congr
    intro j _
    simp [hmBlock j]
  unfold Incident.columns expectedPrimalRow
  rw [hsupp, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hMne : c.saddle.M a j ≠ 0 := by
    simpa [PrimalTable.rowKeys] using hj
  have hrowSupp : Incident.rowSupport c.saddle i j = [a] := by
    unfold Incident.rowSupport
    have hfilt : (List.finRange c.saddle.N).filter (fun b => decide (c.saddle.blk b = i ∧ c.saddle.M b j ≠ 0)) =
        (List.finRange c.saddle.N).filter (fun b => decide (b = a)) := by
      apply List.filter_congr
      intro b _
      simp only [hfib_iff, decide_eq_decide]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hMne⟩
    rw [hfilt]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  have hslot0 : slotsBy c.saddle (ascSize c) (ascOrder c) i a = 0 := by
    unfold slotsBy
    rw [dif_pos ((hfib_iff a).mpr rfl)]
    have h1 : ascSize c i = 1 := (fiber_flow c hblk e).1
    have hlt := (ascOrder c i ⟨a, (hfib_iff a).mpr rfl⟩).isLt
    omega
  unfold Incident.column
  dsimp only [Function.comp_def]
  rw [hbmass j, hrowSupp]
  simp [hslot0]

theorem incident_slack_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (e : Fin I.m) :
    let i := blockIx c (.inr (.inl e))
    let a := coordIx c (.inr (.inl e))
    Incident.columns c.saddle nG i (slotsBy c.saddle (ascSize c) (ascOrder c) i) =
      (expectedPrimalRow c nG a).map fun p => (p.1, valMag p.2, [(a.val, 0, p.2)]) := by
  intro i a
  have hfib_iff : ∀ b : Fin c.saddle.N, c.saddle.blk b = i ↔ b = a := by
    intro b
    obtain ⟨x, rfl⟩ := exists_coordIx c b
    rw [hblk x, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
    rcases x with e' | e' | l <;> simp [blkOf]
  have hmBlock : ∀ j : Fin c.saddle.p, c.saddle.mBlock i j = |c.saddle.M a j| := by
    intro j
    unfold SaddleSystem.mBlock
    have hfilt : (univ.filter fun b => c.saddle.blk b = i) = {a} := by
      ext b; simp [hfib_iff]
    rw [hfilt, Finset.sum_singleton]
  have hbmass : ∀ j : Fin c.saddle.p,
      blockGridMass c.saddle nG i j = valMag (truncateReal nG (c.saddle.M a j)) := by
    intro j
    unfold blockGridMass
    have hfilt : (univ.filter fun b => c.saddle.blk b = i) = {a} := by
      ext b; simp [hfib_iff]
    rw [hfilt, Finset.sum_singleton, valMag_truncateReal]
  have hsupp : Incident.support c.saddle i = PrimalTable.rowKeys c.saddle a := by
    unfold Incident.support PrimalTable.rowKeys
    apply List.filter_congr
    intro j _
    simp [hmBlock j]
  unfold Incident.columns expectedPrimalRow
  rw [hsupp, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hMne : c.saddle.M a j ≠ 0 := by
    simpa [PrimalTable.rowKeys] using hj
  have hrowSupp : Incident.rowSupport c.saddle i j = [a] := by
    unfold Incident.rowSupport
    have hfilt : (List.finRange c.saddle.N).filter (fun b => decide (c.saddle.blk b = i ∧ c.saddle.M b j ≠ 0)) =
        (List.finRange c.saddle.N).filter (fun b => decide (b = a)) := by
      apply List.filter_congr
      intro b _
      simp only [hfib_iff, decide_eq_decide]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, hMne⟩
    rw [hfilt]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  have hslot0 : slotsBy c.saddle (ascSize c) (ascOrder c) i a = 0 := by
    unfold slotsBy
    rw [dif_pos ((hfib_iff a).mpr rfl)]
    have h1 : ascSize c i = 1 := (fiber_slack c hblk e).1
    have hlt := (ascOrder c i ⟨a, (hfib_iff a).mpr rfl⟩).isLt
    omega
  unfold Incident.column
  dsimp only [Function.comp_def]
  rw [hbmass j, hrowSupp]
  simp [hslot0]

theorem incident_cost_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (B : Fin I.K) :
    let i := blockIx c (.inr (.inr B))
    Incident.columns c.saddle nG i (slotsBy c.saddle (ascSize c) (ascOrder c) i) =
      ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l =>
        (c.cuts.length + l.val, nG / 4,
          [(2 * I.m + l.val,
            slotsBy c.saddle (ascSize c) (ascOrder c) i (coordIx c (.inr (.inr l))),
            (nG / 4, 0))]) := by
  intro i
  have hfib_mem : ∀ b : Fin c.saddle.N,
      c.saddle.blk b = i ↔ ∃ l : Fin I.J, I.block l = B ∧ b = coordIx c (.inr (.inr l)) := by
    intro b
    obtain ⟨x, rfl⟩ := exists_coordIx c b
    rw [hblk x, (blockIx_bijective c).1.eq_iff]
    rcases x with e | e | l
    · simp only [blkOf, Sum.inr.injEq, reduceCtorEq, false_iff, not_exists, not_and]
      intro l _ heq; exact absurd ((coordIx_bijective c).1 heq) (by simp)
    · simp only [blkOf, Sum.inr.injEq, reduceCtorEq, false_iff, not_exists, not_and]
      intro l _ heq; exact absurd ((coordIx_bijective c).1 heq) (by simp)
    · simp only [blkOf, Sum.inr.injEq]
      constructor
      · intro hB; exact ⟨l, hB, rfl⟩
      · rintro ⟨l', hl', heq⟩
        have := Sum.inr.inj (Sum.inr.inj ((coordIx_bijective c).1 heq))
        subst this; exact hl'
  have hmBlock_cut : ∀ kk : Fin c.cuts.length, c.saddle.mBlock i (priceIx c (.inl kk)) = 0 := by
    intro kk
    unfold SaddleSystem.mBlock
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨l, _, rfl⟩ := (hfib_mem b).mp (mem_filter.mp hb).2
    rw [M_cut_load_zero c hM kk l, abs_zero]
  have hmBlock_load : ∀ l : Fin I.J,
      c.saddle.mBlock i (priceIx c (.inr l)) = if I.block l = B then 1 / 4 else 0 := by
    intro l
    unfold SaddleSystem.mBlock
    by_cases hB : I.block l = B
    · rw [if_pos hB]
      have hsing : ∀ b ∈ univ.filter (fun b => c.saddle.blk b = i),
          b ≠ coordIx c (.inr (.inr l)) → |c.saddle.M b (priceIx c (.inr l))| = 0 := by
        intro b hb hne
        obtain ⟨l', _, rfl⟩ := (hfib_mem b).mp (mem_filter.mp hb).2
        have hne' : l' ≠ l := fun h => hne (by subst h; rfl)
        rw [(M_load_pure c hM l).2.2 l', if_neg hne', abs_zero]
      rw [Finset.sum_eq_single (coordIx c (.inr (.inr l))) hsing (by
        intro hnot
        exact absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_univ (coordIx c (.inr (.inr l))), (hfib_mem _).mpr ⟨l, hB, rfl⟩⟩) hnot)]
      rw [(M_load_pure c hM l).2.2 l, if_pos rfl, abs_of_pos (by norm_num)]
    · rw [if_neg hB]
      apply Finset.sum_eq_zero
      intro b hb
      obtain ⟨l', hl', rfl⟩ := (hfib_mem b).mp (mem_filter.mp hb).2
      have hne' : l' ≠ l := fun h => hB (h ▸ hl')
      rw [(M_load_pure c hM l).2.2 l', if_neg hne', abs_zero]
  have hsupp : Incident.support c.saddle i =
      ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l => priceIx c (.inr l) := by
    unfold Incident.support
    rw [finRange_p_eq_map_append c, List.filter_append]
    have h1 : (((List.finRange c.cuts.length).map fun kk => priceIx c (.inl kk)).filter fun j =>
        decide (c.saddle.mBlock i j ≠ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      obtain ⟨kk, _, rfl⟩ := List.mem_map.mp hj
      simp [hmBlock_cut kk]
    rw [h1, List.nil_append, List.filter_map]
    congr 1
    apply List.filter_congr
    intro l _
    dsimp only [Function.comp_def]
    rw [hmBlock_load l]
    by_cases hB : I.block l = B <;> simp [hB]
  unfold Incident.columns
  rw [hsupp, List.map_map]
  apply List.map_congr_left
  intro l hl
  have hlB : I.block l = B := by simpa using (List.mem_filter.mp hl).2
  unfold Incident.column
  dsimp only [Function.comp_def]
  have hbmass : blockGridMass c.saddle nG i (priceIx c (.inr l)) = nG / 4 := by
    unfold blockGridMass
    have hsing : ∀ b ∈ univ.filter (fun b => c.saddle.blk b = i),
        b ≠ coordIx c (.inr (.inr l)) →
        magnitude (truncateReal nG (c.saddle.M b (priceIx c (.inr l)))) = 0 := by
      intro b hb hne
      obtain ⟨l', _, rfl⟩ := (hfib_mem b).mp (mem_filter.mp hb).2
      have hne' : l' ≠ l := fun h => hne (by subst h; rfl)
      rw [(M_load_pure c hM l).2.2 l', if_neg hne']; simp [truncateReal, magnitude]
    rw [Finset.sum_eq_single (coordIx c (.inr (.inr l))) hsing (by
      intro hnot
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (coordIx c (.inr (.inr l))), (hfib_mem _).mpr ⟨l, hlB, rfl⟩⟩) hnot)]
    rw [(M_load_pure c hM l).2.2 l, if_pos rfl, magnitude_truncateReal_quarter]
  have hrowSupp : Incident.rowSupport c.saddle i (priceIx c (.inr l)) = [coordIx c (.inr (.inr l))] := by
    unfold Incident.rowSupport
    have hfilt : (List.finRange c.saddle.N).filter
        (fun b => decide (c.saddle.blk b = i ∧ c.saddle.M b (priceIx c (.inr l)) ≠ 0)) =
        (List.finRange c.saddle.N).filter (fun b => decide (b = coordIx c (.inr (.inr l)))) := by
      apply List.filter_congr
      intro b _
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨hb, hne⟩
        obtain ⟨l', _, rfl⟩ := (hfib_mem b).mp hb
        rw [(M_load_pure c hM l).2.2 l'] at hne
        by_cases hll : l' = l
        · subst hll; rfl
        · rw [if_neg hll] at hne; exact absurd rfl hne
      · rintro rfl
        refine ⟨(hfib_mem _).mpr ⟨l, hlB, rfl⟩, ?_⟩
        rw [(M_load_pure c hM l).2.2 l, if_pos rfl]; norm_num
    rw [hfilt]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  rw [priceIx_load_val, hbmass, hrowSupp]
  simp only [List.map_cons, List.map_nil, coordIx_load_val]
  have hml := (M_load_pure c hM l).2.2 l
  rw [if_pos rfl] at hml
  rw [hml, truncateReal_quarter, two_mul]

/-! ## Step 3: `fsFoldStep`, `loadTailStep`, and `buildPrimalAndGbt_spec` -/

private theorem endsFrom_eq_prefixEnds {α : Type} (b : ℕ) (rs : List (List α)) :
    Segments.endsFrom b rs = Segments.prefixEnds b (rs.map List.length) := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rest ih =>
    simp only [Segments.endsFrom, List.map_cons, Segments.prefixEnds, Kernel.scanResult]
    exact congrArg ((b + r.length) :: ·) (ih (b + r.length))

private theorem prefixEnds_getElem?_eq (base : ℕ) (cs : List ℕ) (i : ℕ) (hi : i < cs.length) :
    (Segments.prefixEnds base cs)[i]? = some (base + (cs.take (i + 1)).sum) := by
  induction cs generalizing base i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp [Segments.prefixEnds, Kernel.scanResult]
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [Segments.prefixEnds, Kernel.scanResult, Nat.add_assoc] using ih (base + a) i hi'

private theorem segStart_of_prefixEnds (cs : List ℕ) (k : ℕ) (hk : k ≤ cs.length) :
    segStart (Segments.prefixEnds 0 cs) k = (cs.take k).sum := by
  cases k with
  | zero => simp [segStart]
  | succ k =>
    unfold segStart Coordinates.read
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [prefixEnds_getElem?_eq 0 cs k (by omega), Option.getD_some, Nat.zero_add]

private theorem segLen_of_prefixEnds (cs : List ℕ) (k : ℕ) (hk : k < cs.length) :
    segLen (Segments.prefixEnds 0 cs) k = cs[k] := by
  unfold segLen
  rw [segStart_of_prefixEnds cs k (le_of_lt hk)]
  unfold Coordinates.read
  rw [prefixEnds_getElem?_eq 0 cs k hk, Option.getD_some, Nat.zero_add,
    List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
  omega

private theorem read_of_prefixEnds (cs : List ℕ) (k : ℕ) (hk : k < cs.length) :
    Coordinates.read (Segments.prefixEnds 0 cs) k = (cs.take (k + 1)).sum := by
  unfold Coordinates.read
  rw [prefixEnds_getElem?_eq 0 cs k hk, Option.getD_some, Nat.zero_add]

/-- Canonical flow+slack primal rows (list of length `2 * I.m`). -/
def fsRowsOf {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) : List (List Storage.Entry) :=
  (List.range (2 * I.m)).map fun a =>
    if h : a < I.m then expectedPrimalRow c nG (coordIx c (.inl ⟨a, h⟩))
    else if h2 : a < 2 * I.m then expectedPrimalRow c nG (coordIx c (.inr (.inl ⟨a - I.m, by omega⟩)))
    else []

/-- Flattened local ends for flow+slack blocks. -/
def fsLocEndsOf {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) : List ℕ :=
  ((fsRowsOf c nG).map fun row => (List.range row.length).map (· + 1)).flatten

/-- Flattened incident payload rows for flow+slack blocks. -/
def fsPayOf {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) : List Incident.Row :=
  ((List.range (2 * I.m)).map fun a =>
    ((fsRowsOf c nG).getD a []).map fun p => (a, 0, p.2)).flatten

set_option maxHeartbeats 600000 in
/-- Flow+slack 2-pointer merge fold specification. -/
theorem fsFold_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (edges : List (ℕ × ℕ × ℕ)) (cutRowEnds : List ℕ) (cutRowFlat : List (ℕ × Parts))
    (flowLoadVals : List Parts)
    (hedges : edges = List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hcre : cutRowEnds = Segments.prefixEnds 0
      (List.ofFn fun r : Fin (2 * I.m) => (expectedCutRow c nG r.val).length))
    (hcrf : cutRowFlat = (List.range (2 * I.m)).flatMap (expectedCutRow c nG))
    (hflv : ∀ e : Fin I.m, Coordinates.read flowLoadVals e.val =
      truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e)))))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a) :
    let cutNnz := cutRowFlat.length
    let nnz := cutNnz + I.m + I.J
    let ctx : FSFoldCtx := ((I.m, c.cuts.length), edges, cutRowEnds, cutRowFlat, flowLoadVals)
    let st0 : FSFoldState := ((0, 0, 0, 0),
      (Cuts.zeroNatList (3 * nnz), Cuts.zeroNatList (2 * nnz), Cuts.zeroNatList nnz,
       Cuts.zeroNatList (4 * nnz)))
    let st1 := (List.range (2 * I.m + cutNnz)).foldl (fsFoldStep ctx) st0
    st1.2.1.length = 3 * nnz ∧ st1.2.2.1.length = 2 * nnz ∧
    st1.2.2.2.1.length = nnz ∧ st1.2.2.2.2.length = 4 * nnz ∧
    ∃ (hfl : (fsRowsOf c nG).flatten.length = cutNnz + I.m)
      (hlo : (fsLocEndsOf c nG).length = cutNnz + I.m)
      (hpa : (fsPayOf c nG).length = cutNnz + I.m),
    ∀ p : ℕ, (hp : p < cutNnz + I.m) →
      (Coordinates.read st1.2.1 (3 * p),
        (Coordinates.read st1.2.1 (3 * p + 1), Coordinates.read st1.2.1 (3 * p + 2))) =
        (fsRowsOf c nG).flatten[p]'(by omega) ∧
      (Coordinates.read st1.2.2.1 (2 * p), Coordinates.read st1.2.2.1 (2 * p + 1)) =
        (((fsRowsOf c nG).flatten[p]'(by omega)).1, valMag ((fsRowsOf c nG).flatten[p]'(by omega)).2) ∧
      Coordinates.read st1.2.2.2.1 p = (fsLocEndsOf c nG)[p]'(by omega) ∧
      (Coordinates.read st1.2.2.2.2 (4 * p), Coordinates.read st1.2.2.2.2 (4 * p + 1),
        (Coordinates.read st1.2.2.2.2 (4 * p + 2), Coordinates.read st1.2.2.2.2 (4 * p + 3))) =
        (fsPayOf c nG)[p]'(by omega) := by
  intro cutNnz nnz ctx st0
  set cutLens : List ℕ := List.ofFn fun r : Fin (2 * I.m) => (expectedCutRow c nG r.val).length
  set fsRows := fsRowsOf c nG
  set fsFlat := (fsRowsOf c nG).flatten
  set fsLocEnds := fsLocEndsOf c nG
  set fsPay := fsPayOf c nG
  have hcl_len : cutLens.length = 2 * I.m := List.length_ofFn
  have hcutNnz_eq : cutNnz = cutLens.sum := by
    dsimp only [cutNnz]; rw [hcrf, List.length_flatMap]
    congr 1; apply List.ext_getElem <;> simp [cutLens]
  have hfsRow_at : ∀ a < 2 * I.m,
      fsRows.getD a [] =
        if h : a < I.m then
          expectedCutRow c nG a ++
            [(c.cuts.length + (I.group ⟨a, h⟩).val,
              truncateReal nG (c.saddle.M (coordIx c (.inl ⟨a, h⟩)) (priceIx c (.inr (I.group ⟨a, h⟩)))))]
        else expectedCutRow c nG a := by
    intro a ha
    have hlt : a < fsRows.length := by simp [fsRows, fsRowsOf, ha]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [fsRows, fsRowsOf, List.getElem_map, List.getElem_range]
    by_cases h1 : a < I.m
    · rw [dif_pos h1, dif_pos h1]; exact expectedPrimalRow_flow c nG hM ⟨a, h1⟩
    · rw [dif_neg h1, dif_pos ha, dif_neg h1]
      have := expectedPrimalRow_slack c nG hM ⟨a - I.m, by omega⟩
      rwa [show I.m + (a - I.m) = a by omega] at this
  have hfsRow_len : ∀ a < 2 * I.m,
      (fsRows.getD a []).length = (expectedCutRow c nG a).length + if a < I.m then 1 else 0 := by
    intro a ha
    rw [hfsRow_at a ha]
    by_cases h1 : a < I.m <;> simp [h1]
  have hfsFlat_len : fsFlat.length = cutNnz + I.m := by
    change fsRows.flatten.length = cutNnz + I.m
    rw [List.length_flatten, hcutNnz_eq]
    have h1 : (fsRows.map List.length).sum =
        ((List.range (2 * I.m)).map fun a => (expectedCutRow c nG a).length + if a < I.m then 1 else 0).sum := by
      congr 1
      apply List.ext_getElem
      · simp [fsRows, fsRowsOf]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hi : i < 2 * I.m := by simp [fsRows, fsRowsOf] at hi1; exact hi1
        have := hfsRow_len i hi
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fsRows, fsRowsOf, hi]),
          Option.getD_some] at this
    rw [h1]
    have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    rw [hsum_add]
    congr 1
    · congr 1; apply List.ext_getElem <;> simp [cutLens]
    · have hsp : List.range (2 * I.m) = List.range I.m ++ (List.range I.m).map (I.m + ·) := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          by_cases h : i < I.m
          · rw [List.getElem_append_left (by simp [h])]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hsp, List.map_append, List.sum_append, List.map_map]
      have hL : ((List.range I.m).map fun a => if a < I.m then 1 else 0) = List.replicate I.m 1 := by
        apply List.ext_getElem <;> simp
      have hR : ((List.range I.m).map ((fun a => if a < I.m then 1 else 0) ∘ (I.m + ·))) =
          List.replicate I.m 0 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
          rw [if_neg (by omega)]
      rw [hL, hR]; simp
  have hfsLoc_len : fsLocEnds.length = cutNnz + I.m := by
    rw [← hfsFlat_len]; unfold fsLocEnds fsLocEndsOf fsFlat
    rw [List.length_flatten, List.length_flatten, List.map_map]
    congr 1; apply List.map_congr_left; intro row _; simp
  have hfsPay_len : fsPay.length = cutNnz + I.m := by
    rw [← hfsFlat_len]; unfold fsPay fsPayOf fsFlat
    rw [List.length_flatten, List.length_flatten, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp [fsRowsOf]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.length_map]
      have hi : i < 2 * I.m := by simp at hi1; exact hi1
      have hlt_i : i < (fsRowsOf c nG).length := by simp [fsRowsOf, hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i, Option.getD_some]
  have hpref_fs : ∀ a ≤ 2 * I.m,
      (fsRows.take a).flatten.length = (cutLens.take a).sum + min a I.m := by
    intro a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have ha' : a < 2 * I.m := by omega
      rw [List.take_succ_eq_append_getElem (by simp [fsRows, fsRowsOf, ha']), List.flatten_append,
        List.length_append, ih (by omega),
        List.take_succ_eq_append_getElem (by simp [cutLens, ha']), List.sum_append,
        List.sum_singleton]
      have hlen_a := hfsRow_len a ha'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fsRows, fsRowsOf, ha']),
        Option.getD_some] at hlen_a
      simp only [List.flatten_singleton]
      rw [hlen_a]
      simp only [cutLens, List.getElem_ofFn]
      split_ifs <;> omega
  have hpref_cut : ∀ a ≤ 2 * I.m,
      ((List.range a).flatMap (expectedCutRow c nG)).length = (cutLens.take a).sum := by
    intro a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have ha' : a < 2 * I.m := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih (by omega),
        List.take_succ_eq_append_getElem (by simp [cutLens, ha']), List.sum_append,
        List.sum_singleton]
      simp [cutLens]
  have hcutRead : ∀ a < 2 * I.m, ∀ (k : ℕ) (hk : k < (expectedCutRow c nG a).length),
      Coordinates.read cutRowFlat ((cutLens.take a).sum + k) = (expectedCutRow c nG a)[k]'hk := by
    intro a ha k hk
    have hsp : cutRowFlat = ((List.range a).flatMap (expectedCutRow c nG)) ++
        expectedCutRow c nG a ++ ((List.range (2 * I.m)).drop (a + 1)).flatMap (expectedCutRow c nG) := by
      rw [hcrf]
      have hr : List.range (2 * I.m) = List.range a ++ [a] ++ (List.range (2 * I.m)).drop (a + 1) := by
        conv_lhs =>
          rw [← List.take_append_drop (a + 1) (List.range (2 * I.m)),
            List.take_succ_eq_append_getElem (by simp [ha])]
        have htk : (List.range (2 * I.m)).take a = List.range a := by
          apply List.ext_getElem <;> simp; omega
        rw [htk, List.getElem_range]
      conv_lhs => rw [hr]
      simp [List.flatMap_append]
    have hplen := hpref_cut a (le_of_lt ha)
    have hlt : (cutLens.take a).sum + k < cutRowFlat.length := by
      rw [hsp, List.length_append, List.length_append, hplen]; omega
    simp only [Coordinates.read, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hget : cutRowFlat[(cutLens.take a).sum + k]'hlt = (expectedCutRow c nG a)[k]'hk := by
      simp only [hsp]
      rw [List.getElem_append_left (by rw [List.length_append, hplen]; omega),
        List.getElem_append_right (by rw [hplen]; omega)]
      simp [hplen]
    exact hget
  have hfs_get : ∀ a (ha : a < 2 * I.m) (k : ℕ) (hk : k < (fsRows.getD a []).length),
      let p := (cutLens.take a).sum + min a I.m + k
      have hp : p < cutNnz + I.m := by
        have hlen_a := hfsRow_len a ha
        have hle : (cutLens.take (a + 1)).sum ≤ cutLens.sum := by
          have := congrArg List.sum (List.take_append_drop (a + 1) cutLens)
          rw [List.sum_append] at this; omega
        rw [List.take_succ_eq_append_getElem (by rw [hcl_len]; omega), List.sum_append,
          List.sum_singleton] at hle
        have hcl_at : cutLens[a]'(by rw [hcl_len]; omega) = (expectedCutRow c nG a).length := by
          simp [cutLens]
        rw [hcl_at] at hle
        rw [hcutNnz_eq]; dsimp only [p]
        have hmin_le : min a I.m + (if a < I.m then 1 else 0) ≤ I.m := by
          by_cases h1 : a < I.m
          · rw [Nat.min_eq_left (le_of_lt h1), if_pos h1]; omega
          · rw [Nat.min_eq_right (by omega), if_neg h1]; omega
        omega
      fsFlat[p]'(by omega) = (fsRows.getD a [])[k]'hk ∧
      fsLocEnds[p]'(by omega) = k + 1 ∧
      fsPay[p]'(by omega) = (a, 0, ((fsRows.getD a [])[k]'hk).2) := by
    intro a ha k hk p hp
    have hge_congr : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ) (hi : i < l₁.length),
        l₁[i]'hi = l₂[i]'(h ▸ hi) := by
      rintro _ l₁ _ rfl _ _; rfl
    have ha_fs : a < fsRows.length := by simp [fsRows, fsRowsOf, ha]
    have hrow_eq : fsRows[a]'ha_fs = fsRows.getD a [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_fs]
    have hsp_rows : fsRows = fsRows.take a ++ [fsRows[a]'ha_fs] ++ fsRows.drop (a + 1) := by
      conv_lhs =>
        rw [← List.take_append_drop (a + 1) fsRows,
          List.take_succ_eq_append_getElem ha_fs]
    have hplen := hpref_fs a (le_of_lt ha)
    refine ⟨?_, ?_, ?_⟩
    · have hsp : fsFlat = (fsRows.take a).flatten ++ fsRows[a]'ha_fs ++ (fsRows.drop (a + 1)).flatten := by
        change fsRows.flatten = _
        conv_lhs => rw [hsp_rows]
        rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
      have hge_idx : ∀ {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length),
          l[i]'hi = l[j]'(h ▸ hi) := by
        rintro _ _ _ _ rfl _; rfl
      rw [hge_congr hsp p (by omega),
        List.getElem_append_left (by rw [List.length_append, hplen, hrow_eq]; omega),
        List.getElem_append_right (by rw [hplen]; omega)]
      have hsub : p - (fsRows.take a).flatten.length = k := by rw [hplen]; dsimp only [p]; omega
      rw [hge_idx hsub _]
      exact hge_congr hrow_eq k _
    · have hsp : fsLocEnds =
          ((fsRows.take a).map fun row => (List.range row.length).map (· + 1)).flatten ++
          (List.range (fsRows[a]'ha_fs).length).map (· + 1) ++
          ((fsRows.drop (a + 1)).map fun row => (List.range row.length).map (· + 1)).flatten := by
        change (fsRows.map fun row => (List.range row.length).map (· + 1)).flatten = _
        conv_lhs => rw [hsp_rows]
        rw [List.map_append, List.map_append, List.map_singleton,
          List.flatten_append, List.flatten_append, List.flatten_singleton]
      have hplen2 : ((fsRows.take a).map fun row => (List.range row.length).map (· + 1)).flatten.length =
          (cutLens.take a).sum + min a I.m := by
        rw [← hplen, List.length_flatten, List.length_flatten, List.map_map]
        congr 1; apply List.map_congr_left; intro row _; simp
      rw [hge_congr hsp p (by omega),
        List.getElem_append_left (by rw [List.length_append, hplen2, List.length_map, List.length_range, hrow_eq]; omega),
        List.getElem_append_right (by rw [hplen2]; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [hplen2]; dsimp only [p]; omega
    · set payRows := (List.range (2 * I.m)).map fun b => (fsRows.getD b []).map fun q => (b, 0, q.2)
      have ha_p : a < payRows.length := by simp [payRows, ha]
      have hsp_p : payRows = payRows.take a ++ [payRows[a]'ha_p] ++ payRows.drop (a + 1) := by
        conv_lhs =>
          rw [← List.take_append_drop (a + 1) payRows, List.take_succ_eq_append_getElem ha_p]
      have hsp : fsPay = (payRows.take a).flatten ++ payRows[a]'ha_p ++ (payRows.drop (a + 1)).flatten := by
        change payRows.flatten = _
        conv_lhs => rw [hsp_p]
        rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
      have hplen3 : (payRows.take a).flatten.length = (cutLens.take a).sum + min a I.m := by
        rw [← hplen, List.length_flatten, List.length_flatten]
        congr 1
        apply List.ext_getElem
        · simp [payRows, fsRows, fsRowsOf, Nat.min_eq_left (le_of_lt ha)]
        · intro i hi1 hi2
          have hi : i < a := by simp [payRows, Nat.min_eq_left (le_of_lt ha)] at hi1; exact hi1
          simp only [List.getElem_map, List.getElem_take, payRows, List.getElem_range, List.length_map]
          have hlt_i : i < fsRows.length := by simp [fsRows, fsRowsOf]; omega
          have hget : fsRows.getD i [] = fsRows[i]'hlt_i := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i, Option.getD_some]
          rw [hget]
      have hpa_len : (payRows[a]'ha_p).length = (fsRows.getD a []).length := by simp [payRows]
      have hge_idx : ∀ {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length),
          l[i]'hi = l[j]'(h ▸ hi) := by
        rintro _ _ _ _ rfl _; rfl
      rw [hge_congr hsp p (by omega),
        List.getElem_append_left (by rw [List.length_append, hplen3, hpa_len]; omega),
        List.getElem_append_right (by rw [hplen3]; omega)]
      have hsub : p - (payRows.take a).flatten.length = k := by rw [hplen3]; dsimp only [p]; omega
      rw [hge_idx hsub _]
      simp [payRows]
  have hfold : ∀ t ≤ 2 * I.m + cutNnz,
      let st := (List.range t).foldl (fsFoldStep ctx) st0
      st.1.1 + st.1.2.1 = t ∧
      st.1.2.2.1 = st.1.2.1 + min st.1.1 I.m ∧
      st.1.1 ≤ 2 * I.m ∧
      st.1.2.1 ≤ cutNnz ∧
      (∀ ha : st.1.1 < 2 * I.m,
        (cutLens.take st.1.1).sum ≤ st.1.2.1 ∧
        st.1.2.1 ≤ (cutLens.take (st.1.1 + 1)).sum ∧
        st.1.2.2.2 = st.1.2.1 - (cutLens.take st.1.1).sum) ∧
      (st.1.1 = 2 * I.m → st.1.2.1 = cutNnz) ∧
      st.2.1.length = 3 * nnz ∧ st.2.2.1.length = 2 * nnz ∧
      st.2.2.2.1.length = nnz ∧ st.2.2.2.2.length = 4 * nnz ∧
      ∀ p : ℕ, (hp : p < st.1.2.2.1) → (hp' : p < cutNnz + I.m) →
        (Coordinates.read st.2.1 (3 * p),
          (Coordinates.read st.2.1 (3 * p + 1), Coordinates.read st.2.1 (3 * p + 2))) =
          fsFlat[p]'(by omega) ∧
        (Coordinates.read st.2.2.1 (2 * p), Coordinates.read st.2.2.1 (2 * p + 1)) =
          ((fsFlat[p]'(by omega)).1, valMag (fsFlat[p]'(by omega)).2) ∧
        Coordinates.read st.2.2.2.1 p = fsLocEnds[p]'(by omega) ∧
        (Coordinates.read st.2.2.2.2 (4 * p), Coordinates.read st.2.2.2.2 (4 * p + 1),
          (Coordinates.read st.2.2.2.2 (4 * p + 2), Coordinates.read st.2.2.2.2 (4 * p + 3))) =
          fsPay[p]'(by omega) := by
    intro t
    induction t with
    | zero =>
      intro _
      dsimp only [List.range_zero, List.foldl_nil, st0]
      refine ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩,
        fun h0 => by
          have : I.m = 0 := by omega
          rw [hcutNnz_eq]; simp [cutLens, this],
        by simp [Cuts.zeroNatList], by simp [Cuts.zeroNatList],
        by simp [Cuts.zeroNatList], by simp [Cuts.zeroNatList],
        fun p hp _ => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hsum, hout, ha_le, hpos_le, hwin, hdone, hl1, hl2, hl3, hl4, hent⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (fsFoldStep ctx) st0
      unfold fsFoldStep
      dsimp only [ctx]
      by_cases hcond : cur.1.1 < 2 * I.m ∧ cur.1.2.1 = Coordinates.read cutRowEnds cur.1.1
      · rw [if_pos hcond]
        have ha_lt := hcond.1
        have hread_end : Coordinates.read cutRowEnds cur.1.1 = (cutLens.take (cur.1.1 + 1)).sum := by
          rw [hcre]; exact read_of_prefixEnds cutLens cur.1.1 (by omega)
        have hpos_eq : cur.1.2.1 = (cutLens.take (cur.1.1 + 1)).sum := hcond.2.trans hread_end
        obtain ⟨hst_le, _, hloc_eq⟩ := hwin ha_lt
        have hloc_full : cur.1.2.2.2 = (expectedCutRow c nG cur.1.1).length := by
          rw [hloc_eq, hpos_eq, List.take_succ_eq_append_getElem (by omega), List.sum_append,
            List.sum_singleton]
          simp [cutLens]
        have hnext_win : ∀ ha' : cur.1.1 + 1 < 2 * I.m,
            (cutLens.take (cur.1.1 + 1)).sum ≤ cur.1.2.1 ∧
            cur.1.2.1 ≤ (cutLens.take (cur.1.1 + 1 + 1)).sum ∧
            0 = cur.1.2.1 - (cutLens.take (cur.1.1 + 1)).sum := by
          intro ha'
          refine ⟨by omega, ?_, by omega⟩
          rw [List.take_succ_eq_append_getElem (by rw [hcl_len]; omega), List.sum_append,
            List.sum_singleton, ← hpos_eq]; omega
        have hnext_done : cur.1.1 + 1 = 2 * I.m → cur.1.2.1 = cutNnz := by
          intro h2m
          rw [hpos_eq, h2m, hcutNnz_eq, List.take_of_length_le (by omega)]
        by_cases hfl : cur.1.1 < I.m
        · rw [if_pos hfl]
          dsimp only
          set ef : Fin I.m := ⟨cur.1.1, hfl⟩
          set col := c.cuts.length + (I.group ef).val
          set val := truncateReal nG (c.saddle.M (coordIx c (.inl ef)) (priceIx c (.inr (I.group ef))))
          have hcol_eq : c.cuts.length + (Coordinates.read edges cur.1.1).2.2 = col := by
            simp [hedges, Coordinates.read, hfl, col, ef]
          have hval_eq : Coordinates.read flowLoadVals cur.1.1 = val := hflv ef
          have hget_at := hfs_get cur.1.1 ha_lt (expectedCutRow c nG cur.1.1).length (by
            rw [hfsRow_len cur.1.1 ha_lt, if_pos hfl]; omega)
          have hout_eq : cur.1.2.2.1 =
              (cutLens.take cur.1.1).sum + min cur.1.1 I.m + (expectedCutRow c nG cur.1.1).length := by
            rw [hout, hpos_eq, List.take_succ_eq_append_getElem (by rw [hcl_len]; omega), List.sum_append,
              List.sum_singleton]
            have hcl_at : cutLens[cur.1.1]'(by rw [hcl_len]; omega) = (expectedCutRow c nG cur.1.1).length := by
              simp [cutLens]
            rw [hcl_at]; omega
          have hrow_last : (fsRows.getD cur.1.1 [])[(expectedCutRow c nG cur.1.1).length]'(by
              rw [hfsRow_len cur.1.1 ha_lt, if_pos hfl]; omega) = (col, val) := by
            have hrr := hfsRow_at cur.1.1 ha_lt
            rw [dif_pos hfl] at hrr
            have hget := List.getElem_of_eq hrr (i := (expectedCutRow c nG cur.1.1).length)
              (by rw [hfsRow_len cur.1.1 ha_lt, if_pos hfl]; omega)
            rw [hget, List.getElem_append_right le_rfl]
            simp [col, val, ef]
          have hout_lt_nnz : cur.1.2.2.1 < nnz := by
            have hle : (cutLens.take (cur.1.1 + 1)).sum ≤ cutLens.sum := by
              have := congrArg List.sum (List.take_append_drop (cur.1.1 + 1) cutLens)
              rw [List.sum_append] at this; omega
            dsimp only [nnz]; omega
          have hge_idx : ∀ {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length),
              l[i]'hi = l[j]'(h ▸ hi) := by
            rintro _ _ _ _ rfl _; rfl
          refine ⟨by omega, by omega, by omega, hpos_le, hnext_win, hnext_done,
            by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4], fun p hp hp' => ?_⟩
          by_cases hp0 : p < cur.1.2.2.1
          · have hne : cur.1.2.2.1 ≠ p := by omega
            rw [read3_set_ne _ _ _ _ _ _ hne, read2_set_ne _ _ _ _ _ hne,
              read4_set_ne _ _ _ _ _ _ _ hne]
            have h3 : Coordinates.read (cur.2.2.2.1.set cur.1.2.2.1 (cur.1.2.2.2 + 1)) p =
                Coordinates.read cur.2.2.2.1 p := by
              simp only [Coordinates.read, List.getElem?_set_ne hne]
            rw [h3]
            exact hent p hp0 hp'
          · have hpeq : p = cur.1.2.2.1 := by omega
            subst hpeq
            rw [hcol_eq, hval_eq, hloc_full]
            have hf1 : fsFlat[cur.1.2.2.1]'(by omega) = (col, val) :=
              (hge_idx hout_eq (by omega)).trans (hget_at.1.trans hrow_last)
            have hf2 : fsLocEnds[cur.1.2.2.1]'(by omega) = (expectedCutRow c nG cur.1.1).length + 1 :=
              (hge_idx hout_eq (by omega)).trans hget_at.2.1
            have hf3 : fsPay[cur.1.2.2.1]'(by omega) = (cur.1.1, 0, val) := by
              rw [hge_idx hout_eq (by omega), hget_at.2.2, hrow_last]
            rw [hf1, hf2, hf3,
              read3_set_self _ _ _ _ _ (by omega),
              read2_set_self _ _ _ _ (by omega),
              read4_set_self _ _ _ _ _ _ (by omega)]
            refine ⟨rfl, rfl, ?_, rfl⟩
            simp only [Coordinates.read,
              List.getElem?_set_self (by omega : cur.1.2.2.1 < cur.2.2.2.1.length), Option.getD_some]
        · rw [if_neg hfl]
          dsimp only
          exact ⟨by omega, by omega, by omega, hpos_le, hnext_win, hnext_done,
            hl1, hl2, hl3, hl4, hent⟩
      · rw [if_neg hcond]
        dsimp only
        have ha_lt : cur.1.1 < 2 * I.m := by
          by_contra h
          have heq : cur.1.1 = 2 * I.m := by omega
          have := hdone heq; omega
        obtain ⟨hst_le, hend_le, hloc_eq⟩ := hwin ha_lt
        have hread_end : Coordinates.read cutRowEnds cur.1.1 = (cutLens.take (cur.1.1 + 1)).sum := by
          rw [hcre]; exact read_of_prefixEnds cutLens cur.1.1 (by omega)
        have hpos_lt_end : cur.1.2.1 < (cutLens.take (cur.1.1 + 1)).sum := by
          have : cur.1.2.1 ≠ Coordinates.read cutRowEnds cur.1.1 := fun h => hcond ⟨ha_lt, h⟩
          omega
        set k := cur.1.2.1 - (cutLens.take cur.1.1).sum
        have hk_lt_cut : k < (expectedCutRow c nG cur.1.1).length := by
          have htk := List.take_succ_eq_append_getElem (l := cutLens) (i := cur.1.1) (by omega)
          rw [htk, List.sum_append, List.sum_singleton] at hpos_lt_end
          have hcl_at : cutLens[cur.1.1]'(by omega) = (expectedCutRow c nG cur.1.1).length := by
            simp [cutLens]
          rw [hcl_at] at hpos_lt_end
          omega
        have hpos_lt_cutNnz : cur.1.2.1 < cutNnz := by
          have hle : (cutLens.take (cur.1.1 + 1)).sum ≤ cutLens.sum := by
            have := congrArg List.sum (List.take_append_drop (cur.1.1 + 1) cutLens)
            rw [List.sum_append] at this; omega
          omega
        have hout_lt_nnz : cur.1.2.2.1 < nnz := by dsimp only [nnz]; omega
        have hcut_entry : Coordinates.read cutRowFlat cur.1.2.1 = (expectedCutRow c nG cur.1.1)[k]'hk_lt_cut := by
          have hadd : (cutLens.take cur.1.1).sum + k = cur.1.2.1 := by omega
          rw [← hadd]
          exact hcutRead cur.1.1 ha_lt k hk_lt_cut
        have hk_lt_row : k < (fsRows.getD cur.1.1 []).length := by
          rw [hfsRow_len cur.1.1 ha_lt]; split_ifs <;> omega
        have hrow_at_k : (fsRows.getD cur.1.1 [])[k]'hk_lt_row =
            (expectedCutRow c nG cur.1.1)[k]'hk_lt_cut := by
          have hrr := hfsRow_at cur.1.1 ha_lt
          have hget := List.getElem_of_eq hrr hk_lt_row
          rw [hget]
          by_cases hfl : cur.1.1 < I.m
          · simp only [dif_pos hfl]; rw [List.getElem_append_left hk_lt_cut]
          · simp only [dif_neg hfl]
        have hget_at := hfs_get cur.1.1 ha_lt k hk_lt_row
        have hout_eq : cur.1.2.2.1 = (cutLens.take cur.1.1).sum + min cur.1.1 I.m + k := by omega
        have hge_idx : ∀ {α : Type} {l : List α} {i j : ℕ} (h : i = j) (hi : i < l.length),
            l[i]'hi = l[j]'(h ▸ hi) := by
          rintro _ _ _ _ rfl _; rfl
        refine ⟨by omega, by omega, ha_lt.le, by omega,
          fun _ => ⟨by omega, by omega, by omega⟩, fun h => by omega,
          by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4], fun p hp hp' => ?_⟩
        by_cases hp0 : p < cur.1.2.2.1
        · have hne : cur.1.2.2.1 ≠ p := by omega
          rw [read3_set_ne _ _ _ _ _ _ hne, read2_set_ne _ _ _ _ _ hne,
            read4_set_ne _ _ _ _ _ _ _ hne]
          have h3 : Coordinates.read (cur.2.2.2.1.set cur.1.2.2.1 (cur.1.2.2.2 + 1)) p =
              Coordinates.read cur.2.2.2.1 p := by
            simp only [Coordinates.read, List.getElem?_set_ne hne]
          rw [h3]
          exact hent p hp0 hp'
        · have hpeq : p = cur.1.2.2.1 := by omega
          subst hpeq
          rw [hcut_entry, hloc_eq]
          set ent := (expectedCutRow c nG cur.1.1)[k]'hk_lt_cut
          have hf1 : fsFlat[cur.1.2.2.1]'(by omega) = ent :=
            (hge_idx hout_eq (by omega)).trans (hget_at.1.trans hrow_at_k)
          have hf2 : fsLocEnds[cur.1.2.2.1]'(by omega) = k + 1 :=
            (hge_idx hout_eq (by omega)).trans hget_at.2.1
          have hf3 : fsPay[cur.1.2.2.1]'(by omega) = (cur.1.1, 0, ent.2) := by
            rw [hge_idx hout_eq (by omega), hget_at.2.2, hrow_at_k]
          rw [hf1, hf2, hf3,
            read3_set_self _ _ _ _ _ (by omega),
            read2_set_self _ _ _ _ (by omega),
            read4_set_self _ _ _ _ _ _ (by omega)]
          refine ⟨rfl, rfl, ?_, rfl⟩
          simp only [Coordinates.read,
            List.getElem?_set_self (by omega : cur.1.2.2.1 < cur.2.2.2.1.length), Option.getD_some]
  have hfin := hfold (2 * I.m + cutNnz) le_rfl
  generalize hst1 : (List.range (2 * I.m + cutNnz)).foldl (fsFoldStep ctx) st0 = st1 at hfin ⊢
  obtain ⟨hsum, hout, ha_le, hpos_le, _, _, hl1, hl2, hl3, hl4, hent⟩ := hfin
  have ha_eq : st1.1.1 = 2 * I.m := by omega
  have hpos_eq : st1.1.2.1 = cutNnz := by omega
  have hout_eq : st1.1.2.2.1 = cutNnz + I.m := by
    rw [hout, ha_eq, hpos_eq]; omega
  refine ⟨hl1, hl2, hl3, hl4, hfsFlat_len, hfsLoc_len, hfsPay_len, fun p hp => ?_⟩
  exact hent p (by omega) hp

/-- Load tail fold specification: preserves `< baseOut` and fills `baseOut + r` for `r < J`. -/
theorem loadTailFold_spec (m J L nG baseOut : ℕ) (blockLoads loadSlot : List ℕ)
    (st1 : LoadTailState)
    (hl1 : st1.1.length = 3 * (baseOut + J))
    (hl2 : st1.2.1.length = 2 * (baseOut + J))
    (hl3 : st1.2.2.1.length = baseOut + J)
    (hl4 : st1.2.2.2.length = 4 * (baseOut + J)) :
    let ctx : LoadTailCtx := ((m, J, L, nG, baseOut), blockLoads, loadSlot)
    let st2 := (List.range J).foldl (loadTailStep ctx) st1
    st2.1.length = 3 * (baseOut + J) ∧ st2.2.1.length = 2 * (baseOut + J) ∧
    st2.2.2.1.length = baseOut + J ∧ st2.2.2.2.length = 4 * (baseOut + J) ∧
    (∀ p < baseOut,
      (Coordinates.read st2.1 (3 * p), (Coordinates.read st2.1 (3 * p + 1), Coordinates.read st2.1 (3 * p + 2))) =
        (Coordinates.read st1.1 (3 * p), (Coordinates.read st1.1 (3 * p + 1), Coordinates.read st1.1 (3 * p + 2))) ∧
      (Coordinates.read st2.2.1 (2 * p), Coordinates.read st2.2.1 (2 * p + 1)) =
        (Coordinates.read st1.2.1 (2 * p), Coordinates.read st1.2.1 (2 * p + 1)) ∧
      Coordinates.read st2.2.2.1 p = Coordinates.read st1.2.2.1 p ∧
      (Coordinates.read st2.2.2.2 (4 * p), Coordinates.read st2.2.2.2 (4 * p + 1),
        (Coordinates.read st2.2.2.2 (4 * p + 2), Coordinates.read st2.2.2.2 (4 * p + 3))) =
        (Coordinates.read st1.2.2.2 (4 * p), Coordinates.read st1.2.2.2 (4 * p + 1),
          (Coordinates.read st1.2.2.2 (4 * p + 2), Coordinates.read st1.2.2.2 (4 * p + 3)))) ∧
    (∀ r < J,
      let outPos := baseOut + r
      let l := Coordinates.read blockLoads r
      let sl := Coordinates.read loadSlot l
      (Coordinates.read st2.1 (3 * outPos), (Coordinates.read st2.1 (3 * outPos + 1), Coordinates.read st2.1 (3 * outPos + 2))) =
        (L + r, (nG / 4, 0)) ∧
      (Coordinates.read st2.2.1 (2 * outPos), Coordinates.read st2.2.1 (2 * outPos + 1)) =
        (L + l, nG / 4) ∧
      Coordinates.read st2.2.2.1 outPos = sl + 1 ∧
      (Coordinates.read st2.2.2.2 (4 * outPos), Coordinates.read st2.2.2.2 (4 * outPos + 1),
        (Coordinates.read st2.2.2.2 (4 * outPos + 2), Coordinates.read st2.2.2.2 (4 * outPos + 3))) =
        (2 * m + l, sl, (nG / 4, 0))) := by
  intro ctx
  have aux : ∀ k ≤ J,
      let st := (List.range k).foldl (loadTailStep ctx) st1
      st.1.length = 3 * (baseOut + J) ∧ st.2.1.length = 2 * (baseOut + J) ∧
      st.2.2.1.length = baseOut + J ∧ st.2.2.2.length = 4 * (baseOut + J) ∧
      (∀ p < baseOut,
        (Coordinates.read st.1 (3 * p), (Coordinates.read st.1 (3 * p + 1), Coordinates.read st.1 (3 * p + 2))) =
          (Coordinates.read st1.1 (3 * p), (Coordinates.read st1.1 (3 * p + 1), Coordinates.read st1.1 (3 * p + 2))) ∧
        (Coordinates.read st.2.1 (2 * p), Coordinates.read st.2.1 (2 * p + 1)) =
          (Coordinates.read st1.2.1 (2 * p), Coordinates.read st1.2.1 (2 * p + 1)) ∧
        Coordinates.read st.2.2.1 p = Coordinates.read st1.2.2.1 p ∧
        (Coordinates.read st.2.2.2 (4 * p), Coordinates.read st.2.2.2 (4 * p + 1),
          (Coordinates.read st.2.2.2 (4 * p + 2), Coordinates.read st.2.2.2 (4 * p + 3))) =
          (Coordinates.read st1.2.2.2 (4 * p), Coordinates.read st1.2.2.2 (4 * p + 1),
            (Coordinates.read st1.2.2.2 (4 * p + 2), Coordinates.read st1.2.2.2 (4 * p + 3)))) ∧
      (∀ r < k,
        let outPos := baseOut + r
        let l := Coordinates.read blockLoads r
        let sl := Coordinates.read loadSlot l
        (Coordinates.read st.1 (3 * outPos), (Coordinates.read st.1 (3 * outPos + 1), Coordinates.read st.1 (3 * outPos + 2))) =
          (L + r, (nG / 4, 0)) ∧
        (Coordinates.read st.2.1 (2 * outPos), Coordinates.read st.2.1 (2 * outPos + 1)) =
          (L + l, nG / 4) ∧
        Coordinates.read st.2.2.1 outPos = sl + 1 ∧
        (Coordinates.read st.2.2.2 (4 * outPos), Coordinates.read st.2.2.2 (4 * outPos + 1),
          (Coordinates.read st.2.2.2 (4 * outPos + 2), Coordinates.read st.2.2.2 (4 * outPos + 3))) =
          (2 * m + l, sl, (nG / 4, 0))) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hl1, hl2, hl3, hl4, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ hr => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3, h4, hpre, htail⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (loadTailStep ctx) st1
      unfold loadTailStep
      dsimp only [ctx]
      set pos := baseOut + k
      refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], fun p hp => ?_, fun r hr => ?_⟩
      · have hne : pos ≠ p := by omega
        rw [read3_set_ne _ _ _ _ _ _ hne, read2_set_ne _ _ _ _ _ hne,
          read4_set_ne _ _ _ _ _ _ _ hne]
        have s3 : Coordinates.read (cur.2.2.1.set pos (Coordinates.read loadSlot (Coordinates.read blockLoads k) + 1)) p =
            Coordinates.read cur.2.2.1 p := by
          simp only [Coordinates.read, List.getElem?_set_ne hne]
        rw [s3]
        exact hpre p hp
      · by_cases hr0 : r < k
        · set p := baseOut + r
          have hne : pos ≠ p := by omega
          change (Coordinates.read _ (3 * p), (Coordinates.read _ (3 * p + 1), Coordinates.read _ (3 * p + 2))) = _ ∧ _
          rw [read3_set_ne _ _ _ _ _ _ hne, read2_set_ne _ _ _ _ _ hne,
            read4_set_ne _ _ _ _ _ _ _ hne]
          have s3 : Coordinates.read (cur.2.2.1.set pos (Coordinates.read loadSlot (Coordinates.read blockLoads k) + 1)) p =
              Coordinates.read cur.2.2.1 p := by
            simp only [Coordinates.read, List.getElem?_set_ne hne]
          rw [s3]
          exact htail r hr0
        · have hreq : r = k := by omega
          subst hreq
          rw [read3_set_self _ _ _ _ _ (by omega),
            read2_set_self _ _ _ _ (by omega),
            read4_set_self _ _ _ _ _ _ (by omega)]
          refine ⟨rfl, rfl, ?_, rfl⟩
          change Coordinates.read (cur.2.2.1.set pos _) pos = _
          simp only [Coordinates.read,
            List.getElem?_set_self (by omega : pos < cur.2.2.1.length), Option.getD_some]
  exact aux J le_rfl

set_option maxHeartbeats 800000 in
/-- Master specification of `Tables.buildPrimalAndGbt`. -/
theorem buildPrimalAndGbt_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (x : PrimalGbtIn) (primalFn : Fin c.saddle.N → ℕ)
    (hdims : x.1.1 = I.m ∧ x.1.2.1 = I.J ∧ x.1.2.2.1 = I.K ∧ x.1.2.2.2.1 = c.cuts.length)
    (hedges : x.2.1 = List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hbEnds : x.2.2.1.1 = Segments.prefixEnds 0
      (List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B)))))
    (hbLoads : x.2.2.1.2.1 = ((List.finRange I.K).flatMap fun B =>
      ((List.finRange I.J).filter fun l => decide (I.block l = B)).map Fin.val))
    (hlSlot : ∀ l : Fin I.J, Coordinates.read x.2.2.1.2.2 l.val =
      slotsBy c.saddle (ascSize c) (ascOrder c) (blockIx c (.inr (.inr (I.block l))))
        (coordIx c (.inr (.inr l))))
    (hcre : x.2.2.2.1.1 = Segments.prefixEnds 0
      (List.ofFn fun r : Fin (2 * I.m) => (expectedCutRow c x.1.2.2.2.2 r.val).length))
    (hcrf : x.2.2.2.1.2.1 = (List.range (2 * I.m)).flatMap (expectedCutRow c x.1.2.2.2.2))
    (hflv : ∀ e : Fin I.m, Coordinates.read x.2.2.2.1.2.2 e.val =
      truncateReal x.1.2.2.2.2 (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e)))))
    (hprimal : ∀ a : Fin c.saddle.N, Coordinates.read x.2.2.2.2 a.val = primalFn a)
    (hmem : ∀ i, Words.Runtime.Setup.members c.saddle i =
      (List.finRange c.saddle.N).filter fun a => decide (c.saddle.blk a = i))
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a) :
    let nG := x.1.2.2.2.2
    let out := buildPrimalAndGbt x
    out.1 = PrimalTable.canonical c.saddle nG ∧
    out.2 = GlobalBlockTable.pack
      (LocalBlock.rowsWith c.saddle nG (slotsBy c.saddle (ascSize c) (ascOrder c))
        (offsetWords primalFn)) := by
  intro nG
  rcases hdims with ⟨hm, hJ, hK, hL⟩
  set slot := slotsBy c.saddle (ascSize c) (ascOrder c)
  set cutNnz := x.2.2.2.1.2.1.length
  set cutLens : List ℕ := List.ofFn fun r : Fin (2 * I.m) => (expectedCutRow c nG r.val).length
  set blkLens : List ℕ := List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B)))
  have hcutNnz_eq : cutNnz = cutLens.sum := by
    dsimp only [cutNnz]; rw [hcrf, List.length_flatMap]
    congr 1; apply List.ext_getElem <;> simp [cutLens, nG]
  have hblkLen_at : ∀ B : Fin I.K,
      ((List.finRange I.J).filter fun l => decide (I.block l = B)).length =
        ascSize c (blockIx c (.inr (.inr B))) := by
    intro B
    rw [(fiber_cost c hblk B).1]
    have hbij : ((List.finRange I.J).filter fun l => decide (I.block l = B)).map Fin.val =
        (List.range I.J).filter fun j => if h : j < I.J then decide (I.block ⟨j, h⟩ = B) else false := by
      apply list_eq_of_pairwise_lt
      · exact pairwise_lt_filter_finRange_val _ _
      · exact (List.pairwise_lt_range.filter _)
      · intro x
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.mem_range,
          decide_eq_true_eq]
        constructor
        · rintro ⟨l, hl, rfl⟩; exact ⟨l.isLt, by simp [l.isLt, hl]⟩
        · rintro ⟨hx, h⟩
          simp only [dif_pos hx, decide_eq_true_eq] at h
          exact ⟨⟨x, hx⟩, h, rfl⟩
    rw [← List.length_map (f := Fin.val), hbij]
  have hblk_sum : blkLens.sum = I.J := by
    rw [List.sum_ofFn]
    have h1 : ∀ B : Fin I.K, ascSize c (blockIx c (.inr (.inr B))) =
        (univ.filter fun l : Fin I.J => I.block l = B).card := by
      intro B
      rw [← hblkLen_at B]
      have hnd := (List.nodup_finRange I.J).filter (fun l => decide (I.block l = B))
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext l; simp
    simp_rw [h1]
    have := Finset.card_eq_sum_card_fiberwise (f := I.block) (s := (univ : Finset (Fin I.J)))
      (t := (univ : Finset (Fin I.K))) (fun _ _ => mem_univ _)
    simpa using this.symm
  have hfs := fsFold_spec c nG x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.1.2.2
    hedges hcre hcrf hflv hM
  dsimp only at hfs
  obtain ⟨hfs1, hfs2, hfs3, hfs4, hfsFl, hfsLoc, hfsPay, hfsEnt⟩ := hfs
  have hlt := loadTailFold_spec I.m I.J c.cuts.length nG (cutNnz + I.m)
    x.2.2.1.2.1 x.2.2.1.2.2
    ((List.range (2 * I.m + cutNnz)).foldl
      (fsFoldStep ((I.m, c.cuts.length), x.2.1, x.2.2.2.1.1, x.2.2.2.1.2.1, x.2.2.2.1.2.2))
      ((0, 0, 0, 0),
        (Cuts.zeroNatList (3 * (cutNnz + I.m + I.J)),
         Cuts.zeroNatList (2 * (cutNnz + I.m + I.J)),
         Cuts.zeroNatList (cutNnz + I.m + I.J),
         Cuts.zeroNatList (4 * (cutNnz + I.m + I.J))))).2
    hfs1 hfs2 hfs3 hfs4
  dsimp only at hlt
  obtain ⟨hlt1, hlt2, hlt3, hlt4, hltPre, hltTail⟩ := hlt
  -- Generalize the heavy fold state so subsequent tactics stay instant!
  generalize hst2 : (List.range I.J).foldl
    (loadTailStep ((I.m, I.J, c.cuts.length, nG, cutNnz + I.m), x.2.2.1.2.1, x.2.2.1.2.2))
    ((List.range (2 * I.m + cutNnz)).foldl
      (fsFoldStep ((I.m, c.cuts.length), x.2.1, x.2.2.2.1.1, x.2.2.2.1.2.1, x.2.2.2.1.2.2))
      ((0, 0, 0, 0),
        (Cuts.zeroNatList (3 * (cutNnz + I.m + I.J)),
         Cuts.zeroNatList (2 * (cutNnz + I.m + I.J)),
         Cuts.zeroNatList (cutNnz + I.m + I.J),
         Cuts.zeroNatList (4 * (cutNnz + I.m + I.J))))).2 = st2 at hlt1 hlt2 hlt3 hlt4 hltPre hltTail
  have hst2_pre : ∀ p (hp : p < cutNnz + I.m),
      (Coordinates.read st2.1 (3 * p), (Coordinates.read st2.1 (3 * p + 1), Coordinates.read st2.1 (3 * p + 2))) =
        (fsRowsOf c nG).flatten[p]'(by omega) ∧
      (Coordinates.read st2.2.1 (2 * p), Coordinates.read st2.2.1 (2 * p + 1)) =
        (((fsRowsOf c nG).flatten[p]'(by omega)).1, valMag ((fsRowsOf c nG).flatten[p]'(by omega)).2) ∧
      Coordinates.read st2.2.2.1 p = (fsLocEndsOf c nG)[p]'(by omega) ∧
      (Coordinates.read st2.2.2.2 (4 * p), Coordinates.read st2.2.2.2 (4 * p + 1),
        (Coordinates.read st2.2.2.2 (4 * p + 2), Coordinates.read st2.2.2.2 (4 * p + 3))) =
        (fsPayOf c nG)[p]'(by omega) := fun p hp =>
    ⟨(hltPre p hp).1.trans (hfsEnt p hp).1,
     (hltPre p hp).2.1.trans (hfsEnt p hp).2.1,
     (hltPre p hp).2.2.1.trans (hfsEnt p hp).2.2.1,
     (hltPre p hp).2.2.2.trans (hfsEnt p hp).2.2.2⟩
  clear hfs1 hfs2 hfs4 hfsEnt hltPre
  unfold buildPrimalAndGbt buildPrimalGbtRaw
  dsimp only
  rw [hm, hJ, hK, hL]
  dsimp only [nG] at hst2
  rw [hst2]
  -- Canonical rows
  set pRows := List.ofFn (expectedPrimalRow c nG)
  set gRows := LocalBlock.rowsWith c.saddle nG slot (offsetWords primalFn)
  have hofFn_N : ∀ {α : Type} (f : Fin c.saddle.N → α),
      List.ofFn f =
        ((List.finRange I.m).map fun e => f (coordIx c (.inl e))) ++
        ((List.finRange I.m).map fun e => f (coordIx c (.inr (.inl e)))) ++
        ((List.finRange I.J).map fun l => f (coordIx c (.inr (.inr l)))) := by
    intro α f
    rw [List.ofFn_eq_map, finRange_N_eq_map_append c, List.map_append, List.map_append,
      List.map_map, List.map_map, List.map_map]
    rfl
  have hofFn_q : ∀ {α : Type} (f : Fin c.saddle.q → α),
      List.ofFn f =
        ((List.finRange I.m).map fun e => f (blockIx c (.inl e))) ++
        ((List.finRange I.m).map fun e => f (blockIx c (.inr (.inl e)))) ++
        ((List.finRange I.K).map fun B => f (blockIx c (.inr (.inr B)))) := by
    intro α f
    apply List.ext_getElem
    · simp [card_q c]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn]
      by_cases h1 : i < I.m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1])]
        simp only [List.getElem_map, List.getElem_finRange]
        exact congrArg f (Fin.ext (blockIx_flow_val c ⟨i, h1⟩).symm)
      · by_cases h2 : i < I.m + I.m
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          exact congrArg f (Fin.ext (by rw [blockIx_slack_val]; simp only [Fin.val_cast]; omega))
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_map, List.length_finRange,
            List.getElem_map, List.getElem_finRange]
          exact congrArg f (Fin.ext (by rw [blockIx_cost_val]; simp only [Fin.val_cast]; omega))
  have hpRows_eq : pRows = fsRowsOf c nG ++ ((List.finRange I.J).map fun l => [(c.cuts.length + l.val, (nG / 4, 0))]) := by
    dsimp only [pRows]
    rw [hofFn_N]
    congr 1
    · apply List.ext_getElem
      · simp [fsRowsOf]; omega
      · intro i hi1 hi2
        by_cases h1 : i < I.m
        · rw [List.getElem_append_left (by simp [h1])]
          simp [fsRowsOf, h1]
        · rw [List.getElem_append_right (by simp; omega)]
          have hi : i < 2 * I.m := by simp [fsRowsOf] at hi2; exact hi2
          simp [fsRowsOf, h1, hi]
    · apply List.map_congr_left
      intro l _; exact expectedPrimalRow_load c nG hM l
  have hpRows_len_at : ∀ (a : ℕ) (ha : a < 2 * I.m + I.J),
      (pRows.map List.length)[a]'(by have := card_N c; simp [pRows]; omega) =
        if a < I.m then (expectedCutRow c nG a).length + 1
        else if a < 2 * I.m then (expectedCutRow c nG a).length
        else 1 := by
    intro a ha
    rw [List.getElem_map]
    simp only [pRows, List.getElem_ofFn]
    by_cases h1 : a < I.m
    · rw [if_pos h1]
      have hce : (⟨a, by have := card_N c; omega⟩ : Fin c.saddle.N) = coordIx c (.inl ⟨a, h1⟩) :=
        Fin.ext (coordIx_flow_val c ⟨a, h1⟩).symm
      rw [hce, expectedPrimalRow_flow c nG hM ⟨a, h1⟩]; simp
    · by_cases h2 : a < 2 * I.m
      · rw [if_neg h1, if_pos h2]
        have hce : (⟨a, by have := card_N c; omega⟩ : Fin c.saddle.N) = coordIx c (.inr (.inl ⟨a - I.m, by omega⟩)) :=
          Fin.ext (by rw [coordIx_slack_val]; simp only [Fin.val_cast]; omega)
        rw [hce, expectedPrimalRow_slack c nG hM ⟨a - I.m, by omega⟩]
        simp [show I.m + (a - I.m) = a by omega]
      · rw [if_neg h1, if_neg h2]
        have hce : (⟨a, by have := card_N c; omega⟩ : Fin c.saddle.N) = coordIx c (.inr (.inr ⟨a - 2 * I.m, by omega⟩)) :=
          Fin.ext (by rw [coordIx_load_val]; simp only [Fin.val_cast]; omega)
        rw [hce, expectedPrimalRow_load c nG hM ⟨a - 2 * I.m, by omega⟩]; simp
  have hpRows_take_sum : ∀ a ≤ 2 * I.m + I.J,
      ((pRows.map List.length).take a).sum =
        if a ≤ 2 * I.m then (cutLens.take a).sum + min a I.m
        else cutNnz + I.m + (a - 2 * I.m) := by
    intro a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have ha' : a < 2 * I.m + I.J := by omega
      rw [List.take_succ_eq_append_getElem (by have := card_N c; simp [pRows]; omega),
        List.sum_append, List.sum_singleton, ih (by omega), hpRows_len_at a ha']
      by_cases h1 : a < I.m
      · rw [if_pos h1, if_pos (by omega), if_pos (by omega),
          List.take_succ_eq_append_getElem (by simp [cutLens]; omega), List.sum_append,
          List.sum_singleton]
        simp only [cutLens, List.getElem_ofFn]; omega
      · by_cases h2 : a < 2 * I.m
        · rw [if_neg h1, if_pos h2, if_pos (by omega), if_pos (by omega),
            List.take_succ_eq_append_getElem (by simp [cutLens]; omega), List.sum_append,
            List.sum_singleton]
          simp only [cutLens, List.getElem_ofFn]; omega
        · rw [if_neg h1, if_neg h2]
          by_cases h2eq : a = 2 * I.m
          · subst h2eq
            rw [if_pos le_rfl, if_neg (by omega), List.take_of_length_le (by simp [cutLens]), ← hcutNnz_eq]; omega
          · rw [if_neg (by omega), if_neg (by omega)]; omega
  have hmem_flow : ∀ e : Fin I.m,
      Words.Runtime.Setup.members c.saddle (blockIx c (.inl e)) = [coordIx c (.inl e)] := by
    intro e
    rw [hmem]
    have hfilt : (List.finRange c.saddle.N).filter (fun a => decide (c.saddle.blk a = blockIx c (.inl e))) =
        (List.finRange c.saddle.N).filter (fun a => decide (a = coordIx c (.inl e))) := by
      apply List.filter_congr; intro a _
      obtain ⟨y, rfl⟩ := exists_coordIx c a
      simp only [hblk y, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
      rcases y with e' | e' | l <;> simp [blkOf]
    rw [hfilt]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  have hmem_slack : ∀ e : Fin I.m,
      Words.Runtime.Setup.members c.saddle (blockIx c (.inr (.inl e))) = [coordIx c (.inr (.inl e))] := by
    intro e
    rw [hmem]
    have hfilt : (List.finRange c.saddle.N).filter (fun a => decide (c.saddle.blk a = blockIx c (.inr (.inl e)))) =
        (List.finRange c.saddle.N).filter (fun a => decide (a = coordIx c (.inr (.inl e)))) := by
      apply List.filter_congr; intro a _
      obtain ⟨y, rfl⟩ := exists_coordIx c a
      simp only [hblk y, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
      rcases y with e' | e' | l <;> simp [blkOf]
    rw [hfilt]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · exact List.pairwise_singleton _ _
    · intro x; simp
  have hmem_cost : ∀ B : Fin I.K,
      Words.Runtime.Setup.members c.saddle (blockIx c (.inr (.inr B))) =
        ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l => coordIx c (.inr (.inr l)) := by
    intro B
    rw [hmem]
    apply fin_list_eq_of_pairwise_lt
    · exact pairwise_lt_filter_finRange_val _ _
    · rw [List.map_map, List.pairwise_map]
      have hp := pairwise_lt_filter_finRange_val I.J (fun l => decide (I.block l = B))
      rw [List.pairwise_map] at hp
      exact hp.imp fun h => by
        change (coordIx c (.inr (.inr _))).val < (coordIx c (.inr (.inr _))).val
        rw [coordIx_load_val, coordIx_load_val]; omega
    · intro a
      obtain ⟨y, rfl⟩ := exists_coordIx c a
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      rw [hblk y, (blockIx_bijective c).1.eq_iff]
      rcases y with e | e | l
      · simp only [blkOf, reduceCtorEq, false_iff, not_exists, not_and]
        intro l _ heq; exact absurd ((coordIx_bijective c).1 heq) (by simp)
      · simp only [blkOf, Sum.inr.injEq, reduceCtorEq, false_iff, not_exists, not_and]
        intro l _ heq; exact absurd ((coordIx_bijective c).1 heq) (by simp)
      · simp only [blkOf, Sum.inr.injEq]
        constructor
        · intro hB; exact ⟨l, hB, rfl⟩
        · rintro ⟨l', hl', heq⟩
          have := Sum.inr.inj (Sum.inr.inj ((coordIx_bijective c).1 heq))
          subst this; exact hl'
  set blkLoadsFin : List (Fin I.J) := (List.finRange I.K).flatMap fun B =>
    (List.finRange I.J).filter fun l => decide (I.block l = B)
  have hblFin_len : blkLoadsFin.length = I.J := by
    dsimp only [blkLoadsFin]
    rw [List.length_flatMap]
    trans blkLens.sum
    · congr 1
      apply List.ext_getElem
      · simp [blkLens]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, blkLens, List.getElem_ofFn]
        exact hblkLen_at ⟨i, by simp at hi1; exact hi1⟩
    · exact hblk_sum
  have hbl_map : x.2.2.1.2.1 = blkLoadsFin.map Fin.val := by
    rw [hbLoads, List.map_flatMap]
  constructor
  · -- Part A: `PrimalTable.canonical c.saddle nG`
    rw [primalTable_canonical_eq_ofRows]
    refine Prod.ext ?_ ?_
    · unfold PrimalTable.ofRows PrimalTable.pack
      rw [Segments.pack_countEncode]
      dsimp only
      apply List.ext_getElem
      · simp [primalDescsList, Coordinates.tabulate, pRows, ← card_N c]; omega
      · intro a ha1 ha2
        have ha : a < 2 * I.m + I.J := by simp [primalDescsList] at ha1; exact ha1
        have ha_p : a < pRows.length := by simp [pRows, ← card_N c]; omega
        simp only [primalDescsList, List.getElem_map, List.getElem_range, Coordinates.tabulate,
          List.length_ofFn, PrimalTable.descriptor]
        change primalDescEntry _ a = (Segments.start (Segments.encode pRows) a,
          Segments.size (Segments.encode pRows) a)
        rw [Segments.size_encode ha_p]
        have hst : Segments.start (Segments.encode pRows) a = ((pRows.map List.length).take a).sum := by
          cases a with
          | zero => simp [Segments.start]
          | succ a =>
            unfold Segments.start Segments.stop Segments.encode
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, endsFrom_eq_prefixEnds]
            exact read_of_prefixEnds (pRows.map List.length) a (by simp [ha_p]; omega)
        rw [hst, hpRows_take_sum a (le_of_lt ha)]
        have hlen_a := hpRows_len_at a ha
        rw [List.getElem_map] at hlen_a
        rw [hlen_a]
        unfold primalDescEntry
        dsimp only
        by_cases h1 : a < I.m
        · rw [if_pos h1, if_pos h1, if_pos (by omega), hcre,
            segStart_of_prefixEnds cutLens a (by simp [cutLens]; omega),
            segLen_of_prefixEnds cutLens a (by simp [cutLens]; omega)]
          simp only [cutLens, List.getElem_ofFn, Nat.min_eq_left (le_of_lt h1)]
        · by_cases h2 : a < 2 * I.m
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_pos (le_of_lt h2), hcre,
              segStart_of_prefixEnds cutLens a (by simp [cutLens]; omega),
              segLen_of_prefixEnds cutLens a (by simp [cutLens]; omega)]
            simp only [cutLens, List.getElem_ofFn, Nat.min_eq_right (by omega : I.m ≤ a)]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
            by_cases h2eq : a = 2 * I.m
            · subst h2eq
              rw [if_pos le_rfl, List.take_of_length_le (by simp [cutLens]), ← hcutNnz_eq,
                Nat.min_eq_right (by omega)]
              exact Prod.ext (by omega) rfl
            · rw [if_neg (by omega)]
    · rw [(PrimalTable.ofRows_size pRows).2, hpRows_eq, List.flatten_append]
      have hflatR : ((List.finRange I.J).map fun l => [(c.cuts.length + l.val, (nG / 4, 0))]).flatten =
          (List.finRange I.J).map fun l => (c.cuts.length + l.val, (nG / 4, 0)) := by
        induction (List.finRange I.J) with
        | nil => rfl
        | cons l ls ih => simp [ih]
      rw [hflatR]
      apply List.ext_getElem
      · simp [unpackEntries, hfsFl]
      · intro p hp1 hp2
        simp only [unpackEntries, List.getElem_map, List.getElem_range]
        by_cases hp : p < cutNnz + I.m
        · rw [List.getElem_append_left (by omega)]
          exact (hst2_pre p hp).1
        · have hr : p - (cutNnz + I.m) < I.J := by
            simp only [unpackEntries, List.length_map, List.length_range] at hp1
            dsimp only [cutNnz] at *; omega
          rw [List.getElem_append_right (by omega)]
          have hsub : cutNnz + I.m + (p - (cutNnz + I.m)) = p := by omega
          have := (hltTail (p - (cutNnz + I.m)) hr).1
          rw [hsub] at this
          rw [this]
          simp [hfsFl]
          omega
  · -- Part B: `GlobalBlockTable.pack gRows`
    unfold GlobalBlockTable.pack
    have hgRows_mem : gRows.map Prod.fst =
        ((List.finRange I.m).map fun e => [(e.val, 0, (primalFn (coordIx c (.inl e)), 0))]) ++
        ((List.finRange I.m).map fun e => [(I.m + e.val, 0, (primalFn (coordIx c (.inr (.inl e))), 0))]) ++
        ((List.finRange I.K).map fun B =>
          ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l =>
            (2 * I.m + l.val,
             slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))),
             (primalFn (coordIx c (.inr (.inr l))), 0))) := by
      dsimp only [gRows]
      rw [LocalBlock.rowsWith, List.map_ofFn, hofFn_q]
      congr 1
      · congr 1
        · apply List.map_congr_left; intro e _
          dsimp only [Function.comp_def, Members.tableWith]
          rw [hmem_flow e]
          have hslot0 : slot (blockIx c (.inl e)) (coordIx c (.inl e)) = 0 := by
            unfold slot slotsBy
            have hb : c.saddle.blk (coordIx c (.inl e)) = blockIx c (.inl e) := by rw [hblk]; rfl
            rw [dif_pos hb]
            have h1 := (fiber_flow c hblk e).1
            have := (ascOrder c (blockIx c (.inl e)) ⟨coordIx c (.inl e), hb⟩).isLt; omega
          simp [coordIx_flow_val, hslot0, offsetWords]
        · apply List.map_congr_left; intro e _
          dsimp only [Function.comp_def, Members.tableWith]
          rw [hmem_slack e]
          have hslot0 : slot (blockIx c (.inr (.inl e))) (coordIx c (.inr (.inl e))) = 0 := by
            unfold slot slotsBy
            have hb : c.saddle.blk (coordIx c (.inr (.inl e))) = blockIx c (.inr (.inl e)) := by
              rw [hblk]; rfl
            rw [dif_pos hb]
            have h1 := (fiber_slack c hblk e).1
            have := (ascOrder c (blockIx c (.inr (.inl e))) ⟨coordIx c (.inr (.inl e)), hb⟩).isLt; omega
          simp [coordIx_slack_val, hslot0, offsetWords]
      · apply List.map_congr_left; intro B _
        dsimp only [Function.comp_def, Members.tableWith]
        rw [hmem_cost B, List.map_map]
        apply List.map_congr_left; intro l _
        simp [coordIx_load_val, two_mul, offsetWords]
    set ts := gRows.map fun d => IncidentWords.tableOf d.2
    have hts_at_flow : ∀ e : Fin I.m,
        IncidentWords.tableOf (Incident.columns c.saddle nG (blockIx c (.inl e)) (slot (blockIx c (.inl e)))) =
          ((expectedPrimalRow c nG (coordIx c (.inl e))).map (fun p => (p.1, valMag p.2)),
           ((List.range (expectedPrimalRow c nG (coordIx c (.inl e))).length).map (· + 1),
            (expectedPrimalRow c nG (coordIx c (.inl e))).map (fun p => (e.val, 0, p.2)))) := by
      intro e
      rw [incident_flow_eq c nG hblk e]
      set cols := (expectedPrimalRow c nG (coordIx c (.inl e))).map fun p =>
        (p.1, valMag p.2, [((coordIx c (.inl e)).val, 0, p.2)])
      have htab := tableOf_singleton_rows cols (fun col => (e.val, 0, (col.2.2.headD default).2.2)) (by
        intro col hcol
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcol
        simp [coordIx_flow_val, List.headD])
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [htab.1, List.map_map]; rfl
      · rw [htab.2.1, List.length_map]
      · rw [htab.2.2, List.map_map]; rfl
    have hts_at_slack : ∀ e : Fin I.m,
        IncidentWords.tableOf (Incident.columns c.saddle nG (blockIx c (.inr (.inl e))) (slot (blockIx c (.inr (.inl e))))) =
          ((expectedPrimalRow c nG (coordIx c (.inr (.inl e)))).map (fun p => (p.1, valMag p.2)),
           ((List.range (expectedPrimalRow c nG (coordIx c (.inr (.inl e)))).length).map (· + 1),
            (expectedPrimalRow c nG (coordIx c (.inr (.inl e)))).map (fun p => (I.m + e.val, 0, p.2)))) := by
      intro e
      rw [incident_slack_eq c nG hblk e]
      set cols := (expectedPrimalRow c nG (coordIx c (.inr (.inl e)))).map fun p =>
        (p.1, valMag p.2, [((coordIx c (.inr (.inl e))).val, 0, p.2)])
      have htab := tableOf_singleton_rows cols (fun col => (I.m + e.val, 0, (col.2.2.headD default).2.2)) (by
        intro col hcol
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcol
        simp [coordIx_slack_val, List.headD])
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [htab.1, List.map_map]; rfl
      · rw [htab.2.1, List.length_map]
      · rw [htab.2.2, List.map_map]; rfl
    have hts_at_cost : ∀ B : Fin I.K,
        let ls := (List.finRange I.J).filter fun l => decide (I.block l = B)
        IncidentWords.tableOf (Incident.columns c.saddle nG (blockIx c (.inr (.inr B))) (slot (blockIx c (.inr (.inr B))))) =
          (ls.map (fun l => (c.cuts.length + l.val, nG / 4)),
           ((List.range ls.length).map (· + 1),
            ls.map (fun l => (2 * I.m + l.val, slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))), (nG / 4, 0))))) := by
      intro B ls
      rw [incident_cost_eq c nG hblk hM B]
      set cols := ls.map fun l => (c.cuts.length + l.val, nG / 4,
        [(2 * I.m + l.val, slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))), (nG / 4, 0))])
      have htab := tableOf_singleton_rows cols (fun col => col.2.2.headD default) (by
        intro col hcol
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hcol; simp [List.headD])
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [htab.1, List.map_map]; rfl
      · rw [htab.2.1, List.length_map]
      · rw [htab.2.2, List.map_map]; rfl
    have hts_lens : ts.map (fun t => t.1.length) =
        (List.ofFn fun i : Fin (2 * I.m + I.K) =>
          if h1 : i.val < I.m then (expectedCutRow c nG i.val).length + 1
          else if h2 : i.val < 2 * I.m then (expectedCutRow c nG i.val).length
          else ascSize c (blockIx c (.inr (.inr ⟨i.val - 2 * I.m, by omega⟩)))) := by
      dsimp only [ts, gRows]
      rw [LocalBlock.rowsWith, List.map_ofFn, List.map_ofFn, hofFn_q]
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi2
        simp only [List.getElem_ofFn]
        by_cases h1 : i < I.m
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1])]
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_def, dif_pos h1]
          have hfc : ∀ (heq : (List.finRange I.m).length = I.m) (hi : i < (List.finRange I.m).length),
              (Fin.cast heq ⟨i, hi⟩ : Fin I.m) = ⟨i, h1⟩ := fun _ _ => Fin.ext rfl
          rw [hfc, hts_at_flow ⟨i, h1⟩, List.length_map, expectedPrimalRow_flow c nG hM ⟨i, h1⟩]; simp
        · by_cases h2 : i < 2 * I.m
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
              Function.comp_def, dif_neg h1, dif_pos h2]
            have hfc : ∀ (heq : (List.finRange I.m).length = I.m)
                (hi : i - I.m < (List.finRange I.m).length),
                (Fin.cast heq ⟨i - I.m, hi⟩ : Fin I.m) = ⟨i - I.m, by omega⟩ := fun _ _ => Fin.ext rfl
            rw [hfc, hts_at_slack ⟨i - I.m, by omega⟩, List.length_map,
              expectedPrimalRow_slack c nG hM ⟨i - I.m, by omega⟩]
            simp [show I.m + (i - I.m) = i by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_map, List.length_finRange, List.getElem_map,
              List.getElem_finRange, Function.comp_def, dif_neg h1, dif_neg h2]
            have hfc : ∀ (heq : (List.finRange I.K).length = I.K)
                (hi : i - (I.m + I.m) < (List.finRange I.K).length),
                (Fin.cast heq ⟨i - (I.m + I.m), hi⟩ : Fin I.K) = ⟨i - 2 * I.m, by omega⟩ :=
              fun _ _ => Fin.ext (by dsimp; omega)
            rw [hfc, hts_at_cost ⟨i - 2 * I.m, by omega⟩, List.length_map]
            exact hblkLen_at ⟨i - 2 * I.m, by omega⟩
    have hts_pay_lens : ts.map (fun t => t.2.2.length) = ts.map (fun t => t.1.length) := by
      dsimp only [ts, gRows]
      rw [LocalBlock.rowsWith, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      congr 1; funext i
      rcases blockIx_cases c i with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨B, rfl, _⟩
      · dsimp only [Function.comp_def]; rw [hts_at_flow e]; simp
      · dsimp only [Function.comp_def]; rw [hts_at_slack e]; simp
      · dsimp only [Function.comp_def]; rw [hts_at_cost B]; simp
    have hgbtHdrEnds_eq : gbtHdrEndsList ((I.m, I.K, cutNnz), x.2.2.2.1.1, x.2.2.1.1) =
        Segments.prefixEnds 0 (ts.map fun t => t.1.length) := by
      rw [hts_lens]
      set ls := List.ofFn fun i : Fin (2 * I.m + I.K) =>
        if h1 : i.val < I.m then (expectedCutRow c nG i.val).length + 1
        else if h2 : i.val < 2 * I.m then (expectedCutRow c nG i.val).length
        else ascSize c (blockIx c (.inr (.inr ⟨i.val - 2 * I.m, by omega⟩)))
      have hls_take : ∀ k ≤ 2 * I.m + I.K,
          (ls.take k).sum =
            if k ≤ 2 * I.m then (cutLens.take k).sum + min k I.m
            else cutNnz + I.m + (blkLens.take (k - 2 * I.m)).sum := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.take_succ_eq_append_getElem (by simp [ls]; omega), List.sum_append,
            List.sum_singleton, ih (by omega)]
          simp only [ls, List.getElem_ofFn]
          by_cases h1 : k < I.m
          · rw [dif_pos h1, if_pos (by omega), if_pos (by omega),
              List.take_succ_eq_append_getElem (by simp [cutLens]; omega), List.sum_append,
              List.sum_singleton]
            simp only [cutLens, List.getElem_ofFn]; omega
          · by_cases h2 : k < 2 * I.m
            · rw [dif_neg h1, dif_pos h2, if_pos (by omega), if_pos (by omega),
                List.take_succ_eq_append_getElem (by simp [cutLens]; omega), List.sum_append,
                List.sum_singleton]
              simp only [cutLens, List.getElem_ofFn]; omega
            · rw [dif_neg h1, dif_neg h2]
              by_cases h2eq : k = 2 * I.m
              · subst h2eq
                rw [if_pos le_rfl, if_neg (by omega),
                  List.take_of_length_le (by simp [cutLens]), ← hcutNnz_eq,
                  show 2 * I.m + 1 - 2 * I.m = 1 by omega,
                  List.take_succ_eq_append_getElem (by simp [blkLens]; omega),
                  List.take_zero, List.nil_append, List.sum_singleton]
                have hbl0 : blkLens[0]'(by simp [blkLens]; omega) =
                    ascSize c (blockIx c (.inr (.inr ⟨0, by omega⟩))) := by simp [blkLens]
                have hfin0 : (⟨2 * I.m - 2 * I.m, by omega⟩ : Fin I.K) = ⟨0, by omega⟩ :=
                  Fin.ext (Nat.sub_self _)
                rw [hbl0, hfin0]; omega
              · rw [if_neg (by omega), if_neg (by omega)]
                have hsub : k + 1 - 2 * I.m = (k - 2 * I.m) + 1 := by omega
                rw [hsub, List.take_succ_eq_append_getElem (by simp [blkLens]; omega),
                  List.sum_append, List.sum_singleton]
                have hbl_at : blkLens[k - 2 * I.m]'(by simp [blkLens]; omega) =
                    ascSize c (blockIx c (.inr (.inr ⟨k - 2 * I.m, by omega⟩))) := by simp [blkLens]
                rw [hbl_at]; omega
      apply List.ext_getElem
      · simp [gbtHdrEndsList, Segments.prefixEnds_length, ls]
      · intro i hi1 hi2
        have hi : i < 2 * I.m + I.K := by simp [gbtHdrEndsList] at hi1; exact hi1
        simp only [gbtHdrEndsList, gbtHdrEndsEntry, List.getElem_map, List.getElem_range]
        have hpe := prefixEnds_getElem?_eq 0 ls i (by simp [ls, hi])
        have hget : (Segments.prefixEnds 0 ls)[i]'hi2 = (ls.take (i + 1)).sum := by
          have := List.getElem?_eq_getElem hi2
          rw [hpe] at this; simpa using (Option.some.inj this).symm
        rw [hget, hls_take (i + 1) (by omega)]
        by_cases h1 : i < I.m
        · rw [if_pos h1, if_pos (by omega), hcre, read_of_prefixEnds cutLens i (by simp [cutLens]; omega),
            Nat.min_eq_left (by omega)]
        · by_cases h2 : i < 2 * I.m
          · rw [if_neg h1, if_pos h2, if_pos (by omega), hcre,
              read_of_prefixEnds cutLens i (by simp [cutLens]; omega),
              Nat.min_eq_right (by omega)]
          · rw [if_neg h1, if_neg h2, if_neg (by omega), hbEnds,
              read_of_prefixEnds blkLens (i - 2 * I.m) (by simp [blkLens]; omega)]
            have hsub : i + 1 - 2 * I.m = (i - 2 * I.m) + 1 := by omega
            rw [hsub]
    have hblkLoads_slot : ∀ r (hr : r < I.J),
        let l := blkLoadsFin[r]'(by omega)
        Coordinates.read x.2.2.1.2.2 l.val =
          ((List.finRange I.J).filter fun l' => decide (I.block l' = I.block l)).idxOf l := by
      intro r hr l
      rw [hlSlot l]
      unfold slot slotsBy
      have hbi : c.saddle.blk (coordIx c (.inr (.inr l))) = blockIx c (.inr (.inr (I.block l))) := by
        rw [hblk]; rfl
      rw [dif_pos hbi]
      set B := I.block l
      set ls := (List.finRange I.J).filter fun l' => decide (I.block l' = B)
      have hmem_l : l ∈ ls := List.mem_filter.mpr ⟨List.mem_finRange l, by simp [B]⟩
      have hidx_lt : ls.idxOf l < ls.length := List.idxOf_lt_length_of_mem hmem_l
      have hidx_card : ls.idxOf l < ascSize c (blockIx c (.inr (.inr B))) := by
        rw [← hblkLen_at B]; exact hidx_lt
      have hget_idx : ls[ls.idxOf l]'hidx_lt = l := List.getElem_idxOf hidx_lt
      have hfib_eq := (fiber_cost c hblk B).2 ⟨ls.idxOf l, hidx_card⟩
      obtain ⟨l', hl'_eq, _, hsymm⟩ := hfib_eq
      have hls_map : ((List.range I.J).filter fun j =>
          if h : j < I.J then decide (I.block ⟨j, h⟩ = B) else false) = ls.map Fin.val := by
        have hrng : List.range I.J = (List.finRange I.J).map Fin.val := by
          apply List.ext_getElem <;> simp
        rw [hrng, List.filter_map]
        congr 1; apply List.filter_congr; intro u _; simp [u.isLt]
      rw [hls_map, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hidx_lt, Option.map_some, Option.getD_some, hget_idx] at hl'_eq
      have hl'l : l' = l := Fin.ext hl'_eq
      subst hl'l
      have hsub : (⟨coordIx c (.inr (.inr l)), hbi⟩ : Fiber c.saddle (blockIx c (.inr (.inr B)))) =
          (ascOrder c (blockIx c (.inr (.inr B)))).symm ⟨ls.idxOf l, hidx_card⟩ :=
        Subtype.ext hsymm.symm
      rw [hsub, Equiv.apply_symm_apply]
    have hcost_locEnds : ((List.finRange I.K).map fun B =>
        (List.range ((List.finRange I.J).filter fun l => decide (I.block l = B)).length).map (· + 1)).flatten =
        (List.range I.J).map fun r => Coordinates.read x.2.2.1.2.2 (Coordinates.read x.2.2.1.2.1 r) + 1 := by
      have hperB : ∀ B : Fin I.K,
          (List.range ((List.finRange I.J).filter fun l => decide (I.block l = B)).length).map (· + 1) =
          ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l =>
            Coordinates.read x.2.2.1.2.2 l.val + 1 := by
        intro B
        set ls := (List.finRange I.J).filter fun l => decide (I.block l = B)
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_map, List.getElem_range]
          have hk : k < ls.length := by simp at hk1; exact hk1
          set l := ls[k]'hk
          have hlB : I.block l = B := by simpa [ls] using (List.mem_filter.mp (List.getElem_mem hk)).2
          have hmem_bl : l ∈ blkLoadsFin :=
            List.mem_flatMap.mpr ⟨B, List.mem_finRange B, List.getElem_mem hk⟩
          obtain ⟨r, hr, hget_r⟩ := List.mem_iff_getElem.mp hmem_bl
          have hslot := hblkLoads_slot r (by omega)
          dsimp only at hslot
          rw [hget_r, hlB] at hslot
          rw [hslot]
          have hnd : ls.Nodup := (List.nodup_finRange I.J).filter _
          have hlt_idx : ls.idxOf l < ls.length := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
          have hidx_eq : ls.idxOf l = k :=
            (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt_idx)
          rw [hidx_eq]
      have h1 : ((List.finRange I.K).map fun B =>
          (List.range ((List.finRange I.J).filter fun l => decide (I.block l = B)).length).map (· + 1)).flatten =
          blkLoadsFin.map fun l => Coordinates.read x.2.2.1.2.2 l.val + 1 := by
        dsimp only [blkLoadsFin]
        rw [List.map_flatMap, List.flatMap_def]
        congr 1; apply List.map_congr_left; intro B _; exact hperB B
      rw [h1]
      apply List.ext_getElem
      · simp [hblFin_len]
      · intro r hr1 hr2
        have hr : r < I.J := by simp [hblFin_len] at hr1; exact hr1
        simp only [List.getElem_map, List.getElem_range]
        rw [hbl_map]
        simp only [Coordinates.read, List.getElem?_map,
          List.getElem?_eq_getElem (show r < blkLoadsFin.length by rw [hblFin_len]; exact hr),
          Option.map_some, Option.getD_some]
    have hfs_sp : fsRowsOf c nG =
        ((List.finRange I.m).map fun e => expectedPrimalRow c nG (coordIx c (.inl e))) ++
        ((List.finRange I.m).map fun e => expectedPrimalRow c nG (coordIx c (.inr (.inl e)))) := by
      apply List.ext_getElem
      · simp [fsRowsOf]; omega
      · intro i hi1 hi2
        have hi : i < 2 * I.m := by simp [fsRowsOf] at hi1; exact hi1
        by_cases h1 : i < I.m
        · rw [List.getElem_append_left (by simp [h1])]; simp [fsRowsOf, h1]
        · rw [List.getElem_append_right (by simp; omega)]; simp [fsRowsOf, h1, hi]
    dsimp only
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · -- 1a. `gbtMemEndsList = (Segments.encode (gRows.map Prod.fst)).1`
      dsimp only [Segments.encode]
      rw [endsFrom_eq_prefixEnds, hgRows_mem]
      have hml : ((((List.finRange I.m).map fun e : Fin I.m => [(e.val, 0, (primalFn (coordIx c (.inl e)), 0))]) ++
          ((List.finRange I.m).map fun e : Fin I.m => [(I.m + e.val, 0, (primalFn (coordIx c (.inr (.inl e))), 0))]) ++
          ((List.finRange I.K).map fun B : Fin I.K =>
            ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l : Fin I.J =>
              (2 * I.m + l.val, slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))),
               (primalFn (coordIx c (.inr (.inr l))), 0)))).map List.length) =
          List.replicate (2 * I.m) 1 ++ blkLens := by
        rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
        have h1 : ((List.finRange I.m).map (List.length ∘ fun e : Fin I.m => [(e.val, 0, (primalFn (coordIx c (.inl e)), 0))])) =
            List.replicate I.m 1 := by apply List.ext_getElem <;> simp
        have h2 : ((List.finRange I.m).map (List.length ∘ fun e : Fin I.m => [(I.m + e.val, 0, (primalFn (coordIx c (.inr (.inl e))), 0))])) =
            List.replicate I.m 1 := by apply List.ext_getElem <;> simp
        have h3 : ((List.finRange I.K).map (List.length ∘ fun B : Fin I.K =>
            ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l =>
              (2 * I.m + l.val, slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))),
               (primalFn (coordIx c (.inr (.inr l))), 0)))) = blkLens := by
          apply List.ext_getElem
          · simp [blkLens]
          · intro B hB1 hB2
            simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, List.length_map,
              blkLens, List.getElem_ofFn]
            exact hblkLen_at ⟨B, by simp at hB1; exact hB1⟩
        rw [h1, h2, h3, ← List.replicate_add, two_mul]
      rw [hml]
      apply List.ext_getElem
      · simp [gbtMemEndsList, Segments.prefixEnds_length, blkLens]
      · intro i hi1 hi2
        have hi : i < 2 * I.m + I.K := by simp [gbtMemEndsList] at hi1; exact hi1
        simp only [gbtMemEndsList, gbtMemEndsEntry, List.getElem_map, List.getElem_range]
        have hpe := prefixEnds_getElem?_eq 0 (List.replicate (2 * I.m) 1 ++ blkLens) i (by simp [blkLens, hi])
        have hget : (Segments.prefixEnds 0 (List.replicate (2 * I.m) 1 ++ blkLens))[i]'hi2 =
            ((List.replicate (2 * I.m) 1 ++ blkLens).take (i + 1)).sum := by
          have := List.getElem?_eq_getElem hi2; rw [hpe] at this; simpa using (Option.some.inj this).symm
        rw [hget]
        by_cases h2m : i < 2 * I.m
        · rw [if_pos h2m, List.take_append_of_le_length (by simp; omega)]
          simp [Nat.min_eq_left (by omega : i + 1 ≤ 2 * I.m)]
        · rw [if_neg h2m, List.take_append, List.take_of_length_le (by simp; omega), List.sum_append]
          simp only [List.sum_replicate, smul_eq_mul, mul_one, List.length_replicate, hbEnds,
            read_of_prefixEnds blkLens (i - 2 * I.m) (by simp [blkLens]; omega)]
          have hsub : i + 1 - 2 * I.m = (i - 2 * I.m) + 1 := by omega
          rw [hsub]
    · -- 1b. `gbtMembersList = (gRows.map Prod.fst).flatten`
      dsimp only [Segments.encode]
      rw [hgRows_mem, List.flatten_append, List.flatten_append]
      have hf1 : ((List.finRange I.m).map fun e => [(e.val, 0, (primalFn (coordIx c (.inl e)), 0))]).flatten =
          (List.finRange I.m).map fun e => (e.val, 0, (primalFn (coordIx c (.inl e)), 0)) := by
        induction (List.finRange I.m) with | nil => rfl | cons a as ih => simp [ih]
      have hf2 : ((List.finRange I.m).map fun e => [(I.m + e.val, 0, (primalFn (coordIx c (.inr (.inl e))), 0))]).flatten =
          (List.finRange I.m).map fun e => (I.m + e.val, 0, (primalFn (coordIx c (.inr (.inl e))), 0)) := by
        induction (List.finRange I.m) with | nil => rfl | cons a as ih => simp [ih]
      have hf3 : ((List.finRange I.K).map fun B =>
          ((List.finRange I.J).filter fun l => decide (I.block l = B)).map fun l =>
            (2 * I.m + l.val, slot (blockIx c (.inr (.inr B))) (coordIx c (.inr (.inr l))),
             (primalFn (coordIx c (.inr (.inr l))), 0))).flatten =
          blkLoadsFin.map fun l =>
            (2 * I.m + l.val, slot (blockIx c (.inr (.inr (I.block l)))) (coordIx c (.inr (.inr l))),
             (primalFn (coordIx c (.inr (.inr l))), 0)) := by
        dsimp only [blkLoadsFin]
        rw [List.map_flatMap, List.flatMap_def]
        congr 1; apply List.map_congr_left; intro B _
        apply List.map_congr_left; intro l hl
        have hlB : I.block l = B := by simpa using (List.mem_filter.mp hl).2
        rw [hlB]
      rw [hf1, hf2, hf3]
      apply List.ext_getElem
      · simp [gbtMembersList, hblFin_len]; omega
      · intro i hi1 hi2
        have hi : i < 2 * I.m + I.J := by simp [gbtMembersList] at hi1; exact hi1
        simp only [gbtMembersList, gbtMemberEntry, List.getElem_map, List.getElem_range]
        by_cases h1 : i < I.m
        · rw [if_pos (by omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp [h1])]
          simp only [List.getElem_map, List.getElem_finRange]
          have hfc : ∀ (heq : (List.finRange I.m).length = I.m) (hi : i < (List.finRange I.m).length),
              (Fin.cast heq ⟨i, hi⟩ : Fin I.m) = ⟨i, h1⟩ := fun _ _ => Fin.ext rfl
          rw [hfc]
          have hp := hprimal (coordIx c (.inl ⟨i, h1⟩))
          rw [coordIx_flow_val] at hp; rw [hp]
        · by_cases h2 : i < 2 * I.m
          · rw [if_pos (by omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            have hfc : ∀ (heq : (List.finRange I.m).length = I.m)
                (hi : i - I.m < (List.finRange I.m).length),
                (Fin.cast heq ⟨i - I.m, hi⟩ : Fin I.m) = ⟨i - I.m, by omega⟩ := fun _ _ => Fin.ext rfl
            rw [hfc]
            have hp := hprimal (coordIx c (.inr (.inl ⟨i - I.m, by omega⟩)))
            rw [coordIx_slack_val] at hp
            dsimp only at hp
            rw [show I.m + (i - I.m) = i by omega] at hp ⊢
            rw [hp]
          · rw [if_neg (by omega), List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_map, List.length_finRange, List.getElem_map]
            have hr : i - 2 * I.m < I.J := by omega
            have hsub : i - (I.m + I.m) = i - 2 * I.m := by omega
            simp only [hsub]
            set l := blkLoadsFin[i - 2 * I.m]'(by omega)
            have hread_l : Coordinates.read x.2.2.1.2.1 (i - 2 * I.m) = l.val := by
              rw [hbl_map]
              simp only [Coordinates.read, List.getElem?_map,
                List.getElem?_eq_getElem (show i - 2 * I.m < blkLoadsFin.length by rw [hblFin_len]; exact hr),
                Option.map_some, Option.getD_some, l]
            rw [hread_l, hlSlot l]
            have hp := hprimal (coordIx c (.inr (.inr l)))
            rw [coordIx_load_val, ← two_mul] at hp
            rw [hp]
    · -- 2a. `gbtHdrEndsList = (Segments.encode (ts.map Prod.fst)).1`
      dsimp only [Segments.encode]
      rw [endsFrom_eq_prefixEnds, List.map_map]
      exact hgbtHdrEnds_eq
    · -- 2b. `unpackPairs = (ts.map Prod.fst).flatten`
      dsimp only [Segments.encode]
      have hts_hdr : (ts.map Prod.fst).flatten =
          ((fsRowsOf c nG).flatten.map fun p => (p.1, valMag p.2)) ++
          (blkLoadsFin.map fun l => (c.cuts.length + l.val, nG / 4)) := by
        dsimp only [ts, gRows]
        rw [LocalBlock.rowsWith, List.map_ofFn, List.map_ofFn, hofFn_q, List.flatten_append,
          List.flatten_append, List.append_assoc, hfs_sp, List.flatten_append, List.map_append,
          List.append_assoc]
        congr 1
        · rw [List.map_flatten, List.map_map]; congr 1
          apply List.map_congr_left; intro e _
          dsimp only [Function.comp_def]; rw [hts_at_flow e]
        · congr 1
          · rw [List.map_flatten, List.map_map]; congr 1
            apply List.map_congr_left; intro e _
            dsimp only [Function.comp_def]; rw [hts_at_slack e]
          · dsimp only [blkLoadsFin]
            rw [List.map_flatMap, List.flatMap_def]
            congr 1; apply List.map_congr_left; intro B _
            dsimp only [Function.comp_def]; rw [hts_at_cost B]
      rw [hts_hdr]
      apply List.ext_getElem
      · simp only [unpackPairs, List.length_map, List.length_range, List.length_append, hfsFl, hblFin_len]
      · intro p hp1 hp2
        simp only [unpackPairs, List.getElem_map, List.getElem_range]
        by_cases hp : p < cutNnz + I.m
        · rw [List.getElem_append_left (by rw [List.length_map, hfsFl]; exact hp)]
          simp only [List.getElem_map]
          exact (hst2_pre p hp).2.1
        · have hr : p - (cutNnz + I.m) < I.J := by
            simp only [unpackPairs, List.length_map, List.length_range] at hp1
            dsimp only [cutNnz] at *; omega
          rw [List.getElem_append_right (by rw [List.length_map, hfsFl]; omega)]
          simp only [List.length_map, List.getElem_map]
          have hsub : cutNnz + I.m + (p - (cutNnz + I.m)) = p := by omega
          have := (hltTail (p - (cutNnz + I.m)) hr).2.1
          rw [hsub] at this
          rw [this, hbl_map]
          have hidx_eq : p - (fsRowsOf c nG).flatten.length = p - (cutNnz + I.m) := by omega
          simp only [hidx_eq, Coordinates.read, List.getElem?_map,
            List.getElem?_eq_getElem (show p - (cutNnz + I.m) < blkLoadsFin.length by rw [hblFin_len]; exact hr),
            Option.map_some, Option.getD_some]
    · -- 3. `locEnds = (ts.map fun t => t.2.1).flatten`
      dsimp only
      have hts_loc : (ts.map fun t => t.2.1).flatten =
          fsLocEndsOf c nG ++
          ((List.range I.J).map fun r => Coordinates.read x.2.2.1.2.2 (Coordinates.read x.2.2.1.2.1 r) + 1) := by
        rw [← hcost_locEnds]
        dsimp only [ts, gRows, fsLocEndsOf]
        rw [LocalBlock.rowsWith, List.map_ofFn, List.map_ofFn, hofFn_q, List.flatten_append,
          List.flatten_append, hfs_sp, List.map_append, List.flatten_append]
        congr 1
        · congr 1
          · rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
            dsimp only [Function.comp_def]; rw [hts_at_flow e]
          · rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
            dsimp only [Function.comp_def]; rw [hts_at_slack e]
        · congr 1; apply List.map_congr_left; intro B _
          dsimp only [Function.comp_def]; rw [hts_at_cost B]
      rw [hts_loc]
      apply List.ext_getElem
      · dsimp only [cutNnz] at hlt3 hfsLoc ⊢; simp [hlt3, hfsLoc]
      · intro p hp1 hp2
        have hread : st2.2.2.1[p]'hp1 = Coordinates.read st2.2.2.1 p := by
          simp [Coordinates.read, List.getElem?_eq_getElem hp1]
        rw [hread]
        by_cases hp : p < cutNnz + I.m
        · rw [List.getElem_append_left (by omega)]
          exact (hst2_pre p hp).2.2.1
        · have hr : p - (cutNnz + I.m) < I.J := by omega
          rw [List.getElem_append_right (by omega)]
          have hsub : cutNnz + I.m + (p - (cutNnz + I.m)) = p := by omega
          have := (hltTail (p - (cutNnz + I.m)) hr).2.2.1
          rw [hsub] at this
          rw [this]
          have hidx_eq : p - (fsLocEndsOf c nG).length = p - (cutNnz + I.m) := by omega
          simp [hidx_eq]
    · -- 4a. `gbtHdrEndsList = (Segments.encode (ts.map fun t => t.2.2)).1`
      dsimp only [Segments.encode]
      rw [endsFrom_eq_prefixEnds, List.map_map]
      change gbtHdrEndsList ((I.m, I.K, cutNnz), x.2.2.2.1.1, x.2.2.1.1) =
        Segments.prefixEnds 0 (ts.map fun t => t.2.2.length)
      rw [hts_pay_lens]
      exact hgbtHdrEnds_eq
    · -- 4b. `unpackIncidentRows = (ts.map fun t => t.2.2).flatten`
      dsimp only [Segments.encode]
      have hts_pay : (ts.map fun t => t.2.2).flatten =
          fsPayOf c nG ++
          (blkLoadsFin.map fun l =>
            (2 * I.m + l.val, slot (blockIx c (.inr (.inr (I.block l)))) (coordIx c (.inr (.inr l))), (nG / 4, 0))) := by
        dsimp only [ts, gRows, fsPayOf]
        rw [LocalBlock.rowsWith, List.map_ofFn, List.map_ofFn, hofFn_q, List.flatten_append,
          List.flatten_append]
        have hr_sp : List.range (2 * I.m) =
            (List.finRange I.m).map Fin.val ++ (List.finRange I.m).map (fun e => I.m + e.val) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            by_cases h1 : i < I.m
            · rw [List.getElem_append_left (by simp [h1])]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; omega
        rw [hr_sp, List.map_append, List.flatten_append, List.map_map, List.map_map]
        congr 1
        · congr 1
          · congr 1; apply List.map_congr_left; intro e _
            dsimp only [Function.comp_def]
            rw [hts_at_flow e]
            have hget : (fsRowsOf c nG).getD e.val [] = expectedPrimalRow c nG (coordIx c (.inl e)) := by
              simp [fsRowsOf, List.getD_eq_getElem?_getD, e.isLt, show e.val < 2 * I.m by omega]
            rw [hget]
          · congr 1; apply List.map_congr_left; intro e _
            dsimp only [Function.comp_def]
            rw [hts_at_slack e]
            have hget : (fsRowsOf c nG).getD (I.m + e.val) [] = expectedPrimalRow c nG (coordIx c (.inr (.inl e))) := by
              have hlt : I.m + e.val < 2 * I.m := by omega
              have hnot : ¬(I.m + e.val < I.m) := by omega
              have hsub : I.m + e.val - I.m = e.val := by omega
              simp [fsRowsOf, List.getD_eq_getElem?_getD, hlt, hnot, hsub]
            rw [hget]
        · dsimp only [blkLoadsFin]
          rw [List.map_flatMap, List.flatMap_def]
          congr 1; apply List.map_congr_left; intro B _
          dsimp only [Function.comp_def]
          rw [hts_at_cost B]
          apply List.map_congr_left; intro l hl
          have hlB : I.block l = B := by simpa using (List.mem_filter.mp hl).2
          rw [hlB]
      rw [hts_pay]
      apply List.ext_getElem
      · simp [unpackIncidentRows, hfsPay, hblFin_len]
      · intro p hp1 hp2
        simp only [unpackIncidentRows, List.getElem_map, List.getElem_range]
        by_cases hp : p < cutNnz + I.m
        · rw [List.getElem_append_left (by omega)]
          exact (hst2_pre p hp).2.2.2
        · have hr : p - (cutNnz + I.m) < I.J := by simp [unpackIncidentRows] at hp1; omega
          rw [List.getElem_append_right (by omega)]
          simp only [hfsPay, List.getElem_map]
          have hsub : cutNnz + I.m + (p - (cutNnz + I.m)) = p := by omega
          have := (hltTail (p - (cutNnz + I.m)) hr).2.2.2
          rw [hsub] at this
          rw [this]
          set l := blkLoadsFin[p - (cutNnz + I.m)]'(by omega)
          have hread_l : Coordinates.read x.2.2.1.2.1 (p - (cutNnz + I.m)) = l.val := by
            rw [hbl_map]
            simp only [Coordinates.read, List.getElem?_map,
              List.getElem?_eq_getElem (show p - (cutNnz + I.m) < blkLoadsFin.length by rw [hblFin_len]; exact hr),
              Option.map_some, Option.getD_some, l]
          rw [hread_l, hlSlot l]

/-! ## Step 4: `leavesList_spec` and `buildHeadTail_spec` -/

theorem leavesList_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (x : LeavesIn) (primalFn : Fin c.saddle.N → ℕ)
    (pt : PriceTable)
    (hdims : x.1.1 = I.m ∧ x.1.2.1 = I.K ∧ x.1.2.2.1 = c.saddle.p ∧ x.1.2.2.2.1 = c.saddle.q)
    (hptCols : x.2.1 = List.ofFn (PriceTable.column c.saddle x.1.2.2.2.2))
    (hptRep : pt.2.2 = List.ofFn (PriceTable.column c.saddle x.1.2.2.2.2))
    (hwt : x.2.2.1 = List.ofFn (Seed.weight c.saddle x.1.2.2.2.2
      (ColumnMasses.canonicalGrid c.saddle x.1.2.2.2.2)))
    (hbs : ∀ B : Fin I.K, Coordinates.read x.2.2.2.1 B.val = ascSize c (blockIx c (.inr (.inr B))))
    (hbh : ∀ i : Fin c.saddle.q, (Coordinates.read x.2.2.2.2 i.val).2.2.2 =
      ∑ a with c.saddle.blk a = i, primalFn a)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a)) :
    let nG := x.1.2.2.2.2
    leavesList x = List.ofFn (Seed.leaf c.saddle nG pt
      (ColumnMasses.canonicalGrid c.saddle nG) (Words.Runtime.Setup.members c.saddle)
      (offsetWords primalFn)) := by
  intro nG
  rcases hdims with ⟨hm, hK, hp, hq⟩
  apply List.ext_getElem
  · simp [leavesList, hp, hq]
  · intro idx h1 h2
    simp only [leavesList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    unfold leafEntry
    dsimp only
    rw [hm, hp, hq]
    have hidx : idx < c.saddle.p + c.saddle.q + c.saddle.p := by
      simp [leavesList, hp, hq] at h1; exact h1
    by_cases hlt1 : idx < c.saddle.p
    · rw [if_pos hlt1]
      set j : Fin c.saddle.p := ⟨idx, hlt1⟩
      have hfin : (⟨idx, hidx⟩ : Fin (c.saddle.p + c.saddle.q + c.saddle.p)) =
          Fin.castAdd c.saddle.p (Fin.castAdd c.saddle.q j) := rfl
      rw [hfin]
      simp only [Seed.leaf, Fin.addCases_left, Seed.column, Storage.read, hptRep, hptCols, hwt]
      simp [Coordinates.read, hlt1, j, nG]
    · by_cases hlt2 : idx < c.saddle.p + c.saddle.q
      · rw [if_neg hlt1, if_pos hlt2]
        set i : Fin c.saddle.q := ⟨idx - c.saddle.p, by omega⟩
        have hfin : (⟨idx, hidx⟩ : Fin (c.saddle.p + c.saddle.q + c.saddle.p)) =
            Fin.castAdd c.saddle.p (Fin.natAdd c.saddle.p i) := by
          apply Fin.ext; simp [i]; omega
        rw [hfin]
        simp only [Seed.leaf, Fin.addCases_left, Fin.addCases_right]
        rw [BlockMass.mass_sum, List.map_map]
        have hbl : ∀ a : Fin c.saddle.N,
            Engine.FixedGrid.Price.blockLeaf nG (0, 0) (offsetWords primalFn a) =
              200 * (nG * (nG + primalFn a)) := by
          intro a
          unfold Engine.FixedGrid.Price.blockLeaf offsetWords FixedGrid.normalize FixedGrid.magnitude
          simp
        simp_rw [Function.comp_def, hbl]
        have hsum_eq : ((Words.Runtime.Setup.members c.saddle i).map fun a =>
            200 * (nG * (nG + primalFn a))).sum =
            200 * (nG * (nG * ascSize c i + ∑ a with c.saddle.blk a = i, primalFn a)) := by
          have hnd : (Words.Runtime.Setup.members c.saddle i).Nodup :=
            (List.nodup_finRange _).filter _
          have hto : (Words.Runtime.Setup.members c.saddle i).toFinset =
              univ.filter (fun a => c.saddle.blk a = i) := by
            ext a; simp [Words.Runtime.Setup.members]
          rw [← List.sum_toFinset _ hnd, hto]
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          have hcard : (univ.filter fun a => c.saddle.blk a = i).card = ascSize c i := by
            unfold ascSize Fiber; exact (Fintype.card_subtype _).symm
          rw [hcard, Nat.mul_comm (ascSize c i) nG]
        rw [hsum_eq]
        have hsz : (if i.val < 2 * I.m then 1 else Coordinates.read x.2.2.2.1 (i.val - 2 * I.m)) =
            ascSize c i := by
          rcases blockIx_cases c i with ⟨e, hi_eq, he⟩ | ⟨e, hi_eq, he⟩ | ⟨B, hi_eq, hB⟩
          · rw [hi_eq, if_pos (by omega)]; exact (fiber_flow c hblk e).1.symm
          · rw [hi_eq, if_pos (by omega)]; exact (fiber_slack c hblk e).1.symm
          · rw [hi_eq, if_neg (by omega), show (blockIx c (.inr (.inr B))).val - 2 * I.m = B.val by omega]
            exact hbs B
        have hf0 := hbh i
        change 200 * (nG * (nG * (if i.val < 2 * I.m then 1 else Coordinates.read x.2.2.2.1 (i.val - 2 * I.m)) +
          (Coordinates.read x.2.2.2.2 i.val).2.2.2)) = _
        rw [hsz, hf0]
      · rw [if_neg hlt1, if_neg hlt2]
        set j : Fin c.saddle.p := ⟨idx - (c.saddle.p + c.saddle.q), by omega⟩
        have hfin : (⟨idx, hidx⟩ : Fin (c.saddle.p + c.saddle.q + c.saddle.p)) =
            Fin.natAdd (c.saddle.p + c.saddle.q) j := by
          apply Fin.ext; simp [j]; omega
        rw [hfin]
        simp only [Seed.leaf, Fin.addCases_right, Seed.column, Storage.read, hptRep, hptCols]
        unfold Updates.columnUpdate Engine.FixedGrid.Price.columnLeaf FixedGrid.normalize FixedGrid.magnitude
        simp [Coordinates.read, j.isLt, j, nG]

/-- Master specification of `Tables.buildHeadTail`: exact equality with `(Trial.headOf ctx l (ascSlot c)).2`. -/
theorem buildHeadTail_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    (c : Call d q overlap) (hk : BlockWidth I k) {Ctx : Type} (ctx : Ctx)
    (l : CallSetup.ApproxLocal c hk) (x : TablesIn)
    (hdims : x.1.1 = I.m ∧ x.1.2.1 = I.J ∧ x.1.2.2.1 = I.K ∧
      x.1.2.2.2.1 = c.cuts.length ∧ x.1.2.2.2.2 = l.n)
    (hmu : 0 < x.2.1.2 ∧ c.saddle.mu = (x.2.1.1 : ℝ) / x.2.1.2)
    (hhead : x.2.2.1 =
      let t := CallSetup.reference c hk
      (ceilReal (l.n * l.n) (Rbcd.Budget.rate t.U (t.s * t.k)), ceilReal l.n (Rbcd.Budget.cutoff t.U),
        Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t l.n, (callPlan c k).K,
        (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊))
    (hedges : x.2.2.2.1 = List.ofFn fun e : Fin I.m => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hbEnds : x.2.2.2.2.1.1 = Segments.prefixEnds 0
      (List.ofFn fun B : Fin I.K => ascSize c (blockIx c (.inr (.inr B)))))
    (hbLoads : x.2.2.2.2.1.2.1 = ((List.finRange I.K).flatMap fun B =>
      ((List.finRange I.J).filter fun j => decide (I.block j = B)).map Fin.val))
    (hlSlot : ∀ j : Fin I.J, Coordinates.read x.2.2.2.2.1.2.2.1 j.val =
      slotsBy c.saddle (ascSize c) (ascOrder c) (blockIx c (.inr (.inr (I.block j))))
        (coordIx c (.inr (.inr j))))
    (hbSize : ∀ B : Fin I.K, Coordinates.read x.2.2.2.2.1.2.2.2 B.val =
      ascSize c (blockIx c (.inr (.inr B))))
    (hprimal : ∀ a : Fin c.saddle.N, Coordinates.read x.2.2.2.2.2.1.1 a.val = l.words.primal a)
    (hbh : ∀ i : Fin c.saddle.q, (Coordinates.read x.2.2.2.2.2.1.2 i.val).2.2.2 =
      ∑ a with c.saddle.blk a = i, l.words.primal a)
    (hmatCols : x.2.2.2.2.2.2.1.1 = List.ofFn (PriceTable.column c.saddle l.n))
    (hmatWts : x.2.2.2.2.2.2.1.2 = List.ofFn (Seed.weight c.saddle l.n
      (ColumnMasses.canonicalGrid c.saddle l.n)))
    (hmatWords : (height c.saddle.q, x.2.2.2.2.2.2.2.1.1,
      x.2.2.2.2.2.2.2.1.2.1, x.2.2.2.2.2.2.2.1.2.2) =
      (ColumnMasses.canonicalGrid c.saddle l.n).words)
    (hcre : x.2.2.2.2.2.2.2.2.1 = Segments.prefixEnds 0
      (List.ofFn fun r : Fin (2 * I.m) => (expectedCutRow c l.n r.val).length))
    (hcrf : x.2.2.2.2.2.2.2.2.2.1 = (List.range (2 * I.m)).flatMap (expectedCutRow c l.n))
    (hflv : ∀ e : Fin I.m, Coordinates.read x.2.2.2.2.2.2.2.2.2.2 e.val =
      truncateReal l.n (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e)))))
    (hmem : ∀ i, Words.Runtime.Setup.members c.saddle i =
      (List.finRange c.saddle.N).filter fun a => decide (c.saddle.blk a = i))
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a) :
    buildHeadTail x = (Trial.headOf ctx l (slotsBy c.saddle (ascSize c) (ascOrder c))).2 := by
  rcases hdims with ⟨hm, hJ, hK, hL, hnG⟩
  have hp_eq : c.cuts.length + I.J = c.saddle.p := card_p c
  have hq_eq : 2 * I.m + I.K = c.saddle.q := by have := card_q c; omega
  have hN_eq : 2 * I.m + I.J = c.saddle.N := by have := card_N c; omega
  have hpg := buildPrimalAndGbt_spec c
    ((x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2),
     x.2.2.2.1, (x.2.2.2.2.1.1, x.2.2.2.2.1.2.1, x.2.2.2.2.1.2.2.1),
     x.2.2.2.2.2.2.2.2, x.2.2.2.2.2.1.1)
    l.words.primal ⟨hm, hJ, hK, hL⟩ hedges hbEnds hbLoads hlSlot
    (hnG.symm ▸ hcre) (hnG.symm ▸ hcrf) (hnG.symm ▸ hflv) hprimal hmem hblk hM
  dsimp only at hpg
  rw [hnG] at hpg
  have hmu_tr : truncSigned l.n (x.2.1.1, 0) x.2.1.2 = truncateReal l.n c.saddle.mu := by
    refine (Arith.truncSigned_eq l.n (x.2.1.1, 0) x.2.1.2).trans ?_
    congr 1; unfold raw; simp [hmu.2]
  have hpt_eq : (x.2.2.1.2.2.2.2.2.2.2, truncSigned l.n (x.2.1.1, 0) x.2.1.2,
      x.2.2.2.2.2.2.1.1) = l.table := by
    rw [hhead, hmu_tr, hmatCols]
    unfold CallSetup.ApproxLocal.table PriceTable.ofGrid
    rfl
  have hleaves := leavesList_spec c
    ((I.m, I.K, c.saddle.p, c.saddle.q, l.n),
     x.2.2.2.2.2.2.1.1, x.2.2.2.2.2.2.1.2, x.2.2.2.2.1.2.2.2, x.2.2.2.2.2.1.2)
    l.words.primal l.table ⟨rfl, rfl, rfl, rfl⟩ hmatCols rfl hmatWts hbSize hbh hblk
  dsimp only at hleaves
  have hclog_top : Arith.clogAndPow2 (c.saddle.p + c.saddle.q + c.saddle.p) =
      (height (c.saddle.p + c.saddle.q + c.saddle.p), paddedCount (c.saddle.p + c.saddle.q + c.saddle.p)) := by
    exact Prod.ext (Arith.clogAndPow2_fst _) (Arith.clogAndPow2_snd _)
  have hclog_q : (Arith.clogAndPow2 c.saddle.q).1 = height c.saddle.q :=
    Arith.clogAndPow2_fst _
  have hsTab_eq : buildTables (height c.saddle.q, x.2.2.2.2.2.2.2.1.1,
      x.2.2.2.2.2.2.2.1.2.1, x.2.2.2.2.2.2.2.1.2.2) =
      (ColumnMasses.canonicalGrid c.saddle l.n).tables := by
    rw [hmatWords]; rfl
  unfold buildHeadTail
  dsimp only
  rw [hm, hJ, hK, hL, hnG]
  rw [hm, hJ, hK, hL] at hpg
  generalize hpg_gen : buildPrimalAndGbt ((I.m, I.J, I.K, c.cuts.length, l.n),
    x.2.2.2.1, (x.2.2.2.2.1.1, x.2.2.2.2.1.2.1, x.2.2.2.2.1.2.2.1),
    x.2.2.2.2.2.2.2.2, x.2.2.2.2.2.1.1) = pg at hpg ⊢
  rw [hp_eq, hq_eq, hN_eq, hclog_top, hclog_q, hsTab_eq, hleaves, hpt_eq,
    hpg.1, hpg.2, hhead, hmatWts]
  unfold Trial.headOf CallSetup.ApproxLocal.layout Words.Runtime.Setup.layout
    layoutFor Layout.env Words.Runtime.Setup.initialWith Seed.image
  rfl

/-! ## Step 5: Volume and work bound helpers -/

theorem cuts_length_le_volume_part {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) :
    c.cuts.length ≤ (c.cuts.map fun C => ∑ v ∈ C, (1 +
      if h : v.val < I.n then (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card
      else 2)).sum := by
  have hne : ∀ C ∈ c.cuts, 1 ≤ ∑ v ∈ C, (1 +
      if h : v.val < I.n then (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card
      else 2) := by
    intro C hC
    obtain ⟨v, hv⟩ := c.reply.property.nonempty C hC
    have h1 : 1 ≤ 1 + if h : v.val < I.n then
        (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card else 2 :=
      Nat.le_add_right 1 _
    exact h1.trans (Finset.single_le_sum
      (f := fun u : Fin (I.n + I.m) => 1 + if h : u.val < I.n then
        (univ.filter fun e => I.G.tail e = ⟨u.val, h⟩ ∨ I.G.head e = ⟨u.val, h⟩).card else 2)
      (fun _ _ => Nat.zero_le _) hv)
  have aux : ∀ (l : List (Finset (Fin (I.n + I.m)))) (f : Finset (Fin (I.n + I.m)) → ℕ),
      (∀ C ∈ l, 1 ≤ f C) → l.length ≤ (l.map f).sum := by
    intro l f hf
    induction l with
    | nil => simp
    | cons C Cs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hf C (List.mem_cons_self)
      have h2 := ih (fun X hX => hf X (List.mem_cons_of_mem C hX))
      omega
  exact aux c.cuts _ hne

theorem cutNnz_add_le_nnz {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a) :
    ((List.range (2 * I.m)).flatMap (expectedCutRow c nG)).length + I.m + I.J =
      (univ.filter fun a : Fin c.saddle.N × Fin c.saddle.p => c.saddle.M a.1 a.2 ≠ 0).card := by
  rw [← PrimalTable.canonical_nnz c.saddle nG]
  rw [primalTable_canonical_eq_ofRows, (PrimalTable.ofRows_size _).2, List.length_flatten,
    List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  have hsum : (∑ a : Fin c.saddle.N, (expectedPrimalRow c nG a).length) =
      (∑ e : Fin I.m, ((expectedCutRow c nG e.val).length + 1)) +
      (∑ e : Fin I.m, (expectedCutRow c nG (I.m + e.val)).length) +
      (∑ l : Fin I.J, 1) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective (coordIx c) (coordIx_bijective c))]
    simp only [Equiv.ofBijective_apply, Fintype.sum_sum_type, add_assoc]
    congr 1
    · apply Finset.sum_congr rfl; intro e _
      rw [expectedPrimalRow_flow c nG hM e]; simp
    · congr 1
      · apply Finset.sum_congr rfl; intro e _
        rw [expectedPrimalRow_slack c nG hM e]
      · apply Finset.sum_congr rfl; intro l _
        rw [expectedPrimalRow_load c nG hM l]; simp
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hflat : ((List.range (2 * I.m)).flatMap (expectedCutRow c nG)).length =
      (∑ e : Fin I.m, (expectedCutRow c nG e.val).length) +
      (∑ e : Fin I.m, (expectedCutRow c nG (I.m + e.val)).length) := by
    rw [List.length_flatMap]
    have hsp : List.range (2 * I.m) = List.range I.m ++ (List.range I.m).map (I.m + ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases h : i < I.m
        · rw [List.getElem_append_left (by simp [h])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    rw [hsp, List.map_append, List.sum_append, List.map_map]
    congr 1
    · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    · rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  omega

end

end BlockFlow.Word.Setup.TablesProof
