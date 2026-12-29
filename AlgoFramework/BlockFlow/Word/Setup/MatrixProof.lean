import BlockFlow.Word.Setup.CutsSweepProof

/-!
# Correctness of `Matrix.buildMatrix`

Proves that `Matrix.buildMatrix` produces the exact mathematical tables:
- `priceCols = List.ofFn (PriceTable.column c.saddle nG)`
- `weights = List.ofFn (Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG))`
- `(height c.saddle.q, colLens, flatKeys, flatMasses) = (ColumnMasses.canonicalGrid c.saddle nG).words`
- `(cutRowEnds, cutRowFlat)` passed through unchanged
- `flowLoadVals[e] = truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e))))`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.MatrixProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.NaturalSampler
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Impl BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts BlockFlow.Word.Setup.Matrix
open BlockFlow.Word.Setup.BlocksProof BlockFlow.Word.Setup.CutsProof
open BlockFlow.Word.Setup.CutsSweepProof
open SaddleSystem Finset
open scoped Classical

noncomputable section

/-! ## General helpers -/

/-- Two strictly increasing lists of natural numbers with the same elements are equal. -/
theorem list_eq_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b t₂ =>
      obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have ha_in : a = b ∨ a ∈ t₂ := by simpa using (hmem a).mp (by simp)
        have hb_in : b = a ∨ b ∈ t₁ := by simpa using (hmem b).mpr (by simp)
        rcases ha_in with rfl | ha'
        · rfl
        · rcases hb_in with rfl | hb'
          · rfl
          · have := ha_lt b hb'; have := hb_lt a ha'; omega
      subst hab
      congr 1
      apply ih ht₁ ht₂
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := (ha_lt x hx).ne'
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx)) with rfl | h
        · exact absurd rfl hne
        · exact h
      · intro hx
        have hne : x ≠ a := (hb_lt x hx).ne'
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx)) with rfl | h
        · exact absurd rfl hne
        · exact h

theorem pairwise_lt_map_of_strictMono {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f) :
    (List.ofFn f).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact hf (by exact hij)

theorem pairwise_lt_finRange_val (n : ℕ) :
    ((List.finRange n).map Fin.val).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, List.length_finRange] at hi hj
  simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Fin.val_mk]
  exact hij

theorem pairwise_lt_filter_finRange_val (n : ℕ) (p : Fin n → Bool) :
    (((List.finRange n).filter p).map Fin.val).Pairwise (· < ·) := by
  have hsub : List.Sublist (((List.finRange n).filter p).map Fin.val) ((List.finRange n).map Fin.val) :=
    (List.filter_sublist).map Fin.val
  exact (pairwise_lt_finRange_val n).sublist hsub

theorem truncateReal_quarter (nG : ℕ) :
    truncateReal nG (1 / 4 : ℝ) = (nG / 4, 0) := by
  unfold truncateReal
  rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  have hle : 4 * (nG / 4) ≤ nG := Nat.mul_div_le nG 4
  have hlt : nG < 4 * (nG / 4 + 1) := by omega
  have hleR : (4 : ℝ) * ((nG / 4 : ℕ) : ℝ) ≤ (nG : ℝ) := by exact_mod_cast hle
  have hltR : (nG : ℝ) < (4 : ℝ) * ((nG / 4 : ℕ) + 1 : ℝ) := by exact_mod_cast hlt
  constructor <;> linarith

theorem magnitude_truncateReal_quarter (nG : ℕ) :
    magnitude (truncateReal nG (1 / 4 : ℝ)) = nG / 4 := by
  rw [truncateReal_quarter]; simp [magnitude]

/-! ## Step 1: `buildLoadG` specification -/

theorem buildLoadG_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S nG hN hD : ℕ)
    (hD_pos : 0 < D) (hS_pos : 0 < S) (hhD_pos : 0 < hD)
    (loads : List ℕ) (loadRes : List Parts)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hh : c.params.h = (hN : ℝ) / hD)
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h)
    (hlres : ∀ l : Fin I.J,
      ((Coordinates.read loadRes l.val).1 : ℝ) - ((Coordinates.read loadRes l.val).2 : ℝ) =
        (S : ℝ) * (D : ℝ) * (I.A c.t.X (.inr (.inr l)) - I.rhs (.inr (.inr l)))) :
    let out := buildLoadG ((I.J, D, nG, hN, hD), loadRes, loads)
    out.length = I.J ∧
    ∀ l : Fin I.J, Coordinates.read out l.val =
      truncateReal nG (c.saddle.g (priceIx c (.inr l))) := by
  refine ⟨by simp [buildLoadG], fun l => ?_⟩
  have hgl := g_load_eq c D S hN hD hD_pos hS_pos hhD_pos loads loadRes hload hh hg hlres l
  simp only [buildLoadG, loadGEntry, Coordinates.read, List.getElem?_map,
    List.getElem?_range l.isLt, Option.map_some, Option.getD_some]
  rw [hgl]
  exact (truncSigned_eq nG ((Coordinates.read loadRes l.val).1 * hD, (Coordinates.read loadRes l.val).2 * hD)
    (4 * D * Coordinates.read loads l.val * hN)).trans (by congr 1)

/-! ## Step 2: Canonical grid characterization for cut columns and load columns -/

/-- Exact canonical `(blockKey, blockMass)` list for load column `l : Fin I.J`. -/
def expectedLoadCol {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (l : Fin I.J) : List (ℕ × ℕ) :=
  ((List.finRange I.m).filter fun e => decide (I.group e = l)).map (fun e =>
    (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)))))) ++
  [(2 * I.m + (I.block l).val, nG / 4)]

theorem expectedLoadCol_length {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (l : Fin I.J) :
    (expectedLoadCol c nG l).length = I.groupSize l + 1 := by
  unfold expectedLoadCol BlockInstance.groupSize
  simp only [List.length_append, List.length_map, List.length_singleton]
  congr 1

/-- For cut column `kk`, `ColumnMasses.canonicalGrid` matches `expectedCutCol`. -/
theorem canonicalGrid_cut_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) :
    let cols := ColumnMasses.canonicalGrid c.saddle nG
    let j := priceIx c (.inl kk)
    cols.len j = (expectedCutCol c nG kk).length ∧
    List.ofFn (fun r => (cols.key j r).val) = (expectedCutCol c nG kk).map Prod.fst ∧
    List.ofFn (cols.mass j) = (expectedCutCol c nG kk).map (fun e => valMag e.2) := by
  intro cols j
  have hMf := M_cut_formulas c S hS_pos flows slacks hflow hslack hM kk
  -- Characterize `mBlock i j` for each block `i`
  have hmBlock_flow : ∀ e : Fin I.m,
      c.saddle.mBlock (blockIx c (.inl e)) j = |c.saddle.M (coordIx c (.inl e)) j| := by
    intro e
    unfold SaddleSystem.mBlock
    have hfilt : (univ.filter fun a => c.saddle.blk a = blockIx c (.inl e)) =
        {coordIx c (.inl e)} := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        obtain ⟨x, rfl⟩ := exists_coordIx c a
        rw [hblk] at h
        have hbx := (blockIx_bijective c).1 h
        rcases x with e' | e' | l'
        · simp [blkOf] at hbx; rw [hbx]
        · simp [blkOf] at hbx
        · simp [blkOf] at hbx
      · intro h; rw [h, hblk]; rfl
    rw [hfilt, Finset.sum_singleton]
  have hmBlock_slack : ∀ e : Fin I.m,
      c.saddle.mBlock (blockIx c (.inr (.inl e))) j =
        |c.saddle.M (coordIx c (.inr (.inl e))) j| := by
    intro e
    unfold SaddleSystem.mBlock
    have hfilt : (univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inl e))) =
        {coordIx c (.inr (.inl e))} := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        obtain ⟨x, rfl⟩ := exists_coordIx c a
        rw [hblk] at h
        have hbx := (blockIx_bijective c).1 h
        rcases x with e' | e' | l'
        · simp [blkOf] at hbx
        · simp [blkOf] at hbx; rw [hbx]
        · simp [blkOf] at hbx
      · intro h; rw [h, hblk]; rfl
    rw [hfilt, Finset.sum_singleton]
  have hmBlock_cost : ∀ B : Fin I.K, c.saddle.mBlock (blockIx c (.inr (.inr B))) j = 0 := by
    intro B
    unfold SaddleSystem.mBlock
    apply Finset.sum_eq_zero; intro a ha
    have ha' : c.saddle.blk a = blockIx c (.inr (.inr B)) := (mem_filter.mp ha).2
    obtain ⟨x, rfl⟩ := exists_coordIx c a
    rw [hblk] at ha'
    have hbx := (blockIx_bijective c).1 ha'
    rcases x with e' | e' | l'
    · simp [blkOf] at hbx
    · simp [blkOf] at hbx
    · simp [j, hMf.2.2 l']
  -- Prove key list equality via `list_eq_of_pairwise_lt`
  have hkeys : List.ofFn (fun r => (cols.key j r).val) =
      (expectedCutCol c nG kk).map Prod.fst := by
    have h1 : (List.ofFn (fun r => (cols.key j r).val)).Pairwise (· < ·) :=
      pairwise_lt_map_of_strictMono _ (fun r₁ r₂ h => originalColumnKey_ordered c.saddle j h)
    have h2 : ((expectedCutCol c nG kk).map Prod.fst).Pairwise (· < ·) := by
      unfold expectedCutCol
      rw [List.map_map]
      exact pairwise_lt_filter_finRange_val (2 * I.m) (fun a => decide (cutEntryNz c kk a.val))
    apply list_eq_of_pairwise_lt h1 h2
    intro x
    simp only [List.mem_ofFn, expectedCutCol, List.map_map, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hmem : cols.key j r ∈ originalColumnSupport c.saddle j :=
        ((originalColumnSupport c.saddle j).orderIsoOfFin rfl r).2
      have hmb : c.saddle.mBlock (cols.key j r) j ≠ 0 := by
        simpa [originalColumnSupport] using hmem
      rcases blockIx_cases c (cols.key j r) with ⟨e, he, hval⟩ | ⟨e, he, hval⟩ | ⟨B, hB, _⟩
      · rw [he, hmBlock_flow e, abs_ne_zero] at hmb
        refine ⟨⟨e.val, by omega⟩, ?_, by simp [hval]⟩
        unfold cutEntryNz; rw [dif_pos e.isLt]; exact hmb
      · rw [he, hmBlock_slack e, abs_ne_zero] at hmb
        refine ⟨⟨I.m + e.val, by omega⟩, ?_, by simp [hval]⟩
        unfold cutEntryNz; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨I.m + e.val - I.m, by omega⟩ : Fin I.m) = e := Fin.ext (by simp)
        rw [heq]; exact hmb
      · rw [hB, hmBlock_cost B] at hmb; exact absurd rfl hmb
    · rintro ⟨a, hnz, rfl⟩
      unfold cutEntryNz at hnz
      by_cases ha1 : a.val < I.m
      · rw [dif_pos ha1] at hnz
        set e : Fin I.m := ⟨a.val, ha1⟩
        have hmb : c.saddle.mBlock (blockIx c (.inl e)) j ≠ 0 := by
          rw [hmBlock_flow e, abs_ne_zero]; exact hnz
        obtain ⟨r, hr⟩ := originalColumnKey_cover c.saddle j (blockIx c (.inl e)) hmb
        exact ⟨r, by change (originalColumnKey c.saddle j r).val = a.val; rw [hr, blockIx_flow_val]⟩
      · rw [dif_neg ha1, dif_pos a.isLt] at hnz
        set e : Fin I.m := ⟨a.val - I.m, by omega⟩
        have hmb : c.saddle.mBlock (blockIx c (.inr (.inl e))) j ≠ 0 := by
          rw [hmBlock_slack e, abs_ne_zero]; exact hnz
        obtain ⟨r, hr⟩ := originalColumnKey_cover c.saddle j (blockIx c (.inr (.inl e))) hmb
        refine ⟨r, ?_⟩
        change (originalColumnKey c.saddle j r).val = a.val
        rw [hr, blockIx_slack_val]
        simp [e]; omega
  have hlen : cols.len j = (expectedCutCol c nG kk).length := by
    have := congrArg List.length hkeys
    simpa using this
  -- Prove mass list equality elementwise
  have hmasses : List.ofFn (cols.mass j) = (expectedCutCol c nG kk).map (fun e => valMag e.2) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro r hr1 hr2
      simp only [List.length_ofFn] at hr1
      simp only [List.getElem_ofFn, List.getElem_map]
      have hk_at : (cols.key j ⟨r, hr1⟩).val = ((expectedCutCol c nG kk)[r]'(by simpa using hr2)).1 := by
        have := congrArg (fun l => l[r]?) hkeys
        simp only [List.getElem?_ofFn, hr1, ↓reduceDIte, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hr2 : r < (expectedCutCol c nG kk).length),
          Option.map_some, Option.some.injEq] at this
        exact this
      have hpair : (expectedCutCol c nG kk)[r]'(by simpa using hr2) =
          (((expectedCutCol c nG kk)[r]'(by simpa using hr2)).1,
            cutEntryVal c nG kk ((expectedCutCol c nG kk)[r]'(by simpa using hr2)).1) := by
        unfold expectedCutCol
        simp only [List.getElem_map]
      have hmem_e := List.getElem_mem (by simpa using hr2 : r < (expectedCutCol c nG kk).length)
      have ha_lt : ((expectedCutCol c nG kk)[r]'(by simpa using hr2)).1 < 2 * I.m := by
        unfold expectedCutCol at hmem_e ⊢
        obtain ⟨a, _, ha_eq⟩ := List.mem_map.mp hmem_e
        rw [← ha_eq]; exact a.isLt
      rw [hpair]; dsimp only
      rw [← hk_at]
      change blockGridMass c.saddle nG (cols.key j ⟨r, hr1⟩) j = _
      unfold blockGridMass
      rcases blockIx_cases c (cols.key j ⟨r, hr1⟩) with ⟨e, he, hval⟩ | ⟨e, he, hval⟩ | ⟨B, hB, hval⟩
      · rw [he, blockIx_flow_val]
        have hfilt : (univ.filter fun a => c.saddle.blk a = blockIx c (.inl e)) =
            {coordIx c (.inl e)} := by
          ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h; obtain ⟨x, rfl⟩ := exists_coordIx c a; rw [hblk] at h
            have hbx := (blockIx_bijective c).1 h
            rcases x with e' | e' | l'
            · simp [blkOf] at hbx; rw [hbx]
            · simp [blkOf] at hbx
            · simp [blkOf] at hbx
          · intro h; rw [h, hblk]; rfl
        rw [hfilt, Finset.sum_singleton]
        unfold cutEntryVal; rw [dif_pos e.isLt, valMag_truncateReal]
      · rw [he, blockIx_slack_val]
        have hfilt : (univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inl e))) =
            {coordIx c (.inr (.inl e))} := by
          ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h; obtain ⟨x, rfl⟩ := exists_coordIx c a; rw [hblk] at h
            have hbx := (blockIx_bijective c).1 h
            rcases x with e' | e' | l'
            · simp [blkOf] at hbx
            · simp [blkOf] at hbx; rw [hbx]
            · simp [blkOf] at hbx
          · intro h; rw [h, hblk]; rfl
        rw [hfilt, Finset.sum_singleton]
        unfold cutEntryVal; rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨I.m + e.val - I.m, by omega⟩ : Fin I.m) = e := Fin.ext (by simp)
        rw [heq, valMag_truncateReal]
      · omega
  exact ⟨hlen, hkeys, hmasses⟩

/-- For load column `l`, `ColumnMasses.canonicalGrid`, `PriceTable.column`, and `Seed.weight`
match `expectedLoadCol`. -/
theorem canonicalGrid_load_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S nG : ℕ) (hD_pos : 0 < D) (hS_pos : 0 < S)
    (flows loads : List ℕ) (coeff : List Parts)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hcoeff : ∀ e : Fin I.m, FixedGrid.value D (coeff.getD e.val default) = I.coeff e)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (l : Fin I.J) :
    let cols := ColumnMasses.canonicalGrid c.saddle nG
    let j := priceIx c (.inr l)
    let flowSum := (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
      magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j))).sum
    cols.len j = I.groupSize l + 1 ∧
    List.ofFn (fun r => (cols.key j r).val) = (expectedLoadCol c nG l).map Prod.fst ∧
    List.ofFn (cols.mass j) = (expectedLoadCol c nG l).map Prod.snd ∧
    (PriceTable.column c.saddle nG j).2 = flowSum + nG / 4 ∧
    Seed.weight c.saddle nG cols j =
      nG * (flowSum + (nG / 4) * ascSize c (blockIx c (.inr (.inr (I.block l))))) := by
  intro cols j flowSum
  have hMl := M_load_formulas c D S hD_pos hS_pos flows loads coeff hflow hload hcoeff hM l
  -- Helper: fiber singletons
  have hfib_flow : ∀ e : Fin I.m,
      (univ.filter fun a => c.saddle.blk a = blockIx c (.inl e)) = {coordIx c (.inl e)} := by
    intro e; ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; obtain ⟨x, rfl⟩ := exists_coordIx c a; rw [hblk] at h
      have hbx := (blockIx_bijective c).1 h
      rcases x with e' | e' | l' <;> simp [blkOf] at hbx
      rw [hbx]
    · intro h; rw [h, hblk]; rfl
  have hfib_slack : ∀ e : Fin I.m,
      (univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inl e))) =
        {coordIx c (.inr (.inl e))} := by
    intro e; ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; obtain ⟨x, rfl⟩ := exists_coordIx c a; rw [hblk] at h
      have hbx := (blockIx_bijective c).1 h
      rcases x with e' | e' | l' <;> simp [blkOf] at hbx
      rw [hbx]
    · intro h; rw [h, hblk]; rfl
  -- Characterize `mBlock i j` for each block `i`
  have hmBlock_flow : ∀ e : Fin I.m,
      c.saddle.mBlock (blockIx c (.inl e)) j = |c.saddle.M (coordIx c (.inl e)) j| := by
    intro e; unfold SaddleSystem.mBlock; rw [hfib_flow e, Finset.sum_singleton]
  have hmBlock_slack : ∀ e : Fin I.m,
      c.saddle.mBlock (blockIx c (.inr (.inl e))) j = 0 := by
    intro e; unfold SaddleSystem.mBlock; rw [hfib_slack e, Finset.sum_singleton]
    simp [j, hMl.2.2.1 e]
  have hmBlock_cost : ∀ B : Fin I.K,
      c.saddle.mBlock (blockIx c (.inr (.inr B))) j = if B = I.block l then 1 / 4 else 0 := by
    intro B
    unfold SaddleSystem.mBlock
    by_cases hBl : B = I.block l
    · subst hBl
      have hmem_l : coordIx c (.inr (.inr l)) ∈
          univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inr (I.block l))) := by
        simp [hblk, blkOf]
      rw [if_pos rfl, Finset.sum_eq_single (coordIx c (.inr (.inr l)))]
      · rw [hMl.2.2.2 l, if_pos rfl]; norm_num
      · intro a ha hne
        obtain ⟨x, rfl⟩ := exists_coordIx c a
        rcases x with e | e | l'
        · have ha' := (mem_filter.mp ha).2; rw [hblk] at ha'
          exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
        · have ha' := (mem_filter.mp ha).2; rw [hblk] at ha'
          exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
        · have hlne : l' ≠ l := fun h => hne (by rw [h])
          rw [hMl.2.2.2 l', if_neg hlne, abs_zero]
      · intro hnot; exact absurd hmem_l hnot
    · rw [if_neg hBl]
      apply Finset.sum_eq_zero; intro a ha
      have ha' := (mem_filter.mp ha).2
      obtain ⟨x, rfl⟩ := exists_coordIx c a
      rw [hblk] at ha'
      have hbx := (blockIx_bijective c).1 ha'
      rcases x with e | e | l'
      · simp [blkOf] at hbx
      · simp [blkOf] at hbx
      · simp [blkOf] at hbx
        have hlne : l' ≠ l := fun h => hBl (by rw [← hbx, h])
        rw [hMl.2.2.2 l', if_neg hlne, abs_zero]
  -- Block grid mass for each block
  have hmass_flow : ∀ e : Fin I.m,
      blockGridMass c.saddle nG (blockIx c (.inl e)) j =
        magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j)) := by
    intro e; unfold blockGridMass; rw [hfib_flow e, Finset.sum_singleton]
  have hmass_cost : blockGridMass c.saddle nG (blockIx c (.inr (.inr (I.block l)))) j = nG / 4 := by
    unfold blockGridMass
    have hmem_l : coordIx c (.inr (.inr l)) ∈
        univ.filter fun a => c.saddle.blk a = blockIx c (.inr (.inr (I.block l))) := by
      simp [hblk, blkOf]
    rw [Finset.sum_eq_single (coordIx c (.inr (.inr l)))]
    · rw [hMl.2.2.2 l, if_pos rfl, magnitude_truncateReal_quarter]
    · intro a ha hne
      obtain ⟨x, rfl⟩ := exists_coordIx c a
      rcases x with e | e | l'
      · have ha' := (mem_filter.mp ha).2; rw [hblk] at ha'
        exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
      · have ha' := (mem_filter.mp ha).2; rw [hblk] at ha'
        exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
      · have hlne : l' ≠ l := fun h => hne (by rw [h])
        rw [hMl.2.2.2 l', if_neg hlne]; simp [truncateReal, magnitude]
    · intro hnot; exact absurd hmem_l hnot
  -- Keys list equality
  have hkeys : List.ofFn (fun r => (cols.key j r).val) = (expectedLoadCol c nG l).map Prod.fst := by
    have h1 : (List.ofFn (fun r => (cols.key j r).val)).Pairwise (· < ·) :=
      pairwise_lt_map_of_strictMono _ (fun r₁ r₂ h => originalColumnKey_ordered c.saddle j h)
    have h2 : ((expectedLoadCol c nG l).map Prod.fst).Pairwise (· < ·) := by
      unfold expectedLoadCol
      rw [List.map_append, List.map_map, List.map_singleton]
      rw [List.pairwise_append]
      refine ⟨pairwise_lt_filter_finRange_val I.m (fun e => decide (I.group e = l)),
        by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Function.comp_apply] at ha
      obtain ⟨e, _, rfl⟩ := ha
      omega
    apply list_eq_of_pairwise_lt h1 h2
    intro x
    simp only [List.mem_ofFn, expectedLoadCol, List.map_append, List.map_map, List.map_singleton,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, List.mem_singleton, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hmem : cols.key j r ∈ originalColumnSupport c.saddle j :=
        ((originalColumnSupport c.saddle j).orderIsoOfFin rfl r).2
      have hmb : c.saddle.mBlock (cols.key j r) j ≠ 0 := by
        simpa [originalColumnSupport] using hmem
      rcases blockIx_cases c (cols.key j r) with ⟨e, he, hval⟩ | ⟨e, he, _⟩ | ⟨B, hB, hval⟩
      · rw [he, hmBlock_flow e, abs_ne_zero] at hmb
        left; exact ⟨e, (hMl.2.1 e).mp hmb, hval⟩
      · rw [he, hmBlock_slack e] at hmb; exact absurd rfl hmb
      · rw [hB, hmBlock_cost B] at hmb
        by_cases hBl : B = I.block l
        · right; rw [← hval, hBl]; omega
        · rw [if_neg hBl] at hmb; exact absurd rfl hmb
    · rintro (⟨e, hgl, rfl⟩ | rfl)
      · have hmb : c.saddle.mBlock (blockIx c (.inl e)) j ≠ 0 := by
          rw [hmBlock_flow e, abs_ne_zero]; exact (hMl.2.1 e).mpr hgl
        obtain ⟨r, hr⟩ := originalColumnKey_cover c.saddle j (blockIx c (.inl e)) hmb
        exact ⟨r, by change (originalColumnKey c.saddle j r).val = e.val; rw [hr, blockIx_flow_val]⟩
      · have hmb : c.saddle.mBlock (blockIx c (.inr (.inr (I.block l)))) j ≠ 0 := by
          rw [hmBlock_cost, if_pos rfl]; norm_num
        obtain ⟨r, hr⟩ := originalColumnKey_cover c.saddle j
          (blockIx c (.inr (.inr (I.block l)))) hmb
        refine ⟨r, ?_⟩
        change (originalColumnKey c.saddle j r).val = 2 * I.m + (I.block l).val
        rw [hr, blockIx_cost_val]; omega
  have hlen : cols.len j = I.groupSize l + 1 := by
    have := congrArg List.length hkeys
    simp only [List.length_ofFn, List.length_map, expectedLoadCol_length] at this
    exact this
  -- Masses list equality
  have hmasses : List.ofFn (cols.mass j) = (expectedLoadCol c nG l).map Prod.snd := by
    apply List.ext_getElem
    · simp [hlen, expectedLoadCol_length]
    · intro r hr1 hr2
      simp only [List.length_ofFn] at hr1
      simp only [List.getElem_ofFn, List.getElem_map]
      have hk_at : (cols.key j ⟨r, hr1⟩).val =
          ((expectedLoadCol c nG l)[r]'(by simpa using hr2)).1 := by
        have := congrArg (fun l' => l'[r]?) hkeys
        simp only [List.getElem?_ofFn, hr1, ↓reduceDIte, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hr2 : r < (expectedLoadCol c nG l).length),
          Option.map_some, Option.some.injEq] at this
        exact this
      set flList := ((List.finRange I.m).filter fun e => decide (I.group e = l)).map (fun e =>
        (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l))))))
      have hfl_len : flList.length = I.groupSize l := by
        have := expectedLoadCol_length c nG l
        unfold expectedLoadCol at this
        rw [List.length_append, List.length_singleton] at this
        dsimp only [flList]; omega
      have hfilt_len : ((List.finRange I.m).filter fun e => decide (I.group e = l)).length =
          I.groupSize l := by simpa [flList] using hfl_len
      change blockGridMass c.saddle nG (cols.key j ⟨r, hr1⟩) j = _
      by_cases hr_fl : r < I.groupSize l
      · have hpair : (expectedLoadCol c nG l)[r]'(by simpa using hr2) = flList[r]'(by omega) := by
          unfold expectedLoadCol
          exact List.getElem_append_left (by simp only [List.length_map, hfilt_len]; exact hr_fl)
        simp only [hpair] at hk_at ⊢
        simp only [flList, List.getElem_map] at hk_at ⊢
        set e0 := ((List.finRange I.m).filter fun e => decide (I.group e = l))[r]'(by omega)
        have hke : cols.key j ⟨r, hr1⟩ = blockIx c (.inl e0) :=
          Fin.ext (by rw [hk_at, blockIx_flow_val])
        rw [hke, hmass_flow e0]
      · have hr_eq : r = I.groupSize l := by omega
        have hpair : (expectedLoadCol c nG l)[r]'(by simpa using hr2) =
            (2 * I.m + (I.block l).val, nG / 4) := by
          unfold expectedLoadCol
          rw [List.getElem_append_right (by rw [hfl_len]; omega)]
          simp [hfl_len, hr_eq]
        simp only [hpair] at hk_at ⊢
        have hkb : cols.key j ⟨r, hr1⟩ = blockIx c (.inr (.inr (I.block l))) :=
          Fin.ext (by rw [hk_at, blockIx_cost_val]; omega)
        rw [hkb, hmass_cost]
  -- PriceTable total
  have htot : (PriceTable.column c.saddle nG j).2 = flowSum + nG / 4 := by
    unfold PriceTable.column; dsimp only
    rw [← Equiv.sum_comp (Equiv.ofBijective (coordIx c) (coordIx_bijective c))]
    simp only [Equiv.ofBijective_apply, Fintype.sum_sum_type]
    have hsl0 : (∑ e : Fin I.m, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inr (.inl e))) j))) = 0 := by
      apply Finset.sum_eq_zero; intro e _
      rw [hMl.2.2.1 e]; simp [truncateReal, magnitude]
    have hld : (∑ l' : Fin I.J, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inr (.inr l'))) j))) = nG / 4 := by
      rw [Finset.sum_eq_single l]
      · rw [hMl.2.2.2 l, if_pos rfl, magnitude_truncateReal_quarter]
      · intro l' _ hne; rw [hMl.2.2.2 l', if_neg hne]; simp [truncateReal, magnitude]
      · intro h; exact absurd (mem_univ l) h
    rw [hsl0, hld, zero_add]
    congr 1
    have hconv : ∀ (xs : List (Fin I.m)),
        ((xs.filter fun e => decide (I.group e = l)).map fun e =>
          magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j))).sum =
        (xs.map fun e =>
          magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons e rest ih =>
        rw [List.filter_cons]
        by_cases h : I.group e = l
        · simp [h, ih]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          have hM0 : c.saddle.M (coordIx c (.inl e)) j = 0 := by rw [hMl.1 e, if_neg h]
          rw [hM0]; simp [truncateReal, magnitude]
    dsimp only [flowSum]
    rw [hconv (List.finRange I.m), ← List.ofFn_eq_map, List.sum_ofFn]
  -- Seed weight
  have hwt : Seed.weight c.saddle nG cols j =
      nG * (flowSum + (nG / 4) * ascSize c (blockIx c (.inr (.inr (I.block l))))) := by
    unfold Seed.weight Seed.weighted Seed.entries
    congr 1
    rw [List.map_ofFn, List.sum_ofFn]
    dsimp only [Function.comp_def]
    have hlast : cols.len j = I.groupSize l + 1 := hlen
    -- Split sum into the first `groupSize l` terms (all dim 1) and the last term (cost block)
    have hdim_at : ∀ r : Fin (cols.len j),
        Seed.dimension c.saddle (cols.key j r) =
          if r.val < I.groupSize l then 1 else ascSize c (blockIx c (.inr (.inr (I.block l)))) := by
      intro r
      have hk_at : (cols.key j r).val =
          ((expectedLoadCol c nG l)[r.val]'(by rw [expectedLoadCol_length]; omega)).1 := by
        have := congrArg (fun l' => l'[r.val]?) hkeys
        simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [expectedLoadCol_length]; omega :
            r.val < (expectedLoadCol c nG l).length),
          Option.map_some, Option.some.injEq] at this
        exact this
      have hfl_len : (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
          (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j)))).length =
          I.groupSize l := by
        have := expectedLoadCol_length c nG l
        unfold expectedLoadCol at this
        rw [List.length_append, List.length_singleton] at this
        dsimp only [j]; omega
      have hfilt_len : ((List.finRange I.m).filter fun e => decide (I.group e = l)).length =
          I.groupSize l := by simpa using hfl_len
      by_cases hr : r.val < I.groupSize l
      · rw [if_pos hr]
        have hpair : (expectedLoadCol c nG l)[r.val]'(by rw [expectedLoadCol_length]; omega) =
            (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
              (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j))))[r.val]'(by
                omega) := by
          unfold expectedLoadCol
          exact List.getElem_append_left (by simp only [List.length_map, hfilt_len]; exact hr)
        simp only [hpair, List.getElem_map] at hk_at
        set e0 := ((List.finRange I.m).filter fun e => decide (I.group e = l))[r.val]'(by
          omega)
        have hke : cols.key j r = blockIx c (.inl e0) :=
          Fin.ext (by rw [hk_at, blockIx_flow_val])
        rw [hke]; unfold Seed.dimension
        exact (Fintype.card_subtype _).symm.trans (fiber_flow c hblk e0).1
      · rw [if_neg hr]
        have hr_eq : r.val = I.groupSize l := by omega
        have hpair : (expectedLoadCol c nG l)[r.val]'(by rw [expectedLoadCol_length]; omega) =
            (2 * I.m + (I.block l).val, nG / 4) := by
          unfold expectedLoadCol
          rw [List.getElem_append_right (by rw [hfl_len]; omega)]
          simp [hfl_len, hr_eq]
        simp only [hpair] at hk_at
        have hkb : cols.key j r = blockIx c (.inr (.inr (I.block l))) :=
          Fin.ext (by rw [hk_at, blockIx_cost_val]; omega)
        rw [hkb]; unfold Seed.dimension
        exact (Fintype.card_subtype _).symm
    have hsum_eq : (∑ r : Fin (cols.len j), cols.mass j r * Seed.dimension c.saddle (cols.key j r)) =
        (((expectedLoadCol c nG l).map Prod.snd).take (I.groupSize l)).sum +
        (nG / 4) * ascSize c (blockIx c (.inr (.inr (I.block l)))) := by
      have hmas_at : ∀ r : Fin (cols.len j),
          cols.mass j r = ((expectedLoadCol c nG l).map Prod.snd)[r.val]'(by
            rw [List.length_map, expectedLoadCol_length]; omega) := by
        intro r
        have := congrArg (fun l' => l'[r.val]?) hmasses
        simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte,
          List.getElem?_eq_getElem (by rw [List.length_map, expectedLoadCol_length]; omega :
            r.val < ((expectedLoadCol c nG l).map Prod.snd).length),
          Option.some.injEq] at this
        exact this
      rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_castSucc]
      congr 1
      · have hL : (∑ r : Fin (I.groupSize l),
            cols.mass j ((finCongr hlen.symm) r.castSucc) *
              Seed.dimension c.saddle (cols.key j ((finCongr hlen.symm) r.castSucc))) =
            ∑ r : Fin (I.groupSize l),
              ((expectedLoadCol c nG l).map Prod.snd)[r.val]'(by
                rw [List.length_map, expectedLoadCol_length]; omega) := by
          apply Finset.sum_congr rfl; intro r _
          rw [hdim_at, if_pos (by simp [finCongr]), mul_one, hmas_at]
          rfl
        rw [hL]
        have htake : ((expectedLoadCol c nG l).map Prod.snd).take (I.groupSize l) =
            List.ofFn fun r : Fin (I.groupSize l) =>
              ((expectedLoadCol c nG l).map Prod.snd)[r.val]'(by
                rw [List.length_map, expectedLoadCol_length]; omega) := by
          apply List.ext_getElem
          · simp [expectedLoadCol_length]
          · intro i hi1 hi2; simp
        rw [htake, List.sum_ofFn]
      · rw [hdim_at, if_neg (by simp [finCongr]), hmas_at]
        congr 1
        simp only [finCongr_apply, Fin.val_cast, Fin.val_last, List.getElem_map]
        have hfl_len : (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
            (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j)))).length =
            I.groupSize l := by
          have := expectedLoadCol_length c nG l
          unfold expectedLoadCol at this
          rw [List.length_append, List.length_singleton] at this
          dsimp only [j]; omega
        unfold expectedLoadCol
        rw [List.getElem_append_right (by rw [hfl_len])]
        simp [hfl_len]
    rw [hsum_eq]
    congr 1
    have hfl_len : (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
        magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j))).length = I.groupSize l := by
      have := expectedLoadCol_length c nG l
      unfold expectedLoadCol at this
      rw [List.length_append, List.length_singleton] at this
      simpa [j] using (by omega : (((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
        (e.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)))))).length = I.groupSize l)
    have htk : ((expectedLoadCol c nG l).map Prod.snd).take (I.groupSize l) =
        ((List.finRange I.m).filter fun e => decide (I.group e = l)).map fun e =>
          magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) j)) := by
      unfold expectedLoadCol
      rw [List.map_append, List.map_map, List.take_append_of_le_length (by
        simpa [Function.comp_def, j] using hfl_len.ge)]
      exact List.take_of_length_le (by simpa [Function.comp_def, j] using hfl_len.le)
    rw [htk]
  exact ⟨hlen, hkeys, hmasses, htot, hwt⟩

/-! ## Step 3: `loadColStep` fold specification -/

private theorem groupEdges_props {I : BlockInstance}
    (gEnds gEdges : List ℕ)
    (hgEndsL : gEnds.length = I.J) (hgEdgesL : gEdges.length = I.m)
    (hgSlice : ∀ l : Fin I.J, Segments.slice (gEnds, gEdges) l.val =
      (List.range I.m).filter fun e =>
        if h : e < I.m then decide (I.group ⟨e, h⟩ = l) else false)
    (hgPref : gEnds = Segments.prefixEnds 0 (List.ofFn fun l : Fin I.J => I.groupSize l)) :
    (∀ l : Fin I.J, Segments.start (gEnds, gEdges) l.val ≤ Coordinates.read gEnds l.val) ∧
    (∀ l : Fin I.J, Coordinates.read gEnds l.val ≤ I.m) ∧
    (I.J = 0 ∧ I.m = 0 ∨ 0 < I.J ∧ Coordinates.read gEnds (I.J - 1) = I.m) := by
  have hpe_get : ∀ (base : ℕ) (cs : List ℕ) (i : ℕ) (hi : i < cs.length),
      (Segments.prefixEnds base cs)[i]? = some (base + (cs.take (i + 1)).sum) := by
    intro base cs
    induction cs generalizing base with
    | nil => intro i hi; simp at hi
    | cons a rest ih =>
      intro i hi
      cases i with
      | zero => simp [Segments.prefixEnds, Kernel.scanResult]
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        simpa [Segments.prefixEnds, Kernel.scanResult, Nat.add_assoc] using ih (base + a) i hi'
  have hsum_gs : (List.ofFn fun l : Fin I.J => I.groupSize l).sum = I.m := by
    rw [List.sum_ofFn]
    unfold BlockInstance.groupSize
    have := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := (univ : Finset (Fin I.m)))
      (t := (univ : Finset (Fin I.J))) (fun _ _ => mem_univ _)
    simpa using this.symm
  have hread : ∀ l : Fin I.J, Coordinates.read gEnds l.val =
      ((List.ofFn fun j : Fin I.J => I.groupSize j).take (l.val + 1)).sum := by
    intro l
    rw [hgPref]
    have hlt : l.val < (List.ofFn fun j : Fin I.J => I.groupSize j).length := by simp
    rw [Coordinates.read, hpe_get 0 _ l.val hlt, Option.getD_some, Nat.zero_add]
  refine ⟨fun l => ?_, fun l => ?_, ?_⟩
  · cases hl : l.val with
    | zero => simp [Segments.start]
    | succ k =>
      have hst : Segments.start (gEnds, gEdges) (k + 1) = Coordinates.read gEnds k := rfl
      have hread_l : Coordinates.read gEnds (k + 1) =
          ((List.ofFn fun j : Fin I.J => I.groupSize j).take (k + 1 + 1)).sum := by
        rw [← hl]; exact hread l
      have htk := List.take_succ_eq_append_getElem
        (l := List.ofFn fun j : Fin I.J => I.groupSize j) (i := k + 1) (by simp; omega)
      rw [hst, hread ⟨k, by omega⟩, hread_l, htk, List.sum_append]
      dsimp only
      omega
  · rw [hread l, ← hsum_gs]
    have hsp := List.take_append_drop (l.val + 1) (List.ofFn fun j : Fin I.J => I.groupSize j)
    have := congrArg List.sum hsp
    rw [List.sum_append] at this; omega
  · by_cases hJ : I.J = 0
    · left; refine ⟨hJ, ?_⟩
      by_contra hm0
      have e0 : Fin I.m := ⟨0, Nat.pos_of_ne_zero hm0⟩
      exact absurd (I.group e0).isLt (by omega)
    · right; refine ⟨by omega, ?_⟩
      have hJ1 : I.J - 1 < I.J := by omega
      rw [hread ⟨I.J - 1, hJ1⟩]
      have htk : (List.ofFn fun j : Fin I.J => I.groupSize j).take (I.J - 1 + 1) =
          List.ofFn fun j : Fin I.J => I.groupSize j :=
        List.take_of_length_le (by simp; omega)
      rw [htk, hsum_gs]

theorem loadColFold_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S nG : ℕ) (hD_pos : 0 < D) (hS_pos : 0 < S)
    (gEnds gEdges blockOf blockSize flows loads : List ℕ) (coeff : List Parts)
    (hgEndsL : gEnds.length = I.J) (hgEdgesL : gEdges.length = I.m)
    (hgPref : gEnds = Segments.prefixEnds 0 (List.ofFn fun l : Fin I.J => I.groupSize l))
    (hgSlice : ∀ l : Fin I.J, Segments.slice (gEnds, gEdges) l.val =
      (List.range I.m).filter fun e =>
        if h : e < I.m then decide (I.group ⟨e, h⟩ = l) else false)
    (hblockOf : blockOf = List.ofFn fun l : Fin I.J => (I.block l).val)
    (hblockSize : ∀ B : Fin I.K, Coordinates.read blockSize B.val =
      ascSize c (blockIx c (.inr (.inr B))))
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hcoeff : ∀ e : Fin I.m, FixedGrid.value D (coeff.getD e.val default) = I.coeff e)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a) :
    let ctx : LoadColCtx := ((I.m, I.J, D, nG), (gEnds, gEdges, blockOf, blockSize),
      (flows, loads, coeff))
    let st0 : LoadColState := ((0, 0, 0, 0),
      (Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList I.J,
       Cuts.zeroNatList I.J, Cuts.zeroNatList (2 * I.m)))
    let stOut := (List.range (I.J + I.m)).foldl (loadColStep ctx) st0
    let allLoad := (List.finRange I.J).flatMap (expectedLoadCol c nG)
    stOut.2.1 = allLoad.map Prod.fst ∧
    stOut.2.2.1 = allLoad.map Prod.snd ∧
    stOut.2.2.2.1.length = I.J ∧
    stOut.2.2.2.2.1.length = I.J ∧
    (∀ l : Fin I.J, Coordinates.read stOut.2.2.2.1 l.val =
      (PriceTable.column c.saddle nG (priceIx c (.inr l))).2) ∧
    (∀ l : Fin I.J, Coordinates.read stOut.2.2.2.2.1 l.val =
      Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG) (priceIx c (.inr l))) ∧
    (unpackParts I.m stOut.2.2.2.2.2).length = I.m ∧
    (∀ e : Fin I.m, Coordinates.read (unpackParts I.m stOut.2.2.2.2.2) e.val =
      truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e))))) := by
  intro ctx st0
  set allLoad := (List.finRange I.J).flatMap (expectedLoadCol c nG)
  obtain ⟨hgMono, hgEnd, hgLast⟩ := groupEdges_props gEnds gEdges hgEndsL hgEdgesL hgSlice hgPref
  have hslice_map : ∀ l : Fin I.J,
      Segments.slice (gEnds, gEdges) l.val =
        ((List.finRange I.m).filter fun e => decide (I.group e = l)).map Fin.val := by
    intro l
    rw [hgSlice l]
    have hrng : List.range I.m = (List.finRange I.m).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hrng, List.filter_map]
    congr 1; apply List.filter_congr; intro e _
    simp [e.isLt]
  have hslice_len : ∀ l : Fin I.J,
      (Segments.slice (gEnds, gEdges) l.val).length =
        Coordinates.read gEnds l.val - Segments.start (gEnds, gEdges) l.val := by
    intro l
    have he : gEnds[l.val]?.getD 0 ≤ I.m := hgEnd l
    unfold Segments.slice Segments.size Segments.stop
    rw [List.length_take, List.length_drop, hgEdgesL]
    change min (gEnds[l.val]?.getD 0 - _) _ = gEnds[l.val]?.getD 0 - _
    omega
  have hprefix_all : ∀ k ≤ I.J,
      (((List.finRange I.J).take k).flatMap (expectedLoadCol c nG)).length =
        k + if k = 0 then 0 else Coordinates.read gEnds (k - 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < I.J := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem (by simp [hk']), List.flatMap_append,
        List.length_append, List.flatMap_singleton, ih hk'.le]
      simp only [List.getElem_finRange, Fin.cast_mk, expectedLoadCol_length,
        Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      have hlen_l : I.groupSize ⟨k, hk'⟩ =
          Coordinates.read gEnds k - Segments.start (gEnds, gEdges) k := by
        rw [← hslice_len ⟨k, hk'⟩, hslice_map ⟨k, hk'⟩, List.length_map]
        have := expectedLoadCol_length c nG ⟨k, hk'⟩
        unfold expectedLoadCol at this
        rw [List.length_append, List.length_map, List.length_singleton] at this
        omega
      have hst : Segments.start (gEnds, gEdges) k =
          if k = 0 then 0 else Coordinates.read gEnds (k - 1) := rfl
      have hm : Segments.start (gEnds, gEdges) k ≤ Coordinates.read gEnds k := hgMono ⟨k, hk'⟩
      rw [hst] at hlen_l hm
      omega
  have hall_len : allLoad.length = I.m + I.J := by
    have h := hprefix_all I.J le_rfl
    have htk : (List.finRange I.J).take I.J = List.finRange I.J := List.take_of_length_le (by simp)
    rw [htk] at h
    dsimp only [allLoad]; rw [h]
    rcases hgLast with ⟨h0, hm0⟩ | ⟨hp, hlast⟩
    · simp [h0, hm0]
    · rw [if_neg (Nat.ne_of_gt hp), hlast]; omega
  -- Helper: value formula for flow edge `e` in group `l`
  have hval_fl : ∀ (l : Fin I.J) (e : Fin I.m), I.group e = l →
      truncSigned nG
        (Coordinates.read flows e.val * (Coordinates.read coeff e.val).2,
         Coordinates.read flows e.val * (Coordinates.read coeff e.val).1)
        (4 * D * Coordinates.read loads l.val) =
      truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l))) := by
    intro l e hgl
    have hMl := (M_load_formulas c D S hD_pos hS_pos flows loads coeff hflow hload hcoeff hM l).1 e
    rw [hMl, if_pos hgl, truncSigned_eq]
    rfl
  -- Main fold invariant over `t ≤ I.J + I.m`
  have hfold : ∀ t ≤ I.J + I.m,
      let st := (List.range t).foldl (loadColStep ctx) st0
      st.1.1 + st.1.2.1 = t ∧
      st.1.2.2.1 = t ∧
      st.1.1 ≤ I.J ∧
      st.1.2.1 ≤ I.m ∧
      (∀ hl : st.1.1 < I.J,
        Segments.start (gEnds, gEdges) st.1.1 ≤ st.1.2.1 ∧
        st.1.2.1 ≤ Coordinates.read gEnds st.1.1 ∧
        st.1.2.2.2 =
          ((((List.finRange I.m).filter fun e => decide (I.group e = ⟨st.1.1, hl⟩)).take
            (st.1.2.1 - Segments.start (gEnds, gEdges) st.1.1)).map fun e =>
              magnitude (truncateReal nG
                (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr ⟨st.1.1, hl⟩))))).sum) ∧
      (st.1.1 = I.J → st.1.2.1 = I.m) ∧
      st.2.1.length = I.m + I.J ∧
      st.2.2.1.length = I.m + I.J ∧
      st.2.2.2.1.length = I.J ∧
      st.2.2.2.2.1.length = I.J ∧
      st.2.2.2.2.2.length = 2 * I.m ∧
      (∀ r (hr : r < allLoad.length), r < t →
        Coordinates.read st.2.1 r = (allLoad[r]'hr).1 ∧
        Coordinates.read st.2.2.1 r = (allLoad[r]'hr).2) ∧
      (∀ l : Fin I.J, l.val < st.1.1 →
        Coordinates.read st.2.2.2.1 l.val =
          (PriceTable.column c.saddle nG (priceIx c (.inr l))).2 ∧
        Coordinates.read st.2.2.2.2.1 l.val =
          Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG) (priceIx c (.inr l))) ∧
      (∀ p < st.1.2.1,
        let e := Coordinates.read gEdges p
        (Coordinates.read st.2.2.2.2.2 (2 * e), Coordinates.read st.2.2.2.2.2 (2 * e + 1)) =
          if h : e < I.m then
            truncateReal nG (c.saddle.M (coordIx c (.inl ⟨e, h⟩))
              (priceIx c (.inr (I.group ⟨e, h⟩))))
          else (0, 0)) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only [List.range_zero, List.foldl_nil, st0]
      refine ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩,
        fun h => ?_, by simp [Cuts.zeroNatList], by simp [Cuts.zeroNatList],
        by simp [Cuts.zeroNatList], by simp [Cuts.zeroNatList], by simp [Cuts.zeroNatList],
        fun _ _ hr => by omega, fun _ hl => by omega, fun _ hp => by omega⟩
      rcases hgLast with ⟨_, hm0⟩ | ⟨hp, _⟩
      · exact hm0.symm
      · omega
    | succ t ih =>
      obtain ⟨hsum, hout, hl_le, he_le, hwin, hdone, hkL, hmL, htL, hwL, hfL, hkm, htw, hflv⟩ :=
        ih (Nat.le_of_succ_le ht)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (loadColStep ctx) st0
      unfold loadColStep
      dsimp only [ctx]
      -- Helper for `allLoad[t]`
      have hl_lt_of_not_done : cur.1.1 < I.J ∨ cur.1.1 = I.J := lt_or_eq_of_le hl_le
      by_cases hcond : cur.1.1 < I.J ∧ cur.1.2.1 = Coordinates.read gEnds cur.1.1
      · rw [if_pos hcond]
        dsimp only
        set lf : Fin I.J := ⟨cur.1.1, hcond.1⟩
        obtain ⟨hst_le, _, hacc⟩ := hwin hcond.1
        have hfl_len : ((List.finRange I.m).filter fun e => decide (I.group e = lf)).length =
            Coordinates.read gEnds cur.1.1 - Segments.start (gEnds, gEdges) cur.1.1 := by
          rw [← hslice_len lf, hslice_map lf, List.length_map]
        have hacc_full : cur.1.2.2.2 =
            (((List.finRange I.m).filter fun e => decide (I.group e = lf)).map fun e =>
              magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr lf))))).sum := by
          dsimp only [lf] at hfl_len ⊢
          have htake : cur.1.2.1 - Segments.start (gEnds, gEdges) cur.1.1 =
              ((List.finRange I.m).filter fun e => decide (I.group e = ⟨cur.1.1, hcond.1⟩)).length := by
            omega
          rw [hacc, htake, List.take_length]
        have hbOf : Coordinates.read blockOf cur.1.1 = (I.block lf).val := by
          rw [hblockOf]; simp [Coordinates.read, hcond.1, lf]
        have hbSz : Coordinates.read blockSize (I.block lf).val =
            ascSize c (blockIx c (.inr (.inr (I.block lf)))) := hblockSize (I.block lf)
        have hcg := canonicalGrid_load_spec c D S nG hD_pos hS_pos flows loads coeff
          hflow hload hcoeff hblk hM lf
        -- Show `allLoad[t] = (2 * I.m + (I.block lf).val, nG / 4)`
        have hall_at : allLoad[t]'(by omega) = (2 * I.m + (I.block lf).val, nG / 4) := by
          set prefL := ((List.finRange I.J).take cur.1.1).flatMap (expectedLoadCol c nG)
          set curL := expectedLoadCol c nG lf
          set restL := ((List.finRange I.J).drop (cur.1.1 + 1)).flatMap (expectedLoadCol c nG)
          have hsp : allLoad = prefL ++ curL ++ restL := by
            unfold allLoad
            have hfr : List.finRange I.J = (List.finRange I.J).take cur.1.1 ++ [lf] ++
                (List.finRange I.J).drop (cur.1.1 + 1) := by
              conv_lhs =>
                rw [← List.take_append_drop (cur.1.1 + 1) (List.finRange I.J),
                  List.take_succ_eq_append_getElem (by simp [hcond.1])]
              simp [lf]
            conv_lhs => rw [hfr]
            simp [prefL, curL, restL, List.flatMap_append]
          have hpref_len : prefL.length = cur.1.1 + Segments.start (gEnds, gEdges) cur.1.1 := by
            rw [hprefix_all cur.1.1 hcond.1.le]; rfl
          have hcur_len : curL.length = I.groupSize lf + 1 := expectedLoadCol_length c nG lf
          have hgs_eq : I.groupSize lf = Coordinates.read gEnds cur.1.1 - Segments.start (gEnds, gEdges) cur.1.1 := by
            rw [← hfl_len]
            have := expectedLoadCol_length c nG lf
            unfold expectedLoadCol at this
            rw [List.length_append, List.length_map, List.length_singleton] at this; omega
          have hidx : t - prefL.length = I.groupSize lf := by omega
          have hget1 : (prefL ++ curL ++ restL)[t]'(by rw [← hsp]; omega) =
              curL[t - prefL.length]'(by omega) := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          have hget2 : curL[t - prefL.length]'(by omega) = (2 * I.m + (I.block lf).val, nG / 4) := by
            unfold curL expectedLoadCol
            rw [List.getElem_append_right (by rw [List.length_map, hfl_len, ← hgs_eq]; omega)]
            simp [hfl_len, ← hgs_eq, hidx]
          simp only [hsp] at hget1 ⊢
          exact hget1.trans hget2
        refine ⟨by omega, by omega, by omega, he_le, fun hlt => ?_, fun heq => ?_,
          by simp [hkL], by simp [hmL], by simp [htL], by simp [hwL], hfL,
          fun r hr hrt => ?_, fun l hl => ?_, hflv⟩
        · have hst : Segments.start (gEnds, gEdges) (cur.1.1 + 1) = Coordinates.read gEnds cur.1.1 := rfl
          rw [hst, ← hcond.2]
          exact ⟨le_rfl, hcond.2 ▸ hst ▸ hgMono ⟨cur.1.1 + 1, hlt⟩, by simp⟩
        · rcases hgLast with ⟨h0, _⟩ | ⟨hp, hlast⟩
          · omega
          · rw [hcond.2, show cur.1.1 = I.J - 1 by omega, hlast]
        · by_cases hr0 : r < t
          · have hne : cur.1.2.2.1 ≠ r := by omega
            rw [Coordinates.read, List.getElem?_set_ne hne, Coordinates.read, List.getElem?_set_ne hne]
            exact hkm r hr hr0
          · have hreq : r = t := by omega
            subst hreq
            rw [hout, hbOf, hall_at]
            simp [Coordinates.read, List.getElem?_set_self (by omega : r < cur.2.1.length),
              List.getElem?_set_self (by omega : r < cur.2.2.1.length)]
        · by_cases heq : l.val = cur.1.1
          · have hleq : l = lf := Fin.ext heq
            subst hleq
            rw [hbOf, hbSz, hacc_full]
            refine ⟨?_, ?_⟩
            · rw [Coordinates.read, List.getElem?_set_self (by omega : lf.val < cur.2.2.2.1.length)]
              exact hcg.2.2.2.1.symm
            · rw [Coordinates.read, List.getElem?_set_self (by omega : lf.val < cur.2.2.2.2.1.length)]
              exact hcg.2.2.2.2.symm
          · have hne : cur.1.1 ≠ l.val := Ne.symm heq
            rw [Coordinates.read, List.getElem?_set_ne hne, Coordinates.read, List.getElem?_set_ne hne]
            exact htw l (by omega)
      · rw [if_neg hcond]
        dsimp only
        have hl_lt : cur.1.1 < I.J := by
          by_contra h
          have heq : cur.1.1 = I.J := by omega
          have := hdone heq; omega
        set lf : Fin I.J := ⟨cur.1.1, hl_lt⟩
        obtain ⟨hst_le, hend_le, hacc⟩ := hwin hl_lt
        have he_lt_end : cur.1.2.1 < Coordinates.read gEnds cur.1.1 := by omega
        have he_lt_m : cur.1.2.1 < I.m := lt_of_lt_of_le he_lt_end (hgEnd lf)
        set pos := cur.1.2.1 - Segments.start (gEnds, gEdges) cur.1.1
        have hfl_len : ((List.finRange I.m).filter fun e => decide (I.group e = lf)).length =
            Coordinates.read gEnds cur.1.1 - Segments.start (gEnds, gEdges) cur.1.1 := by
          rw [← hslice_len lf, hslice_map lf, List.length_map]
        have hpos_lt : pos < ((List.finRange I.m).filter fun e => decide (I.group e = lf)).length := by
          omega
        set ef : Fin I.m := ((List.finRange I.m).filter fun e => decide (I.group e = lf))[pos]'hpos_lt
        have hef_grp : I.group ef = lf := by
          have hmem := List.getElem_mem hpos_lt
          simpa using (List.mem_filter.mp hmem).2
        have hread_e : Coordinates.read gEdges cur.1.2.1 = ef.val := by
          have hsl_get : (Segments.slice (gEnds, gEdges) cur.1.1)[pos]'(by
              have hl := hslice_len lf; dsimp only [lf] at hl; rw [hl]; omega) =
              Coordinates.read gEdges cur.1.2.1 := by
            simp only [Segments.slice, List.getElem_take, List.getElem_drop]
            have hadd : Segments.start (gEnds, gEdges) cur.1.1 + pos = cur.1.2.1 := by omega
            simp only [Coordinates.read, List.getElem?_eq_getElem (by omega : cur.1.2.1 < gEdges.length),
              Option.getD_some, hadd]
          rw [← hsl_get]
          have hs := hslice_map lf
          dsimp only [lf] at hs
          simp only [hs, List.getElem_map]
          rfl
        have hval_eq := hval_fl lf ef hef_grp
        have hmag_eq : valMag (truncateReal nG (c.saddle.M (coordIx c (.inl ef)) (priceIx c (.inr lf)))) =
            magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl ef)) (priceIx c (.inr lf)))) :=
          valMag_truncateReal nG _
        -- Show `allLoad[t] = (ef.val, magnitude ...)`
        have hall_at : allLoad[t]'(by omega) =
            (ef.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl ef)) (priceIx c (.inr lf))))) := by
          set prefL := ((List.finRange I.J).take cur.1.1).flatMap (expectedLoadCol c nG)
          set curL := expectedLoadCol c nG lf
          set restL := ((List.finRange I.J).drop (cur.1.1 + 1)).flatMap (expectedLoadCol c nG)
          have hsp : allLoad = prefL ++ curL ++ restL := by
            unfold allLoad
            have hfr : List.finRange I.J = (List.finRange I.J).take cur.1.1 ++ [lf] ++
                (List.finRange I.J).drop (cur.1.1 + 1) := by
              conv_lhs =>
                rw [← List.take_append_drop (cur.1.1 + 1) (List.finRange I.J),
                  List.take_succ_eq_append_getElem (by simp [hl_lt])]
              simp [lf]
            conv_lhs => rw [hfr]
            simp [prefL, curL, restL, List.flatMap_append]
          have hpref_len : prefL.length = cur.1.1 + Segments.start (gEnds, gEdges) cur.1.1 := by
            rw [hprefix_all cur.1.1 hl_lt.le]; rfl
          have hcur_len : curL.length = I.groupSize lf + 1 := expectedLoadCol_length c nG lf
          have hgs_eq : I.groupSize lf = Coordinates.read gEnds cur.1.1 - Segments.start (gEnds, gEdges) cur.1.1 := by
            rw [← hfl_len]
            have := expectedLoadCol_length c nG lf
            unfold expectedLoadCol at this
            rw [List.length_append, List.length_map, List.length_singleton] at this; omega
          have hidx : t - prefL.length = pos := by omega
          have hget1 : (prefL ++ curL ++ restL)[t]'(by rw [← hsp]; omega) =
              curL[t - prefL.length]'(by omega) := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          have hget2 : curL[t - prefL.length]'(by omega) =
              (ef.val, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl ef)) (priceIx c (.inr lf))))) := by
            unfold curL expectedLoadCol
            rw [List.getElem_append_left (by rw [List.length_map]; omega)]
            simp only [List.getElem_map, hidx, ef]
          simp only [hsp] at hget1 ⊢
          exact hget1.trans hget2
        -- Prove distinctness of `gEdges[p]` for `p < cur.1.2.1` vs `ef.val`
        have hdisj : ∀ p < cur.1.2.1, Coordinates.read gEdges p ≠ ef.val := by
          intro p hp hpeq
          -- Find which group `l'` contains `p`
          have hp_lt : p < gEdges.length := by omega
          have hfind : ∃ l' : Fin I.J,
              Segments.start (gEnds, gEdges) l'.val ≤ p ∧ p < Coordinates.read gEnds l'.val := by
            have aux : ∀ k ≤ I.J, p < (if k = 0 then 0 else Coordinates.read gEnds (k - 1)) →
                ∃ l' : Fin I.J, l'.val < k ∧
                  Segments.start (gEnds, gEdges) l'.val ≤ p ∧ p < Coordinates.read gEnds l'.val := by
              intro k
              induction k with
              | zero => intro _ h; simp at h
              | succ k ihk =>
                intro hk hpk
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpk
                by_cases hprev : p < if k = 0 then 0 else Coordinates.read gEnds (k - 1)
                · obtain ⟨l', hl'k, h1, h2⟩ := ihk (Nat.le_of_succ_le hk) hprev
                  exact ⟨l', by omega, h1, h2⟩
                · refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, Nat.lt_succ_self k, ?_, hpk⟩
                  change (if k = 0 then 0 else Coordinates.read gEnds (k - 1)) ≤ p; omega
            have hpJ : p < if I.J = 0 then 0 else Coordinates.read gEnds (I.J - 1) := by
              rcases hgLast with ⟨h0, hm0⟩ | ⟨hp', hlast⟩
              · omega
              · rw [if_neg (Nat.ne_of_gt hp'), hlast]; omega
            obtain ⟨l', _, h1, h2⟩ := aux I.J le_rfl hpJ
            exact ⟨l', h1, h2⟩
          obtain ⟨l', hl'1, hl'2⟩ := hfind
          have hmem_l' : Coordinates.read gEdges p ∈ Segments.slice (gEnds, gEdges) l'.val := by
            have hidx : p - Segments.start (gEnds, gEdges) l'.val <
                (Segments.slice (gEnds, gEdges) l'.val).length := by
              rw [hslice_len l']; omega
            have hget : (Segments.slice (gEnds, gEdges) l'.val)[p - Segments.start (gEnds, gEdges) l'.val]'hidx =
                Coordinates.read gEdges p := by
              simp only [Segments.slice, List.getElem_take, List.getElem_drop]
              have hadd : Segments.start (gEnds, gEdges) l'.val +
                  (p - Segments.start (gEnds, gEdges) l'.val) = p := by omega
              simp only [Coordinates.read, List.getElem?_eq_getElem hp_lt, Option.getD_some, hadd]
            rw [← hget]; exact List.getElem_mem hidx
          rw [hpeq, hslice_map l'] at hmem_l'
          obtain ⟨e', he'_mem, he'_val⟩ := List.mem_map.mp hmem_l'
          have he'_eq : e' = ef := Fin.ext he'_val
          subst he'_eq
          have hl'_eq : l' = lf := by
            have := (List.mem_filter.mp he'_mem).2
            simp only [decide_eq_true_eq] at this
            rw [← hef_grp, this]
          subst hl'_eq
          -- Now both `p - start` and `pos` index into the nodup slice of `lf` with equal elements!
          have hpos_p : p - Segments.start (gEnds, gEdges) lf.val <
              ((List.finRange I.m).filter fun e => decide (I.group e = lf)).length := by
            dsimp only [lf] at hl'1 hl'2 ⊢; rw [hfl_len]; omega
          have hget_p : ((List.finRange I.m).filter fun e => decide (I.group e = lf))[p - Segments.start (gEnds, gEdges) lf.val]'hpos_p = ef := by
            apply Fin.ext
            have hidx : p - Segments.start (gEnds, gEdges) lf.val <
                (Segments.slice (gEnds, gEdges) lf.val).length := by rw [hslice_len lf]; omega
            have hsl_get : (Segments.slice (gEnds, gEdges) lf.val)[p - Segments.start (gEnds, gEdges) lf.val]'hidx =
                Coordinates.read gEdges p := by
              simp only [Segments.slice, List.getElem_take, List.getElem_drop]
              have hadd : Segments.start (gEnds, gEdges) lf.val +
                  (p - Segments.start (gEnds, gEdges) lf.val) = p := by omega
              simp only [Coordinates.read, List.getElem?_eq_getElem hp_lt, Option.getD_some, hadd]
            rw [← hpeq, ← hsl_get]
            simp only [hslice_map lf, List.getElem_map]
          have hnd : ((List.finRange I.m).filter fun e => decide (I.group e = lf)).Nodup :=
            (List.nodup_finRange I.m).filter _
          have heq_idx : p - Segments.start (gEnds, gEdges) lf.val = pos :=
            (List.Nodup.getElem_inj_iff hnd).mp hget_p
          dsimp only [lf, pos] at hl'1 hl'2 heq_idx
          omega
        refine ⟨by omega, by omega, hl_lt.le, by omega, fun _ => ⟨by omega, by omega, ?_⟩,
          fun h => by omega, by simp [hkL], by simp [hmL], htL, hwL, by simp [hfL],
          fun r hr hrt => ?_, htw, fun p hp => ?_⟩
        · rw [hread_e, hval_eq, hmag_eq]
          have hsub : cur.1.2.1 + 1 - Segments.start (gEnds, gEdges) cur.1.1 = pos + 1 := by omega
          rw [hsub, List.take_succ_eq_append_getElem hpos_lt, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, ← hacc]
        · by_cases hr0 : r < t
          · have hne : cur.1.2.2.1 ≠ r := by omega
            rw [Coordinates.read, List.getElem?_set_ne hne, Coordinates.read, List.getElem?_set_ne hne]
            exact hkm r hr hr0
          · have hreq : r = t := by omega
            subst hreq
            rw [hout, hread_e, hval_eq, hmag_eq, hall_at]
            simp [Coordinates.read, List.getElem?_set_self (by omega : r < cur.2.1.length),
              List.getElem?_set_self (by omega : r < cur.2.2.1.length)]
        · by_cases hp0 : p < cur.1.2.1
          · have hne_e := hdisj p hp0
            rw [hread_e]
            have hne1 : 2 * ef.val ≠ 2 * Coordinates.read gEdges p := by omega
            have hne2 : 2 * ef.val + 1 ≠ 2 * Coordinates.read gEdges p := by omega
            have hne3 : 2 * ef.val ≠ 2 * Coordinates.read gEdges p + 1 := by omega
            have hne4 : 2 * ef.val + 1 ≠ 2 * Coordinates.read gEdges p + 1 := by omega
            have hfst : ∀ v1 v2,
                Coordinates.read ((cur.2.2.2.2.2.set (2 * ef.val) v1).set (2 * ef.val + 1) v2)
                  (2 * Coordinates.read gEdges p) =
                Coordinates.read cur.2.2.2.2.2 (2 * Coordinates.read gEdges p) := fun v1 v2 => by
              rw [Coordinates.read, List.getElem?_set_ne hne2, List.getElem?_set_ne hne1]; rfl
            have hsnd : ∀ v1 v2,
                Coordinates.read ((cur.2.2.2.2.2.set (2 * ef.val) v1).set (2 * ef.val + 1) v2)
                  (2 * Coordinates.read gEdges p + 1) =
                Coordinates.read cur.2.2.2.2.2 (2 * Coordinates.read gEdges p + 1) := fun v1 v2 => by
              rw [Coordinates.read, List.getElem?_set_ne hne4, List.getElem?_set_ne hne3]; rfl
            rw [hfst, hsnd]
            exact hflv p hp0
          · have hpeq : p = cur.1.2.1 := by omega
            subst hpeq
            rw [hread_e, hval_eq, dif_pos ef.isLt, hef_grp]
            have hne1 : 2 * ef.val + 1 ≠ 2 * ef.val := by omega
            have hl0 : 2 * ef.val < cur.2.2.2.2.2.length := by omega
            have hl1 : ∀ v1, 2 * ef.val + 1 < (cur.2.2.2.2.2.set (2 * ef.val) v1).length := fun _ => by
              simp; omega
            refine Prod.ext ?_ ?_
            · simp [Coordinates.read, List.getElem?_set_ne hne1, List.getElem?_set_self hl0]
            · simp [Coordinates.read, List.getElem?_set_self (hl1 _)]
  -- Extract final state at `t = I.J + I.m`
  obtain ⟨hsum, hout, hl_le, he_le, _, _, hkL, hmL, htL, hwL, hfL, hkm, htw, hflv⟩ :=
    hfold (I.J + I.m) le_rfl
  set stOut := (List.range (I.J + I.m)).foldl (loadColStep ctx) st0
  have hl_eq : stOut.1.1 = I.J := by omega
  have he_eq : stOut.1.2.1 = I.m := by omega
  rw [hl_eq] at htw
  rw [he_eq] at hflv
  refine ⟨?_, ?_, htL, hwL, fun l => (htw l l.isLt).1, fun l => (htw l l.isLt).2,
    by simp [unpackParts], fun e => ?_⟩
  · apply List.ext_getElem
    · simp [hkL, hall_len]
    · intro r hr1 hr2
      have h1 := (hkm r (by simp at hr2; exact hr2) (by omega)).1
      simp only [Coordinates.read, List.getElem?_eq_getElem hr1, Option.getD_some] at h1
      simpa using h1
  · apply List.ext_getElem
    · simp [hmL, hall_len]
    · intro r hr1 hr2
      have h2 := (hkm r (by simp at hr2; exact hr2) (by omega)).2
      simp only [Coordinates.read, List.getElem?_eq_getElem hr1, Option.getD_some] at h2
      simpa using h2
  · -- Find `p < I.m` with `Coordinates.read gEdges p = e.val`
    have hmem_sl : e.val ∈ Segments.slice (gEnds, gEdges) (I.group e).val := by
      rw [hslice_map (I.group e)]
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, by simp⟩, rfl⟩
    obtain ⟨idx, hidx, hget_sl⟩ := List.mem_iff_getElem.mp hmem_sl
    have hidx_len : idx < Coordinates.read gEnds (I.group e).val -
        Segments.start (gEnds, gEdges) (I.group e).val := by
      rw [← hslice_len (I.group e)]; exact hidx
    set p := Segments.start (gEnds, gEdges) (I.group e).val + idx
    have hp_lt : p < I.m := by
      have := hgEnd (I.group e); omega
    have hread_p : Coordinates.read gEdges p = e.val := by
      rw [← hget_sl]
      simp only [Segments.slice, List.getElem_take, List.getElem_drop, Coordinates.read,
        List.getElem?_eq_getElem (by omega : p < gEdges.length), Option.getD_some]
      rfl
    have hfe := hflv p hp_lt
    dsimp only at hfe
    rw [hread_p, dif_pos e.isLt] at hfe
    simp only [unpackParts, Coordinates.read, List.getElem?_map, List.getElem?_range e.isLt,
      Option.map_some, Option.getD_some]
    exact hfe

/-! ## Step 4: Full `Matrix.buildMatrix` specification -/

private theorem ofFn_priceIx_eq_append {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) {α : Type} (f : Fin c.saddle.p → α) :
    List.ofFn f =
      (List.ofFn fun kk : Fin c.cuts.length => f (priceIx c (.inl kk))) ++
      (List.ofFn fun l : Fin I.J => f (priceIx c (.inr l))) := by
  apply List.ext_getElem
  · simp [card_p c]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    by_cases h : i < c.cuts.length
    · rw [List.getElem_append_left (by simp [h])]
      simp only [List.getElem_ofFn]
      rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; exact Fin.ext (by rw [priceIx_load_val]; dsimp only; omega)

/-- Full specification of `Matrix.buildMatrix`: exact `PriceTable.column` list, `Seed.weight` list,
`ColumnMasses.canonicalGrid.words` payload, and `flowLoadVals`. -/
theorem buildMatrix_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (x : MatrixIn) (S : ℕ)
    (hdims : x.1.1 = I.m ∧ x.1.2.1 = I.J ∧ x.1.2.2.2.2.2.2 = c.cuts.length)
    (hD_pos : 0 < x.1.2.2.1) (hS_pos : 0 < S) (hhD_pos : 0 < x.1.2.2.2.2.2.1)
    (hh : c.params.h = (x.1.2.2.2.2.1 : ℝ) / x.1.2.2.2.2.2.1)
    -- Group / block tables from `Blocks.buildBlocks`
    (hgs : ∀ l : Fin I.J, Coordinates.read x.2.1.1 l.val = I.groupSize l)
    (hgEndsL : x.2.1.2.1.length = I.J)
    (hgEdgesL : x.2.1.2.2.1.length = I.m)
    (hgPref : x.2.1.2.1 = Segments.prefixEnds 0 (List.ofFn fun l : Fin I.J => I.groupSize l))
    (hgSlice : ∀ l : Fin I.J, Segments.slice (x.2.1.2.1, x.2.1.2.2.1) l.val =
      (List.range I.m).filter fun e =>
        if h : e < I.m then decide (I.group ⟨e, h⟩ = l) else false)
    (hblockOf : x.2.1.2.2.2.1 = List.ofFn fun l : Fin I.J => (I.block l).val)
    (hblockSize : ∀ B : Fin I.K, Coordinates.read x.2.1.2.2.2.2 B.val =
      ascSize c (blockIx c (.inr (.inr B))))
    -- Point / instance data
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (x.2.2.1.1.getD e.val 0 : ℝ) / S)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (x.2.2.1.2.1.getD l.val 0 : ℝ) / S)
    (hcoeff : ∀ e : Fin I.m, FixedGrid.value x.1.2.2.1 (x.2.2.1.2.2.getD e.val default) = I.coeff e)
    -- CutsOut specs from `CutsSweepProof.buildCuts_spec`
    (hlres : ∀ l : Fin I.J,
      ((Coordinates.read x.2.2.2.1 l.val).1 : ℝ) - ((Coordinates.read x.2.2.2.1 l.val).2 : ℝ) =
        (S : ℝ) * (x.1.2.2.1 : ℝ) * (I.A c.t.X (.inr (.inr l)) - I.rhs (.inr (.inr l))))
    (hcutG : ∀ kk : Fin c.cuts.length, Coordinates.read x.2.2.2.2.1.1 kk.val =
      truncateReal x.1.2.2.2.1 (c.saddle.g (priceIx c (.inl kk))))
    (hcutCnt : ∀ kk : Fin c.cuts.length, Coordinates.read x.2.2.2.2.1.2.1 kk.val =
      (expectedCutCol c x.1.2.2.2.1 kk).length)
    (hcutFlat : x.2.2.2.2.1.2.2.2.1 =
      (List.finRange c.cuts.length).flatMap (expectedCutCol c x.1.2.2.2.1))
    (hcutTot : ∀ kk : Fin c.cuts.length, Coordinates.read x.2.2.2.2.1.2.2.2.2.1 kk.val =
      (PriceTable.column c.saddle x.1.2.2.2.1 (priceIx c (.inl kk))).2)
    (hcutWt : ∀ kk : Fin c.cuts.length, Coordinates.read x.2.2.2.2.1.2.2.2.2.2 kk.val =
      Seed.weight c.saddle x.1.2.2.2.1 (ColumnMasses.canonicalGrid c.saddle x.1.2.2.2.1)
        (priceIx c (.inl kk)))
    (hslacks_ex : ∃ slacks : List ℕ,
      ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    -- Numbering
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h) :
    let nG := x.1.2.2.2.1
    let cols := ColumnMasses.canonicalGrid c.saddle nG
    let out := buildMatrix x
    out.1.1 = List.ofFn (PriceTable.column c.saddle nG) ∧
    out.1.2 = List.ofFn (Seed.weight c.saddle nG cols) ∧
    (height c.saddle.q, out.2.1.1, out.2.1.2.1, out.2.1.2.2) = cols.words ∧
    out.2.2.1 = x.2.2.2.2.2.1 ∧
    out.2.2.2.1 = x.2.2.2.2.2.2 ∧
    out.2.2.2.2.length = I.m ∧
    ∀ e : Fin I.m, Coordinates.read out.2.2.2.2 e.val =
      truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr (I.group e)))) := by
  intro nG cols
  rcases hdims with ⟨hm, hJ, hL⟩
  obtain ⟨slacks, hslack_real⟩ := hslacks_ex
  have hlg := buildLoadG_spec c x.1.2.2.1 S nG x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
    hD_pos hS_pos hhD_pos x.2.2.1.2.1 x.2.2.2.1 hload hh hg hlres
  have hlf := loadColFold_spec c x.1.2.2.1 S nG hD_pos hS_pos
    x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2
    x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2
    hgEndsL hgEdgesL hgPref hgSlice hblockOf hblockSize
    hflow hload hcoeff hblk hM
  dsimp only at hlg hlf
  unfold buildMatrix buildMatrixConcat buildMatrixPass1
  dsimp only
  rw [hm, hJ, hL]
  obtain ⟨hkeys_eq, hmasses_eq, htl_len, hwl_len, htl_read, hwl_read, hflv_len, hflv_read⟩ := hlf
  obtain ⟨hlg_len, hlg_read⟩ := hlg
  have hcut_cg := fun kk => canonicalGrid_cut_spec c S nG hS_pos x.2.2.1.1 slacks
    hflow hslack_real hblk hM kk
  have hload_cg := fun l => canonicalGrid_load_spec c x.1.2.2.1 S nG hD_pos hS_pos
    x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 hflow hload hcoeff hblk hM l
  refine ⟨?_, ?_, ?_, rfl, rfl, hflv_len, hflv_read⟩
  · -- `priceCols = List.ofFn (PriceTable.column c.saddle nG)`
    rw [ofFn_priceIx_eq_append c]
    apply List.ext_getElem
    · simp [priceColsList]
    · intro i hi1 hi2
      simp only [priceColsList, priceColEntry, List.getElem_map, List.getElem_range]
      by_cases hi : i < c.cuts.length
      · rw [if_pos hi, List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_ofFn]
        exact Prod.ext (hcutG ⟨i, hi⟩) (hcutTot ⟨i, hi⟩)
      · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        have hi' : i - c.cuts.length < I.J := by simp [priceColsList] at hi1; omega
        exact Prod.ext (hlg_read ⟨i - c.cuts.length, hi'⟩) (htl_read ⟨i - c.cuts.length, hi'⟩)
  · -- `weights = List.ofFn (Seed.weight c.saddle nG cols)`
    rw [ofFn_priceIx_eq_append c]
    apply List.ext_getElem
    · simp [concatNat]
    · intro i hi1 hi2
      simp only [concatNat, concatNatEntry, List.getElem_map, List.getElem_range]
      by_cases hi : i < c.cuts.length
      · rw [if_pos hi, List.getElem_append_left (by simp [hi])]
        simp only [List.getElem_ofFn]
        exact hcutWt ⟨i, hi⟩
      · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        have hi' : i - c.cuts.length < I.J := by simp [concatNat] at hi1; omega
        exact hwl_read ⟨i - c.cuts.length, hi'⟩
  · -- `(height q, colLens, flatKeys, flatMasses) = cols.words`
    unfold ColumnMasses.words Columns.words Columns.keys Columns.rows ColumnMasses.columns
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · -- `colLens = List.ofFn cols.len`
      dsimp only
      rw [ofFn_priceIx_eq_append c]
      apply List.ext_getElem
      · simp [concatColLens]
      · intro i hi1 hi2
        simp only [concatColLens, colLensEntry, List.getElem_map, List.getElem_range]
        by_cases hi : i < c.cuts.length
        · rw [if_pos hi, List.getElem_append_left (by simp [hi])]
          simp only [List.getElem_ofFn]
          rw [hcutCnt ⟨i, hi⟩, (hcut_cg ⟨i, hi⟩).1]
        · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          have hi' : i - c.cuts.length < I.J := by simp [concatColLens] at hi1; omega
          rw [hgs ⟨i - c.cuts.length, hi'⟩, (hload_cg ⟨i - c.cuts.length, hi'⟩).1]
    · -- `flatKeys = (List.ofFn fun j => List.ofFn fun l => (cols.key j l).val).flatten`
      dsimp only
      rw [ofFn_priceIx_eq_append c, List.flatten_append]
      have hcut_keys : (List.ofFn fun kk : Fin c.cuts.length =>
          List.ofFn fun r => (cols.key (priceIx c (.inl kk)) r).val).flatten =
          x.2.2.2.2.1.2.2.2.1.map Prod.fst := by
        rw [hcutFlat, List.map_flatMap, List.ofFn_eq_map, List.flatMap_def]
        congr 2; funext kk; exact (hcut_cg kk).2.1
      have hload_keys : (List.ofFn fun l : Fin I.J =>
          List.ofFn fun r => (cols.key (priceIx c (.inr l)) r).val).flatten =
          ((List.finRange I.J).flatMap (expectedLoadCol c nG)).map Prod.fst := by
        rw [List.map_flatMap, List.ofFn_eq_map, List.flatMap_def]
        congr 2; funext l; exact (hload_cg l).2.1
      rw [hcut_keys, hload_keys, ← hkeys_eq]
      have hlk_len : ((List.range (I.J + I.m)).foldl
          (loadColStep ((I.m, I.J, x.1.2.2.1, nG),
            (x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2),
            (x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2)))
          ((0, 0, 0, 0),
            (Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList I.J,
             Cuts.zeroNatList I.J, Cuts.zeroNatList (2 * I.m)))).2.1.length = I.m + I.J := by
        rw [hkeys_eq, List.length_map, List.length_flatMap]
        simp_rw [expectedLoadCol_length]
        rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        congr 1
        unfold BlockInstance.groupSize
        have := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := (univ : Finset (Fin I.m)))
          (t := (univ : Finset (Fin I.J))) (fun _ _ => mem_univ _)
        simpa using this.symm
      apply List.ext_getElem
      · simp [flatKeysList, hlk_len]
      · intro i hi1 hi2
        simp only [flatKeysList, flatKeyEntry, List.getElem_map, List.getElem_range]
        by_cases hi : i < x.2.2.2.2.1.2.2.2.1.length
        · rw [if_pos hi, List.getElem_append_left (by simp [hi])]
          simp [Coordinates.read, List.getElem?_eq_getElem hi]
        · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
          simp only [List.length_map]
          have hi' : i - x.2.2.2.2.1.2.2.2.1.length < I.m + I.J := by
            simp [flatKeysList] at hi1; omega
          dsimp only [nG] at hlk_len ⊢
          simp only [Coordinates.read, List.getElem?_eq_getElem (by rw [hlk_len]; exact hi'),
            Option.getD_some]
    · -- `flatMasses = (List.ofFn fun j => List.ofFn (cols.mass j)).flatten`
      dsimp only
      rw [ofFn_priceIx_eq_append c, List.flatten_append]
      have hcut_masses : (List.ofFn fun kk : Fin c.cuts.length =>
          List.ofFn (cols.mass (priceIx c (.inl kk)))).flatten =
          x.2.2.2.2.1.2.2.2.1.map (fun e => valMag e.2) := by
        rw [hcutFlat, List.map_flatMap, List.ofFn_eq_map, List.flatMap_def]
        congr 2; funext kk; exact (hcut_cg kk).2.2
      have hload_masses : (List.ofFn fun l : Fin I.J =>
          List.ofFn (cols.mass (priceIx c (.inr l)))).flatten =
          ((List.finRange I.J).flatMap (expectedLoadCol c nG)).map Prod.snd := by
        rw [List.map_flatMap, List.ofFn_eq_map, List.flatMap_def]
        congr 2; funext l; exact (hload_cg l).2.2.1
      rw [hcut_masses, hload_masses, ← hmasses_eq]
      have hlm_len : ((List.range (I.J + I.m)).foldl
          (loadColStep ((I.m, I.J, x.1.2.2.1, nG),
            (x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2),
            (x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2)))
          ((0, 0, 0, 0),
            (Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList (I.m + I.J), Cuts.zeroNatList I.J,
             Cuts.zeroNatList I.J, Cuts.zeroNatList (2 * I.m)))).2.2.1.length = I.m + I.J := by
        rw [hmasses_eq, List.length_map, List.length_flatMap]
        simp_rw [expectedLoadCol_length]
        rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        congr 1
        unfold BlockInstance.groupSize
        have := Finset.card_eq_sum_card_fiberwise (f := I.group) (s := (univ : Finset (Fin I.m)))
          (t := (univ : Finset (Fin I.J))) (fun _ _ => mem_univ _)
        simpa using this.symm
      apply List.ext_getElem
      · simp [flatMassesList, hlm_len]
      · intro i hi1 hi2
        simp only [flatMassesList, flatMassEntry, List.getElem_map, List.getElem_range]
        by_cases hi : i < x.2.2.2.2.1.2.2.2.1.length
        · rw [if_pos hi, List.getElem_append_left (by simp [hi])]
          simp [Coordinates.read, List.getElem?_eq_getElem hi]
        · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
          simp only [List.length_map]
          have hi' : i - x.2.2.2.2.1.2.2.2.1.length < I.m + I.J := by
            simp [flatMassesList] at hi1; omega
          dsimp only [nG] at hlm_len ⊢
          simp only [Coordinates.read, List.getElem?_eq_getElem (by rw [hlm_len]; exact hi'),
            Option.getD_some]

end

end BlockFlow.Word.Setup.MatrixProof
