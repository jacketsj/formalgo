import BlockFlow.Word.Setup.Cuts
import BlockFlow.Word.Setup.BlocksProof
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Grid
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Image

/-!
# Mathematical correctness of Setup Stage D1a (`Cuts`)

Proves:
1. Exact signed row residuals `buildSplitRes` and `buildLoadRes` over `S * D`.
2. Closed-form formulas for `c.saddle.M` and `c.saddle.g` on cut columns and load columns
   under `Numbered c`.
3. Pass 1 (`cutDeg`, `cutW`, `cutG`), Pass 2 (`cutRaw`), and double bucketing
   (`cutRowEnds/Flat`, `cutColCounts/Ends/Flat`, `cutColTotals`, `cutWeights`).
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.CutsProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Ipm.PriceRep
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Words
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts
open BlockFlow.Word.Setup.BlocksProof
open SaddleSystem Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

noncomputable section

/-! ## Arithmetic helpers -/

theorem valMag_truncateReal (nG : ℕ) (r : ℝ) :
    valMag (truncateReal nG r) = magnitude (truncateReal nG r) := by
  unfold valMag truncateReal magnitude
  by_cases hr : 0 ≤ r
  · simp [hr]
  · simp only [hr, ↓reduceIte, Nat.zero_add, Nat.sub_zero, Nat.zero_sub]
    by_cases h0 : ⌊(nG : ℝ) * |r|⌋₊ = 0
    · simp [h0]
    · have hlt : ¬⌊(nG : ℝ) * |r|⌋₊ ≤ 0 := by omega
      simp [hlt]

theorem valMag_parts_right_zero (a : ℕ) : valMag (a, 0) = a := by
  simp [valMag]

theorem valMag_parts_left_zero (a : ℕ) : valMag (0, a) = a := by
  unfold valMag
  by_cases h : a = 0
  · subst h; simp
  · have : ¬a ≤ 0 := by omega
    simp [this]

/-! ## Step 1: Exact signed row residuals `buildSplitRes` and `buildLoadRes` -/

theorem buildSplitRes_spec {I : BlockInstance} (X : I.Coord → ℝ)
    (D S : ℕ) (hD : 0 < D) (hS : 0 < S)
    (edges : List (ℕ × ℕ × ℕ)) (flows slacks : List ℕ) (demand cap : List Parts)
    (hends : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hflow : ∀ e : Fin I.m, X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hdem : ∀ v : Fin I.n, FixedGrid.value D (demand.getD v.val default) = I.shiftedDemand v)
    (hcap : ∀ e : Fin I.m, FixedGrid.value D (cap.getD e.val default) = I.cap e) :
    let res := buildSplitRes I.n I.m D S edges flows slacks demand cap
    res.length = I.n + I.m ∧
    (∀ v : Fin I.n,
      ((Coordinates.read res v.val).1 : ℝ) - ((Coordinates.read res v.val).2 : ℝ) =
        (S : ℝ) * (D : ℝ) *
          ((I.A X (.inl v) - I.rhs (.inl v)) -
            ∑ e : Fin I.m with I.G.head e = v, (I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) ∧
    (∀ e : Fin I.m,
      ((Coordinates.read res (I.n + e.val)).1 : ℝ) - ((Coordinates.read res (I.n + e.val)).2 : ℝ) =
        (S : ℝ) * (D : ℝ) * (I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))) := by
  intro res
  set ctx : SplitFoldCtx := ((D, S), edges, (flows, slacks), cap)
  set init := splitInit ((I.n, I.m, D, S), (flows, slacks), (demand, cap))
  have helen : edges.length = I.m := by simp [hends]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  -- Track the fold over `k = 0 .. I.m`
  have hfold : ∀ k ≤ I.m,
      let cur := (List.range k).foldl (splitFoldStep ctx) init
      cur.length = I.n + I.m ∧
      (∀ v : Fin I.n,
        ((Coordinates.read cur v.val).1 : ℝ) - ((Coordinates.read cur v.val).2 : ℝ) =
          -((S : ℝ) * (D : ℝ) * I.shiftedDemand v) +
          ∑ e : Fin I.m with e.val < k,
            ((if I.G.head e = v then (S : ℝ) * (D : ℝ) * (I.cap e - X (.inr (.inl e))) else 0) -
             (if I.G.tail e = v then (S : ℝ) * (D : ℝ) * X (.inl e) else 0))) ∧
      (∀ e : Fin I.m,
        Coordinates.read cur (I.n + e.val) = Coordinates.read init (I.n + e.val)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [init, splitInit], ?_, fun _ => rfl⟩
      intro v
      have hread : Coordinates.read init v.val = splitInitEntry ((I.n, I.m, D, S), (flows, slacks), (demand, cap)) v.val := by
        simp [init, splitInit, Coordinates.read, Nat.lt_add_right I.m v.isLt]
      dsimp only [List.range_zero, List.foldl_nil]
      rw [hread]
      unfold splitInitEntry
      dsimp only
      rw [if_pos v.isLt]
      simp only [Nat.not_lt_zero, filter_false, sum_empty, add_zero]
      have hdv := hdem v
      unfold FixedGrid.value raw at hdv
      change ((S * (Coordinates.read demand v.val).2 : ℕ) : ℝ) -
        ((S * (Coordinates.read demand v.val).1 : ℕ) : ℝ) = _
      have : Coordinates.read demand v.val = demand.getD v.val default := rfl
      rw [this, ← hdv]
      push_cast
      field_simp [hDr]
      ring
    | succ k ih =>
      have hk' : k < I.m := Nat.lt_of_succ_le hk
      obtain ⟨hl, hv, he⟩ := ih hk'.le
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (splitFoldStep ctx) init
      let ek : Fin I.m := ⟨k, hk'⟩
      have hed : Coordinates.read edges k =
          ((I.G.tail ek).val, (I.G.head ek).val, (I.group ek).val) := by
        simp [Coordinates.read, hends, hk', ek]
      have ht_lt : (I.G.tail ek).val < cur.length := by rw [hl]; omega
      have hh_lt : (I.G.head ek).val < cur.length := by rw [hl]; omega
      unfold splitFoldStep
      dsimp only [ctx]
      rw [hed]
      set fl := Coordinates.read flows k
      set sl := Coordinates.read slacks k
      set cp := Coordinates.read cap k
      set res1 := cur.set (I.G.tail ek).val
        ((Coordinates.read cur (I.G.tail ek).val).1,
         (Coordinates.read cur (I.G.tail ek).val).2 + D * fl)
      have hres1_len : res1.length = I.n + I.m := by simp [res1, hl]
      have hres1_read : ∀ u, Coordinates.read res1 u =
          if u = (I.G.tail ek).val then
            ((Coordinates.read cur (I.G.tail ek).val).1,
             (Coordinates.read cur (I.G.tail ek).val).2 + D * fl)
          else Coordinates.read cur u := by
        intro u
        by_cases hu : u = (I.G.tail ek).val
        · subst hu; simp [res1, Coordinates.read, List.getElem?_set_self ht_lt]
        · rw [if_neg hu]
          change (cur.set (I.G.tail ek).val _)[u]?.getD default = _
          rw [List.getElem?_set_ne (Ne.symm hu)]
          rfl
      have hres2_read : ∀ u,
          Coordinates.read (res1.set (I.G.head ek).val
            ((Coordinates.read res1 (I.G.head ek).val).1 + S * cp.1,
             (Coordinates.read res1 (I.G.head ek).val).2 + D * sl + S * cp.2)) u =
          if u = (I.G.head ek).val then
            ((Coordinates.read res1 (I.G.head ek).val).1 + S * cp.1,
             (Coordinates.read res1 (I.G.head ek).val).2 + D * sl + S * cp.2)
          else Coordinates.read res1 u := by
        intro u
        have hh_lt1 : (I.G.head ek).val < res1.length := by rw [hres1_len]; omega
        by_cases hu : u = (I.G.head ek).val
        · subst hu; simp [Coordinates.read, List.getElem?_set_self hh_lt1]
        · rw [if_neg hu]
          change (res1.set (I.G.head ek).val _)[u]?.getD default = _
          rw [List.getElem?_set_ne (Ne.symm hu)]
          rfl
      refine ⟨by simp [hres1_len], ?_, ?_⟩
      · intro v
        rw [hres2_read v.val]
        -- Compute real change at vertex `v`
        have hstep : ∀ u : Fin I.n,
            (((if u.val = (I.G.head ek).val then
                ((Coordinates.read res1 (I.G.head ek).val).1 + S * cp.1,
                 (Coordinates.read res1 (I.G.head ek).val).2 + D * sl + S * cp.2)
              else Coordinates.read res1 u.val).1 : ℝ) -
             ((if u.val = (I.G.head ek).val then
                ((Coordinates.read res1 (I.G.head ek).val).1 + S * cp.1,
                 (Coordinates.read res1 (I.G.head ek).val).2 + D * sl + S * cp.2)
              else Coordinates.read res1 u.val).2 : ℝ)) =
            (((Coordinates.read cur u.val).1 : ℝ) - ((Coordinates.read cur u.val).2 : ℝ)) +
            ((if I.G.head ek = u then (S : ℝ) * (D : ℝ) * (I.cap ek - X (.inr (.inl ek))) else 0) -
             (if I.G.tail ek = u then (S : ℝ) * (D : ℝ) * X (.inl ek) else 0)) := by
          intro u
          have hfl_r : (D : ℝ) * (fl : ℝ) = (S : ℝ) * (D : ℝ) * X (.inl ek) := by
            rw [hflow ek]; change (D : ℝ) * (flows.getD k 0 : ℝ) = _; field_simp [hSr]; ring
          have hsl_r : (D : ℝ) * (sl : ℝ) = (S : ℝ) * (D : ℝ) * X (.inr (.inl ek)) := by
            rw [hslack ek]; change (D : ℝ) * (slacks.getD k 0 : ℝ) = _; field_simp [hSr]; ring
          have hcp_r : (S : ℝ) * ((cp.1 : ℝ) - (cp.2 : ℝ)) = (S : ℝ) * (D : ℝ) * I.cap ek := by
            have hc := hcap ek
            unfold FixedGrid.value raw at hc
            change (S : ℝ) * (((cap.getD k default).1 : ℝ) - ((cap.getD k default).2 : ℝ)) = _
            rw [← hc]; field_simp [hDr]; ring
          have hres1_diff : ∀ w : Fin I.n,
              ((Coordinates.read res1 w.val).1 : ℝ) - ((Coordinates.read res1 w.val).2 : ℝ) =
              ((Coordinates.read cur w.val).1 : ℝ) - ((Coordinates.read cur w.val).2 : ℝ) -
                (if I.G.tail ek = w then (S : ℝ) * (D : ℝ) * X (.inl ek) else 0) := by
            intro w
            rw [hres1_read w.val]
            by_cases htw : I.G.tail ek = w
            · rw [if_pos htw, if_pos (congrArg Fin.val htw.symm), ← htw]
              push_cast; linarith
            · have hne : w.val ≠ (I.G.tail ek).val := fun h => htw (Fin.ext h.symm)
              rw [if_neg htw, if_neg hne, sub_zero]
          by_cases hhu : I.G.head ek = u
          · rw [if_pos hhu, if_pos (congrArg Fin.val hhu.symm), hhu]
            push_cast
            have hd := hres1_diff u
            linarith
          · have hne : u.val ≠ (I.G.head ek).val := fun h => hhu (Fin.ext h.symm)
            rw [if_neg hhu, if_neg hne, hres1_diff u]
            ring
        rw [hstep v, hv v]
        have hfilt : (univ.filter fun e : Fin I.m => e.val < k + 1) =
            insert ek (univ.filter fun e : Fin I.m => e.val < k) := by
          ext e; simp [ek, Fin.ext_iff]; omega
        have hnotmem : ek ∉ univ.filter fun e : Fin I.m => e.val < k := by simp [ek]
        rw [hfilt, Finset.sum_insert hnotmem]
        ring
      · intro e
        rw [hres2_read (I.n + e.val), if_neg (by omega), hres1_read (I.n + e.val),
          if_neg (by omega), he e]
  obtain ⟨hl, hv, he⟩ := hfold I.m le_rfl
  refine ⟨by simpa [res, buildSplitRes, helen] using hl, ?_, ?_⟩
  · intro v
    have hv' := hv v
    have hall : (univ.filter fun e : Fin I.m => e.val < I.m) = univ := by
      ext e; simp [e.isLt]
    rw [hall] at hv'
    change ((Coordinates.read ((List.range edges.length).foldl (splitFoldStep ctx) init) v.val).1 : ℝ) -
      ((Coordinates.read ((List.range edges.length).foldl (splitFoldStep ctx) init) v.val).2 : ℝ) = _
    rw [helen, hv']
    simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
      Digraph.inflow]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ e : Fin I.m, if I.G.head e = v then (S : ℝ) * (D : ℝ) * (I.cap e - X (.inr (.inl e))) else 0) =
        ∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v),
          (S : ℝ) * (D : ℝ) * (I.cap e - X (.inr (.inl e))) := by
      rw [← Finset.sum_filter]
    have h2 : (∑ e : Fin I.m, if I.G.head e = v then X (.inl e) else 0) =
        ∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v), X (.inl e) := by
      rw [← Finset.sum_filter]
    have h3 : (∑ e : Fin I.m, if I.G.tail e = v then (S : ℝ) * (D : ℝ) * X (.inl e) else 0) =
        (S : ℝ) * (D : ℝ) * ∑ e : Fin I.m, if I.G.tail e = v then X (.inl e) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [h1, h2, h3]
    have h4 : (S : ℝ) * (D : ℝ) * (∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v),
          (X (.inl e) + X (.inr (.inl e)) - I.cap e)) =
        (S : ℝ) * (D : ℝ) * (∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v), X (.inl e)) -
        ∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v),
          (S : ℝ) * (D : ℝ) * (I.cap e - X (.inr (.inl e))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h5 : (S : ℝ) * (D : ℝ) * ((∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v), X (.inl e) -
          ∑ e : Fin I.m, if I.G.tail e = v then X (.inl e) else 0) - I.shiftedDemand v -
          ∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v),
            (X (.inl e) + X (.inr (.inl e)) - I.cap e)) =
        (S : ℝ) * (D : ℝ) * (∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v), X (.inl e)) -
        (S : ℝ) * (D : ℝ) * (∑ e : Fin I.m, if I.G.tail e = v then X (.inl e) else 0) -
        (S : ℝ) * (D : ℝ) * I.shiftedDemand v -
        (S : ℝ) * (D : ℝ) * (∑ e ∈ univ.filter (fun e : Fin I.m => I.G.head e = v),
            (X (.inl e) + X (.inr (.inl e)) - I.cap e)) := by ring
    linarith
  · intro e
    change ((Coordinates.read ((List.range edges.length).foldl (splitFoldStep ctx) init) (I.n + e.val)).1 : ℝ) -
      ((Coordinates.read ((List.range edges.length).foldl (splitFoldStep ctx) init) (I.n + e.val)).2 : ℝ) = _
    rw [helen, he e]
    have hread : Coordinates.read init (I.n + e.val) =
        splitInitEntry ((I.n, I.m, D, S), (flows, slacks), (demand, cap)) (I.n + e.val) := by
      simp [init, splitInit, Coordinates.read, Nat.add_lt_add_left e.isLt I.n]
    rw [hread]
    unfold splitInitEntry
    dsimp only
    rw [if_neg (by omega)]
    simp only [Nat.add_sub_cancel_left, BlockInstance.A, BlockInstance.rhs,
      BlockInstance.flowOf, BlockInstance.slackOf]
    have hfl := hflow e
    have hsl := hslack e
    have hcp := hcap e
    unfold FixedGrid.value raw at hcp
    change ((D * (flows.getD e.val 0 + slacks.getD e.val 0) + S * (cap.getD e.val default).2 : ℕ) : ℝ) -
      ((S * (cap.getD e.val default).1 : ℕ) : ℝ) = _
    rw [hfl, hsl, ← hcp]
    push_cast
    field_simp [hSr, hDr]
    ring

theorem buildLoadRes_spec {I : BlockInstance} (X : I.Coord → ℝ)
    (D S : ℕ) (hD : 0 < D) (hS : 0 < S)
    (edges : List (ℕ × ℕ × ℕ)) (flows loads : List ℕ) (coeff : List Parts)
    (hends : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hflow : ∀ e : Fin I.m, X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hload : ∀ l : Fin I.J, X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hcoeff : ∀ e : Fin I.m, FixedGrid.value D (coeff.getD e.val default) = I.coeff e) :
    let lres := buildLoadRes I.J D edges flows loads coeff
    lres.length = I.J ∧
    ∀ l : Fin I.J,
      ((Coordinates.read lres l.val).1 : ℝ) - ((Coordinates.read lres l.val).2 : ℝ) =
        (S : ℝ) * (D : ℝ) * (I.A X (.inr (.inr l)) - I.rhs (.inr (.inr l))) := by
  intro lres
  set ctx : LoadFoldCtx := (edges, flows, coeff)
  set init := loadInit ((I.J, D), loads)
  have helen : edges.length = I.m := by simp [hends]
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hfold : ∀ k ≤ I.m,
      let cur := (List.range k).foldl (loadFoldStep ctx) init
      cur.length = I.J ∧
      ∀ l : Fin I.J,
        ((Coordinates.read cur l.val).1 : ℝ) - ((Coordinates.read cur l.val).2 : ℝ) =
          (S : ℝ) * (D : ℝ) * X (.inr (.inr l)) -
          ∑ e : Fin I.m with e.val < k,
            if I.group e = l then (S : ℝ) * (D : ℝ) * (I.coeff e * X (.inl e)) else 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨by simp [init, loadInit], fun l => ?_⟩
      have hread : Coordinates.read init l.val = loadInitEntry ((I.J, D), loads) l.val := by
        simp [init, loadInit, Coordinates.read, l.isLt]
      dsimp only [List.range_zero, List.foldl_nil]
      rw [hread]
      unfold loadInitEntry
      dsimp only
      simp only [Nat.not_lt_zero, filter_false, sum_empty, sub_zero, Nat.cast_zero]
      rw [hload l]
      change ((D * loads.getD l.val 0 : ℕ) : ℝ) = _
      push_cast
      field_simp [hSr]
    | succ k ih =>
      have hk' : k < I.m := Nat.lt_of_succ_le hk
      obtain ⟨hl, hv⟩ := ih hk'.le
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (loadFoldStep ctx) init
      let ek : Fin I.m := ⟨k, hk'⟩
      have hed : Coordinates.read edges k =
          ((I.G.tail ek).val, (I.G.head ek).val, (I.group ek).val) := by
        simp [Coordinates.read, hends, hk', ek]
      have hg_lt : (I.group ek).val < cur.length := by rw [hl]; exact (I.group ek).isLt
      unfold loadFoldStep
      dsimp only [ctx]
      rw [hed]
      refine ⟨by simp [hl], fun l => ?_⟩
      have hfilt : (univ.filter fun e : Fin I.m => e.val < k + 1) =
          insert ek (univ.filter fun e : Fin I.m => e.val < k) := by
        ext e; simp [ek, Fin.ext_iff]; omega
      have hnotmem : ek ∉ univ.filter fun e : Fin I.m => e.val < k := by simp [ek]
      rw [hfilt, Finset.sum_insert hnotmem]
      by_cases hgl : I.group ek = l
      · rw [if_pos hgl]
        have hset : Coordinates.read (cur.set (I.group ek).val
            ((Coordinates.read cur (I.group ek).val).1 + (Coordinates.read coeff k).2 * Coordinates.read flows k,
             (Coordinates.read cur (I.group ek).val).2 + (Coordinates.read coeff k).1 * Coordinates.read flows k)) l.val =
            ((Coordinates.read cur l.val).1 + (Coordinates.read coeff k).2 * Coordinates.read flows k,
             (Coordinates.read cur l.val).2 + (Coordinates.read coeff k).1 * Coordinates.read flows k) := by
          rw [← hgl]
          simp [Coordinates.read, List.getElem?_set_self hg_lt]
        rw [hset]
        have hterm : ((Coordinates.read coeff k).2 : ℝ) * ((Coordinates.read flows k : ℕ) : ℝ) -
            ((Coordinates.read coeff k).1 : ℝ) * ((Coordinates.read flows k : ℕ) : ℝ) =
            -((S : ℝ) * (D : ℝ) * (I.coeff ek * X (.inl ek))) := by
          have hc := hcoeff ek
          have hf := hflow ek
          unfold FixedGrid.value raw at hc
          change ((coeff.getD k default).2 : ℝ) * (flows.getD k 0 : ℝ) -
            ((coeff.getD k default).1 : ℝ) * (flows.getD k 0 : ℝ) = _
          rw [← hc, hf]
          field_simp [hDr, hSr]
          ring
        have hvl := hv l
        push_cast
        linarith
      · rw [if_neg hgl]
        have hne : (I.group ek).val ≠ l.val := fun h => hgl (Fin.ext h)
        have hset : ∀ v, Coordinates.read (cur.set (I.group ek).val v) l.val =
            Coordinates.read cur l.val := fun v => by
          change (cur.set (I.group ek).val v)[l.val]?.getD default = _
          rw [List.getElem?_set_ne hne]; rfl
        rw [hset, hv l]
        ring
  obtain ⟨hl, hv⟩ := hfold I.m le_rfl
  refine ⟨by simpa [lres, buildLoadRes, helen] using hl, fun l => ?_⟩
  have hvl := hv l
  have hall : (univ.filter fun e : Fin I.m => e.val < I.m) = univ := by
    ext e; simp
  rw [hall] at hvl
  change ((Coordinates.read ((List.range edges.length).foldl (loadFoldStep ctx) init) l.val).1 : ℝ) -
    ((Coordinates.read ((List.range edges.length).foldl (loadFoldStep ctx) init) l.val).2 : ℝ) = _
  rw [helen, hvl]
  simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.loadOf, BlockInstance.flowOf,
    BlockInstance.P, sub_zero]
  rw [mul_sub, Finset.mul_sum, ← Finset.sum_filter]

/-! ## Step 2: Closed-form `c.saddle.M` and `c.saddle.g` -/

/-- Natural boundary weight of cut `C` in terms of integer `flows` and `slacks`. -/
def cutWeightNat (I : BlockInstance) (flows slacks : List ℕ) (C : Finset (Fin (I.n + I.m))) : ℕ :=
  (∑ e : Fin I.m, if (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then
    Coordinates.read flows e.val else 0) +
  (∑ e : Fin I.m, if (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then
    Coordinates.read slacks e.val else 0)

theorem boundary_splitWeights_eq {I : BlockInstance} (X : I.Coord → ℝ) (S : ℕ) (hS : 0 < S)
    (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (C : Finset (Fin (I.n + I.m))) :
    (splitGraph I.G).boundary (splitWeights I X) C =
      (cutWeightNat I flows slacks C : ℝ) / (S : ℝ) := by
  unfold Digraph.boundary cutWeightNat
  rw [Fin.sum_univ_add, Nat.cast_add, add_div, Nat.cast_sum, Nat.cast_sum, sum_div, sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Digraph.Crosses, splitGraph, splitWeights, Fin.addCases_left, BlockInstance.flowOf]
    by_cases hc : (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)
    · have hiff : ¬(Fin.castAdd I.m (I.G.tail e) ∈ C ↔ Fin.natAdd I.n e ∈ C) := by
        intro h; exact hc (propext h)
      rw [if_pos (by tauto), if_pos hc, hflow e]; rfl
    · have hiff : Fin.castAdd I.m (I.G.tail e) ∈ C ↔ Fin.natAdd I.n e ∈ C := by
        by_contra h; exact hc (fun heq => h (heq ▸ Iff.rfl))
      rw [if_neg (by tauto), if_neg hc, Nat.cast_zero, zero_div]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Digraph.Crosses, splitGraph, splitWeights, Fin.addCases_right, BlockInstance.slackOf]
    by_cases hc : (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)
    · have hiff : ¬(Fin.castAdd I.m (I.G.head e) ∈ C ↔ Fin.natAdd I.n e ∈ C) := by
        intro h; exact hc (propext h)
      rw [if_pos (by tauto), if_pos hc, hslack e]; rfl
    · have hiff : Fin.castAdd I.m (I.G.head e) ∈ C ↔ Fin.natAdd I.n e ∈ C := by
        by_contra h; exact hc (fun heq => h (heq ▸ Iff.rfl))
      rw [if_neg (by tauto), if_neg hc, Nat.cast_zero, zero_div]

theorem M_cut_formulas {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S : ℕ) (hS : 0 < S) (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) :
    let C := c.cuts.get kk
    let W := cutWeightNat I flows slacks C
    (∀ e : Fin I.m,
      c.saddle.M (coordIx c (.inl e)) (priceIx c (.inl kk)) =
        if Fin.castAdd I.m (I.G.tail e) ∈ C ∧ Fin.natAdd I.n e ∉ C then
          -(((Coordinates.read flows e.val : ℕ) : ℝ) / W)
        else if Fin.castAdd I.m (I.G.tail e) ∉ C ∧ Fin.natAdd I.n e ∈ C then
          ((Coordinates.read flows e.val : ℕ) : ℝ) / W
        else 0) ∧
    (∀ e : Fin I.m,
      c.saddle.M (coordIx c (.inr (.inl e))) (priceIx c (.inl kk)) =
        if Fin.castAdd I.m (I.G.head e) ∈ C ∧ Fin.natAdd I.n e ∉ C then
          -(((Coordinates.read slacks e.val : ℕ) : ℝ) / W)
        else if Fin.castAdd I.m (I.G.head e) ∉ C ∧ Fin.natAdd I.n e ∈ C then
          ((Coordinates.read slacks e.val : ℕ) : ℝ) / W
        else 0) ∧
    (∀ j : Fin I.J, c.saddle.M (coordIx c (.inr (.inr j))) (priceIx c (.inl kk)) = 0) := by
  intro C W
  have hW := boundary_splitWeights_eq c.t.X S hS flows slacks hflow hslack C
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro e
    rw [hM (.inl e) (.inl kk)]
    unfold colQ
    rw [(AT_priceOf _ 0).1 e]
    unfold Digraph.grad
    rw [hW]
    simp only [ind, splitGraph, Fin.addCases_left]
    rw [hflow e]
    change ((Coordinates.read flows e.val : ℕ) : ℝ) / S *
      ((if Fin.natAdd I.n e ∈ C then (1 : ℝ) else 0) / ((W : ℝ) / S) -
       (if Fin.castAdd I.m (I.G.tail e) ∈ C then (1 : ℝ) else 0) / ((W : ℝ) / S)) = _
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW0
      by_cases h1 : Fin.castAdd I.m (I.G.tail e) ∈ C <;> by_cases h2 : Fin.natAdd I.n e ∈ C
      · simp [h1, h2]
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
        field_simp [hSr, hWr]; ring
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, false_and]
        field_simp [hSr, hWr]; ring
      · simp [h1, h2]
  · intro e
    rw [hM (.inr (.inl e)) (.inl kk)]
    unfold colQ
    rw [(AT_priceOf _ 0).2.1 e]
    unfold Digraph.grad
    rw [hW]
    simp only [ind, splitGraph, Fin.addCases_right]
    rw [hslack e]
    change ((Coordinates.read slacks e.val : ℕ) : ℝ) / S *
      ((if Fin.natAdd I.n e ∈ C then (1 : ℝ) else 0) / ((W : ℝ) / S) -
       (if Fin.castAdd I.m (I.G.head e) ∈ C then (1 : ℝ) else 0) / ((W : ℝ) / S)) = _
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW0
      by_cases h1 : Fin.castAdd I.m (I.G.head e) ∈ C <;> by_cases h2 : Fin.natAdd I.n e ∈ C
      · simp [h1, h2]
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
        field_simp [hSr, hWr]; ring
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, false_and]
        field_simp [hSr, hWr]; ring
      · simp [h1, h2]
  · intro j
    rw [hM (.inr (.inr j)) (.inl kk)]
    unfold colQ
    rw [(AT_priceOf _ 0).2.2.1 j, mul_zero]

theorem M_cut_ne_zero_iff {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S : ℕ) (hS : 0 < S) (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) :
    let C := c.cuts.get kk
    (∀ e : Fin I.m, c.saddle.M (coordIx c (.inl e)) (priceIx c (.inl kk)) ≠ 0 ↔
      (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)) ∧
    (∀ e : Fin I.m, c.saddle.M (coordIx c (.inr (.inl e))) (priceIx c (.inl kk)) ≠ 0 ↔
      (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)) := by
  intro C
  obtain ⟨hf, hs, -⟩ := M_cut_formulas c S hS flows slacks hflow hslack hM kk
  have hfl_pos : ∀ e : Fin I.m, 0 < Coordinates.read flows e.val := by
    intro e
    have hp : 0 < c.t.X (.inl e) := c.trimmedInv.pos (.inl e)
    rw [hflow e] at hp
    have : (0 : ℝ) < (flows.getD e.val 0 : ℝ) :=
      (div_pos_iff_of_pos_right (by exact_mod_cast hS : (0 : ℝ) < S)).mp hp
    exact_mod_cast this
  have hsl_pos : ∀ e : Fin I.m, 0 < Coordinates.read slacks e.val := by
    intro e
    have hp : 0 < c.t.X (.inr (.inl e)) := c.trimmedInv.pos (.inr (.inl e))
    rw [hslack e] at hp
    have : (0 : ℝ) < (slacks.getD e.val 0 : ℝ) :=
      (div_pos_iff_of_pos_right (by exact_mod_cast hS : (0 : ℝ) < S)).mp hp
    exact_mod_cast this
  constructor
  · intro e
    rw [hf e]
    dsimp only [C]
    by_cases h1 : Fin.castAdd I.m (I.G.tail e) ∈ c.cuts.get kk <;>
      by_cases h2 : Fin.natAdd I.n e ∈ c.cuts.get kk
    · rw [if_neg (by tauto), if_neg (by tauto)]; exact ⟨fun h => absurd rfl h, fun h => absurd (propext (by tauto)) h⟩
    · have hne : (Fin.castAdd I.m (I.G.tail e) ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e ∈ c.cuts.get kk) := by
        intro heq; exact h2 (heq ▸ h1)
      have hWpos : 0 < cutWeightNat I flows slacks (c.cuts.get kk) := by
        unfold cutWeightNat
        have hle : Coordinates.read flows e.val ≤
            ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.tail e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read flows e'.val else 0 := by
          have := Finset.single_le_sum (f := fun e' : Fin I.m =>
            if (Fin.castAdd I.m (I.G.tail e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read flows e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
          rwa [if_pos hne] at this
        have := hfl_pos e; omega
      rw [if_pos ⟨h1, h2⟩, iff_true_intro hne, iff_true, ne_eq, neg_eq_zero, div_eq_zero_iff,
        Nat.cast_eq_zero, Nat.cast_eq_zero, not_or]
      exact ⟨(hfl_pos e).ne', hWpos.ne'⟩
    · have hne : (Fin.castAdd I.m (I.G.tail e) ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e ∈ c.cuts.get kk) := by
        intro heq; exact h1 (heq.symm ▸ h2)
      have hWpos : 0 < cutWeightNat I flows slacks (c.cuts.get kk) := by
        unfold cutWeightNat
        have hle : Coordinates.read flows e.val ≤
            ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.tail e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read flows e'.val else 0 := by
          have := Finset.single_le_sum (f := fun e' : Fin I.m =>
            if (Fin.castAdd I.m (I.G.tail e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read flows e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
          rwa [if_pos hne] at this
        have := hfl_pos e; omega
      rw [if_neg (by tauto), if_pos ⟨h1, h2⟩, iff_true_intro hne, iff_true, ne_eq, div_eq_zero_iff,
        Nat.cast_eq_zero, Nat.cast_eq_zero, not_or]
      exact ⟨(hfl_pos e).ne', hWpos.ne'⟩
    · rw [if_neg (by tauto), if_neg (by tauto)]; exact ⟨fun h => absurd rfl h, fun h => absurd (propext (by tauto)) h⟩
  · intro e
    rw [hs e]
    dsimp only [C]
    by_cases h1 : Fin.castAdd I.m (I.G.head e) ∈ c.cuts.get kk <;>
      by_cases h2 : Fin.natAdd I.n e ∈ c.cuts.get kk
    · rw [if_neg (by tauto), if_neg (by tauto)]; exact ⟨fun h => absurd rfl h, fun h => absurd (propext (by tauto)) h⟩
    · have hne : (Fin.castAdd I.m (I.G.head e) ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e ∈ c.cuts.get kk) := by
        intro heq; exact h2 (heq ▸ h1)
      have hWpos : 0 < cutWeightNat I flows slacks (c.cuts.get kk) := by
        unfold cutWeightNat
        have hle : Coordinates.read slacks e.val ≤
            ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.head e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read slacks e'.val else 0 := by
          have := Finset.single_le_sum (f := fun e' : Fin I.m =>
            if (Fin.castAdd I.m (I.G.head e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read slacks e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
          rwa [if_pos hne] at this
        have := hsl_pos e; omega
      rw [if_pos ⟨h1, h2⟩, iff_true_intro hne, iff_true, ne_eq, neg_eq_zero, div_eq_zero_iff,
        Nat.cast_eq_zero, Nat.cast_eq_zero, not_or]
      exact ⟨(hsl_pos e).ne', hWpos.ne'⟩
    · have hne : (Fin.castAdd I.m (I.G.head e) ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e ∈ c.cuts.get kk) := by
        intro heq; exact h1 (heq.symm ▸ h2)
      have hWpos : 0 < cutWeightNat I flows slacks (c.cuts.get kk) := by
        unfold cutWeightNat
        have hle : Coordinates.read slacks e.val ≤
            ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.head e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read slacks e'.val else 0 := by
          have := Finset.single_le_sum (f := fun e' : Fin I.m =>
            if (Fin.castAdd I.m (I.G.head e') ∈ c.cuts.get kk) ≠ (Fin.natAdd I.n e' ∈ c.cuts.get kk) then
              Coordinates.read slacks e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
          rwa [if_pos hne] at this
        have := hsl_pos e; omega
      rw [if_neg (by tauto), if_pos ⟨h1, h2⟩, iff_true_intro hne, iff_true, ne_eq, div_eq_zero_iff,
        Nat.cast_eq_zero, Nat.cast_eq_zero, not_or]
      exact ⟨(hsl_pos e).ne', hWpos.ne'⟩
    · rw [if_neg (by tauto), if_neg (by tauto)]; exact ⟨fun h => absurd rfl h, fun h => absurd (propext (by tauto)) h⟩

theorem M_load_formulas {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S : ℕ) (hD : 0 < D) (hS : 0 < S)
    (flows loads : List ℕ) (coeff : List Parts)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hcoeff : ∀ e : Fin I.m, FixedGrid.value D (coeff.getD e.val default) = I.coeff e)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (l : Fin I.J) :
    (∀ e : Fin I.m,
      c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)) =
        if I.group e = l then
          (((Coordinates.read flows e.val * (Coordinates.read coeff e.val).2 : ℕ) : ℝ) -
            ((Coordinates.read flows e.val * (Coordinates.read coeff e.val).1 : ℕ) : ℝ)) /
          ((4 * D * Coordinates.read loads l.val : ℕ) : ℝ)
        else 0) ∧
    (∀ e : Fin I.m,
      c.saddle.M (coordIx c (.inl e)) (priceIx c (.inr l)) ≠ 0 ↔ I.group e = l) ∧
    (∀ e : Fin I.m, c.saddle.M (coordIx c (.inr (.inl e))) (priceIx c (.inr l)) = 0) ∧
    (∀ j : Fin I.J,
      c.saddle.M (coordIx c (.inr (.inr j))) (priceIx c (.inr l)) =
        if j = l then 1 / 4 else 0) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hld_pos : 0 < Coordinates.read loads l.val := by
    have hp : 0 < c.t.X (.inr (.inr l)) := c.trimmedInv.pos (.inr (.inr l))
    rw [hload l] at hp
    have : (0 : ℝ) < (loads.getD l.val 0 : ℝ) :=
      (div_pos_iff_of_pos_right (by exact_mod_cast hS : (0 : ℝ) < S)).mp hp
    exact_mod_cast this
  have hldr : ((Coordinates.read loads l.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hld_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    rw [hM (.inl e) (.inr l)]
    simp only [colQ, BlockInstance.AT, loadPrice, BlockInstance.loadOf, sub_zero, zero_add]
    by_cases hgl : I.group e = l
    · rw [if_pos hgl, if_pos hgl]
      have hfl := hflow e
      have hld := hload l
      have hcf := hcoeff e
      unfold FixedGrid.value raw at hcf
      rw [hfl, hld, ← hcf]
      change ((Coordinates.read flows e.val : ℕ) : ℝ) / S *
        (0 - (((Coordinates.read coeff e.val).1 : ℝ) - ((Coordinates.read coeff e.val).2 : ℝ)) / D *
          (1 / (4 * (((Coordinates.read loads l.val : ℕ) : ℝ) / S)))) = _
      push_cast
      field_simp [hSr, hDr, hldr]
      ring
    · rw [if_neg hgl, if_neg hgl]
      ring
  · intro e
    rw [hM (.inl e) (.inr l)]
    simp only [colQ, BlockInstance.AT, loadPrice, BlockInstance.loadOf, sub_zero, zero_add]
    by_cases hgl : I.group e = l
    · rw [if_pos hgl]
      have hXpos := c.trimmedInv.pos (.inl e)
      have hZpos := c.trimmedInv.pos (.inr (.inr l))
      have hcpos := I.coeff_pos e
      simp only [hgl, iff_true, ne_eq, mul_eq_zero, zero_sub, neg_eq_zero, div_eq_zero_iff,
        not_or]
      exact ⟨hXpos.ne', hcpos.ne', one_ne_zero, by norm_num, hZpos.ne'⟩
    · rw [if_neg hgl]
      simp [hgl]
  · intro e
    rw [hM (.inr (.inl e)) (.inr l)]
    simp [colQ, BlockInstance.AT, loadPrice]
  · intro j
    rw [hM (.inr (.inr j)) (.inr l)]
    simp only [colQ, BlockInstance.AT, loadPrice, BlockInstance.loadOf]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      have hZpos := c.trimmedInv.pos (.inr (.inr j))
      field_simp [hZpos.ne']
    · rw [if_neg hjl, if_neg hjl, mul_zero]

theorem g_cut_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S hN hD' : ℕ) (hD : 0 < D) (hS : 0 < S) (hhD : 0 < hD')
    (flows slacks : List ℕ) (splitRes : List Parts)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hh : c.params.h = (hN : ℝ) / hD')
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h)
    (hresV : ∀ v : Fin I.n,
      ((Coordinates.read splitRes v.val).1 : ℝ) - ((Coordinates.read splitRes v.val).2 : ℝ) =
        (S : ℝ) * (D : ℝ) *
          ((I.A c.t.X (.inl v) - I.rhs (.inl v)) -
            ∑ e : Fin I.m with I.G.head e = v, (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e)))))
    (hresE : ∀ e : Fin I.m,
      ((Coordinates.read splitRes (I.n + e.val)).1 : ℝ) - ((Coordinates.read splitRes (I.n + e.val)).2 : ℝ) =
        (S : ℝ) * (D : ℝ) * (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))
    (kk : Fin c.cuts.length) :
    let C := c.cuts.get kk
    let W := cutWeightNat I flows slacks C
    let sumPos := ∑ u ∈ C, (Coordinates.read splitRes u.val).1
    let sumNeg := ∑ u ∈ C, (Coordinates.read splitRes u.val).2
    c.saddle.g (priceIx c (.inl kk)) =
      (((sumPos * hD' : ℕ) : ℝ) - ((sumNeg * hD' : ℕ) : ℝ)) / ((D * W * hN : ℕ) : ℝ) := by
  intro C W sumPos sumNeg
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hhDr : (hD' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhD.ne'
  have hhN_pos : 0 < hN := by
    have hp := c.hyp.h_pos
    rw [hh] at hp
    have : (0 : ℝ) < hN := (div_pos_iff_of_pos_right (by exact_mod_cast hhD : (0 : ℝ) < hD')).mp hp
    exact_mod_cast this
  have hhNr : (hN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhN_pos.ne'
  have hW := boundary_splitWeights_eq c.t.X S hS flows slacks hflow hslack C
  rw [hg (.inl kk), hh]
  unfold colQ
  -- Compute `∑ r, priceOf (ind C / W_C) r * (A X r - rhs r)`
  have hsum : (∑ r : I.Row, priceOf I (fun u => ind I C u /
        (splitGraph I.G).boundary (splitWeights I c.t.X) C) r * (I.A c.t.X r - I.rhs r)) =
      (((sumPos : ℝ) - (sumNeg : ℝ)) / ((S : ℝ) * (D : ℝ))) / ((W : ℝ) / (S : ℝ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [priceOf, zero_mul, sum_const_zero, add_zero, hW]
    have hsplit_sum : ((sumPos : ℝ) - (sumNeg : ℝ)) =
        (S : ℝ) * (D : ℝ) *
          ((∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) * (I.A c.t.X (.inl v) - I.rhs (.inl v))) +
           (∑ e : Fin I.m, (ind I C (Fin.natAdd I.n e) - ind I C (Fin.castAdd I.m (I.G.head e))) *
              (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) := by
      have hC_sum : (sumPos : ℝ) - (sumNeg : ℝ) =
          ∑ u : Fin (I.n + I.m), ind I C u *
            (((Coordinates.read splitRes u.val).1 : ℝ) - ((Coordinates.read splitRes u.val).2 : ℝ)) := by
        simp only [sumPos, sumNeg, Nat.cast_sum, ← Finset.sum_sub_distrib, ind, ite_mul,
          one_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine (Finset.sum_congr (by ext u; simp) fun u _ => rfl).symm
      rw [hC_sum, Fin.sum_univ_add]
      have hleft : (∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) *
          (((Coordinates.read splitRes (Fin.castAdd I.m v).val).1 : ℝ) -
           ((Coordinates.read splitRes (Fin.castAdd I.m v).val).2 : ℝ))) =
          (S : ℝ) * (D : ℝ) *
            ((∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) * (I.A c.t.X (.inl v) - I.rhs (.inl v))) -
             (∑ e : Fin I.m, ind I C (Fin.castAdd I.m (I.G.head e)) *
                (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) := by
        have hswap : (∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) *
            ∑ e : Fin I.m with I.G.head e = v, (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e)))) =
            ∑ e : Fin I.m, ind I C (Fin.castAdd I.m (I.G.head e)) *
              (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))) := by
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by simp
        rw [← hswap, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hv := hresV v
        simp only [Fin.val_castAdd]
        rw [hv]; ring
      have hright : (∑ e : Fin I.m, ind I C (Fin.natAdd I.n e) *
          (((Coordinates.read splitRes (Fin.natAdd I.n e).val).1 : ℝ) -
           ((Coordinates.read splitRes (Fin.natAdd I.n e).val).2 : ℝ))) =
          (S : ℝ) * (D : ℝ) *
            ∑ e : Fin I.m, ind I C (Fin.natAdd I.n e) *
              (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Fin.val_natAdd]
        rw [hresE e]; ring
      rw [hleft, hright]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit_sum]
    have hdiv_sum : (∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) / ((W : ℝ) / S) *
          (I.A c.t.X (.inl v) - I.rhs (.inl v))) +
        (∑ e : Fin I.m, (ind I C (Fin.natAdd I.n e) / ((W : ℝ) / S) -
          ind I C (Fin.castAdd I.m (I.G.head e)) / ((W : ℝ) / S)) *
          (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e)))) =
        ((∑ v : Fin I.n, ind I C (Fin.castAdd I.m v) * (I.A c.t.X (.inl v) - I.rhs (.inl v))) +
         (∑ e : Fin I.m, (ind I C (Fin.natAdd I.n e) - ind I C (Fin.castAdd I.m (I.G.head e))) *
          (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) / ((W : ℝ) / S) := by
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => by ring
      · refine Finset.sum_congr rfl fun e _ => by ring
    rw [hdiv_sum]
    by_cases hW0 : W = 0
    · simp [hW0]
    · have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW0
      field_simp [hSr, hDr, hWr]
  rw [hsum]
  by_cases hW0 : W = 0
  · simp [hW0]
  · have hWr : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW0
    push_cast
    field_simp [hSr, hDr, hWr, hhNr, hhDr]

theorem g_load_eq {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S hN hD' : ℕ) (hD : 0 < D) (hS : 0 < S) (hhD : 0 < hD')
    (loads : List ℕ) (loadRes : List Parts)
    (hload : ∀ l : Fin I.J, c.t.X (.inr (.inr l)) = (loads.getD l.val 0 : ℝ) / S)
    (hh : c.params.h = (hN : ℝ) / hD')
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h)
    (hlres : ∀ l : Fin I.J,
      ((Coordinates.read loadRes l.val).1 : ℝ) - ((Coordinates.read loadRes l.val).2 : ℝ) =
        (S : ℝ) * (D : ℝ) * (I.A c.t.X (.inr (.inr l)) - I.rhs (.inr (.inr l))))
    (l : Fin I.J) :
    c.saddle.g (priceIx c (.inr l)) =
      ((((Coordinates.read loadRes l.val).1 * hD' : ℕ) : ℝ) -
        (((Coordinates.read loadRes l.val).2 * hD' : ℕ) : ℝ)) /
      ((4 * D * Coordinates.read loads l.val * hN : ℕ) : ℝ) := by
  have hDr : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hhDr : (hD' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhD.ne'
  have hhN_pos : 0 < hN := by
    have hp := c.hyp.h_pos; rw [hh] at hp
    have : (0 : ℝ) < hN := (div_pos_iff_of_pos_right (by exact_mod_cast hhD : (0 : ℝ) < hD')).mp hp
    exact_mod_cast this
  have hhNr : (hN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hhN_pos.ne'
  have hld_pos : 0 < Coordinates.read loads l.val := by
    have hp := c.trimmedInv.pos (.inr (.inr l)); rw [hload l] at hp
    have : (0 : ℝ) < (loads.getD l.val 0 : ℝ) :=
      (div_pos_iff_of_pos_right (by exact_mod_cast hS : (0 : ℝ) < S)).mp hp
    exact_mod_cast this
  have hldr : ((Coordinates.read loads l.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hld_pos.ne'
  rw [hg (.inr l), hh]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [colQ, loadPrice, zero_mul, sum_const_zero, zero_add, ite_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, BlockInstance.loadOf]
  rw [hload l]
  have hr := hlres l
  change (1 / (4 * (((Coordinates.read loads l.val : ℕ) : ℝ) / S)) * _) / _ = _
  push_cast
  have hres_eq : I.A c.t.X (.inr (.inr l)) - I.rhs (.inr (.inr l)) =
      (((Coordinates.read loadRes l.val).1 : ℝ) - ((Coordinates.read loadRes l.val).2 : ℝ)) /
        ((S : ℝ) * (D : ℝ)) := by
    rw [hr]; field_simp [hSr, hDr]
  rw [hres_eq]
  field_simp [hSr, hDr, hldr, hhNr, hhDr]

end

end BlockFlow.Word.Setup.CutsProof
