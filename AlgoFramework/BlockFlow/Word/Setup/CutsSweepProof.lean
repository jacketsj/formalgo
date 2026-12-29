import BlockFlow.Word.Setup.CutsProof
import BlockFlow.Word.Setup.BlocksProof
import BlockFlow.Word.Setup.Matrix
import BlockFlow.Ipm.Nonlinear.Words.Sampler.Grid
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Image

/-!
# Correctness of Cut Passes 1 & 2, Double Bucketing, and `Matrix.buildMatrix`

Proves that `Cuts.buildCuts` and `Matrix.buildMatrix` produce the exact mathematical tables:
1. Segment lemmas relating `Cuts.rowLen` / `Cuts.segStart` to `Segments.slice`, and
   `Cuts.cutWorkSum ≤ (c.cuts.map fun C => ∑ v ∈ C, (1 + splitDegree I v)).sum`.
2. Pass 1 (`cutDeg`, `cutW`, `cutG`) and Pass 2 (`cutRaw`) specs.
3. Double bucketing (`cutRowEnds/Flat`, `cutColCounts/Ends/Flat`, `cutColTotals`, `cutWeights`).
4. `Matrix.buildMatrix` specs:
   - `priceCols = List.ofFn (PriceTable.column c.saddle nG)`
   - `weights = List.ofFn (Seed.weight c.saddle nG (Sampler.ColumnMasses.canonicalGrid c.saddle nG))`
   - `(colLens, flatKeys, flatMasses) = (Sampler.ColumnMasses.canonicalGrid c.saddle nG).words`
   - `cutRowEnds/Flat` (sorted cut row entries for `a < 2*m`) and `flowLoadVals` (for `e < m`).
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.CutsSweepProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Sampler
open BlockFlow.Impl BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.Cuts BlockFlow.Word.Setup.Matrix
open BlockFlow.Word.Setup.BlocksProof BlockFlow.Word.Setup.CutsProof
open SaddleSystem Finset
open scoped Classical

noncomputable section

private theorem slice_length_gen {α : Type} (ends : List ℕ) (flat : List α) (i : ℕ) :
    (Segments.slice (ends, flat) i).length =
      min (Coordinates.read ends i - Segments.start (ends, flat) i)
        (flat.length - Segments.start (ends, flat) i) := by
  unfold Segments.slice Segments.size Segments.stop Coordinates.read
  rw [List.length_take, List.length_drop]
  rfl

private theorem nodup_of_toFinset_card {α : Type} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem hmem] at h
      have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
      omega
    · have hnot : a ∉ t.toFinset := by simpa using ha
      rw [Finset.card_insert_of_notMem hnot] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

/-! ## Step 1: Segment helpers (`rowLen` = `(Segments.slice ...).length`) -/

theorem segStart_eq_segments_start (ends flat : List ℕ) (i : ℕ) :
    segStart ends i = Segments.start (ends, flat) i := by
  unfold segStart Segments.start Segments.stop Coordinates.read
  rfl

theorem segLen_eq_segments_size (ends flat : List ℕ) (i : ℕ) :
    segLen ends i = Segments.size (ends, flat) i := by
  unfold segLen Segments.size Segments.stop Coordinates.read
  rw [segStart_eq_segments_start ends flat]
  rfl

theorem rowLen_eq_slice_length (ends flat : List ℕ) (i : ℕ) :
    rowLen ends flat i = (Segments.slice (ends, flat) i).length := by
  unfold rowLen Segments.slice
  rw [List.length_take, List.length_drop, segStart_eq_segments_start ends flat,
    ← segLen_eq_segments_size ends flat]
  unfold segLen
  rw [segStart_eq_segments_start ends flat]
  dsimp only
  split_ifs with h <;> omega

theorem read_segStart_add_eq_slice (ends flat : List ℕ) (i t : ℕ)
    (ht : t < rowLen ends flat i) :
    Coordinates.read flat (segStart ends i + t) =
      (Segments.slice (ends, flat) i)[t]'(rowLen_eq_slice_length ends flat i ▸ ht) := by
  have ht' : t < (Segments.slice (ends, flat) i).length :=
    rowLen_eq_slice_length ends flat i ▸ ht
  have hlt : segStart ends i + t < flat.length := by
    unfold rowLen at ht
    dsimp only at ht
    split_ifs at ht <;> omega
  unfold Coordinates.read
  rw [List.getElem?_eq_getElem hlt]
  change flat[segStart ends i + t]'hlt = _
  simp only [Segments.slice, List.getElem_take, List.getElem_drop,
    ← segStart_eq_segments_start ends flat]

theorem map_range_rowLen_eq_slice (ends flat : List ℕ) (i : ℕ) :
    (List.range (rowLen ends flat i)).map (fun t => Coordinates.read flat (segStart ends i + t)) =
      Segments.slice (ends, flat) i := by
  apply List.ext_getElem
  · simp [rowLen_eq_slice_length]
  · intro t ht1 _
    simp only [List.getElem_map, List.getElem_range]
    exact read_segStart_add_eq_slice ends flat i t (by simpa using ht1)

private theorem sum_fin_filter_card {n : ℕ}
    (l : List ℕ) (S : Finset (Fin n)) (hnodup : l.Nodup)
    (hbnd : ∀ u ∈ l, u < n) (hmem : ∀ u : Fin n, u.val ∈ l ↔ u ∈ S) :
    l.length = S.card := by
  have hperm : l.Perm (S.toList.map Fin.val) := by
    refine (List.perm_ext_iff_of_nodup hnodup ?_).mpr ?_
    · exact (Finset.nodup_toList S).map Fin.val_injective
    · intro x
      constructor
      · intro hx
        have hlt := hbnd x hx
        refine List.mem_map.mpr ⟨⟨x, hlt⟩, Finset.mem_toList.mpr ((hmem ⟨x, hlt⟩).mp hx), rfl⟩
      · intro hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact (hmem u).mpr (Finset.mem_toList.mp hu)
  rw [hperm.length_eq, List.length_map, Finset.length_toList]

private theorem list_sum_map_eq_finset_sum {n : ℕ} {β : Type} [AddCommMonoid β]
    (l : List ℕ) (S : Finset (Fin n)) (hnodup : l.Nodup)
    (hbnd : ∀ u ∈ l, u < n) (hmem : ∀ u : Fin n, u.val ∈ l ↔ u ∈ S)
    (f : ℕ → β) :
    (l.map f).sum = ∑ u ∈ S, f u.val := by
  have hperm : l.Perm (S.toList.map Fin.val) := by
    refine (List.perm_ext_iff_of_nodup hnodup ?_).mpr ?_
    · exact (Finset.nodup_toList S).map Fin.val_injective
    · intro x
      constructor
      · intro hx
        have hlt := hbnd x hx
        refine List.mem_map.mpr ⟨⟨x, hlt⟩, Finset.mem_toList.mpr ((hmem ⟨x, hlt⟩).mp hx), rfl⟩
      · intro hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact (hmem u).mpr (Finset.mem_toList.mp hu)
  rw [(hperm.map f).sum_eq, List.map_map, ← Finset.sum_map_toList]
  rfl

/-- `Cuts.cutWorkSum` is bounded by the exact cut-degree term in `Setup.volume`. -/
theorem cutWorkSum_le_cuts_sum {I : BlockInstance} (cuts : List (Finset (Fin (I.n + I.m))))
    (incEnds incFlat cutEnds cutVerts : List ℕ)
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hcutsLen : cutEnds.length = cuts.length)
    (hcuts : ∀ j : Fin cuts.length, (Segments.slice (cutEnds, cutVerts) j.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) j.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) j.val ↔ v ∈ cuts.get j) :
    cutWorkSum I.n incEnds incFlat cutEnds cutVerts ≤
      (cuts.map fun C => ∑ v ∈ C, (1 +
        if h : v.val < I.n then
          (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card
        else 2)).sum := by
  unfold cutWorkSum
  rw [hcutsLen]
  have hmap : cuts.map (fun C => ∑ v ∈ C, (1 +
      if h : v.val < I.n then
        (univ.filter fun e => I.G.tail e = ⟨v.val, h⟩ ∨ I.G.head e = ⟨v.val, h⟩).card
      else 2)) =
      (List.range cuts.length).map (fun kk =>
        if h : kk < cuts.length then
          ∑ v ∈ cuts.get ⟨kk, h⟩, (1 +
            if hv : v.val < I.n then
              (univ.filter fun e => I.G.tail e = ⟨v.val, hv⟩ ∨ I.G.head e = ⟨v.val, hv⟩).card
            else 2)
        else 0) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi' : i < cuts.length := by simpa using hi1
      simp [hi']
  rw [hmap]
  have hle_sum : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ x ∈ l, f x ≤ g x) →
      (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  apply hle_sum
  intro kk hkk
  have hkkLt : kk < cuts.length := List.mem_range.mp hkk
  rw [dif_pos hkkLt]
  obtain ⟨hnodup, hbnd, hmem⟩ := hcuts ⟨kk, hkkLt⟩
  set C := cuts.get ⟨kk, hkkLt⟩
  have hlen : rowLen cutEnds cutVerts kk = C.card := by
    rw [rowLen_eq_slice_length]
    exact sum_fin_filter_card _ C hnodup hbnd hmem
  have hinner : ((List.range (rowLen cutEnds cutVerts kk)).map fun t =>
      if Coordinates.read cutVerts (segStart cutEnds kk + t) < I.n then
        rowLen incEnds incFlat (Coordinates.read cutVerts (segStart cutEnds kk + t))
      else 1).sum =
      ∑ v ∈ C, (if v.val < I.n then rowLen incEnds incFlat v.val else 1) := by
    have hcomp : ((List.range (rowLen cutEnds cutVerts kk)).map fun t =>
        if Coordinates.read cutVerts (segStart cutEnds kk + t) < I.n then
          rowLen incEnds incFlat (Coordinates.read cutVerts (segStart cutEnds kk + t))
        else 1) =
        (Segments.slice (cutEnds, cutVerts) kk).map
          (fun u => if u < I.n then rowLen incEnds incFlat u else 1) := by
      rw [← map_range_rowLen_eq_slice, List.map_map]; rfl
    rw [hcomp]
    exact list_sum_map_eq_finset_sum _ C hnodup hbnd hmem _
  dsimp only
  rw [hinner, hlen, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun v _ => ?_) _
  by_cases hv : v.val < I.n
  · rw [if_pos hv, dif_pos hv, rowLen_eq_slice_length]
    obtain ⟨hn, hb, hm⟩ := hinc ⟨v.val, hv⟩
    have hcard := sum_fin_filter_card (Segments.slice (incEnds, incFlat) v.val)
      (univ.filter fun e => I.G.tail e = ⟨v.val, hv⟩ ∨ I.G.head e = ⟨v.val, hv⟩)
      hn hb (fun e => by simpa using hm e)
    exact hcard.le
  · rw [if_neg hv, dif_neg hv]
    omega

/-! ## Step 2: Cut Pass 1 correctness (`cutDeg`, `cutW`, `cutG`) -/

/-- Exact number of crossing half-edges for cut `C`. -/
def cutCrossCount (I : BlockInstance) (C : Finset (Fin (I.n + I.m))) : ℕ :=
  (univ.filter fun e : Fin I.m => (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)).card +
  (univ.filter fun e : Fin I.m => (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C)).card

private theorem markCutStep_spec {I : BlockInstance}
    (cutEnds cutVerts : List ℕ) (splitRes : List Parts) (kk tag : ℕ)
    (C : Finset (Fin (I.n + I.m)))
    (hnodup : (Segments.slice (cutEnds, cutVerts) kk).Nodup)
    (hbnd : ∀ u ∈ Segments.slice (cutEnds, cutVerts) kk, u < I.n + I.m)
    (hmem : ∀ u : Fin (I.n + I.m), u.val ∈ Segments.slice (cutEnds, cutVerts) kk ↔ u ∈ C)
    (mark : List ℕ) (hmlen : mark.length = I.n + I.m)
    (hmprev : ∀ u < I.n + I.m, Coordinates.read mark u < tag) :
    let start := segStart cutEnds kk
    let len := rowLen cutEnds cutVerts kk
    let out := (List.range len).foldl (markCutStep ((start, len, tag), cutVerts, splitRes))
      (mark, (0, 0))
    out.1.length = I.n + I.m ∧
    (∀ u < I.n + I.m, Coordinates.read out.1 u ≤ tag) ∧
    (∀ u : Fin (I.n + I.m), Coordinates.read out.1 u.val = tag ↔ u ∈ C) ∧
    out.2.1 = (∑ u ∈ C, (Coordinates.read splitRes u.val).1) ∧
    out.2.2 = (∑ u ∈ C, (Coordinates.read splitRes u.val).2) := by
  intro start len
  set ctx : MarkCtx := ((start, len, tag), cutVerts, splitRes)
  have hfold : ∀ t ≤ len,
      let out := (List.range t).foldl (markCutStep ctx) (mark, (0, 0))
      let pref := (Segments.slice (cutEnds, cutVerts) kk).take t
      out.1.length = I.n + I.m ∧
      (∀ u < I.n + I.m, Coordinates.read out.1 u ≤ tag) ∧
      (∀ u < I.n + I.m, Coordinates.read out.1 u = tag ↔ u ∈ pref) ∧
      out.2.1 = (pref.map fun u => (Coordinates.read splitRes u).1).sum ∧
      out.2.2 = (pref.map fun u => (Coordinates.read splitRes u).2).sum := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨hmlen, fun u hu => (hmprev u hu).le, fun u hu => ?_, by simp, by simp⟩
      simp only [List.take_zero, List.not_mem_nil, iff_false]
      exact (hmprev u hu).ne
    | succ t ih =>
      have ht' : t < len := Nat.lt_of_succ_le ht
      obtain ⟨hl, hle, hiff, hs1, hs2⟩ := ih ht'.le
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (markCutStep ctx) (mark, (0, 0))
      have hts : t < (Segments.slice (cutEnds, cutVerts) kk).length :=
        rowLen_eq_slice_length cutEnds cutVerts kk ▸ ht'
      have hread : Coordinates.read cutVerts (start + t) =
          (Segments.slice (cutEnds, cutVerts) kk)[t]'hts :=
        read_segStart_add_eq_slice cutEnds cutVerts kk t ht'
      set u0 := (Segments.slice (cutEnds, cutVerts) kk)[t]'hts
      have hu0_lt : u0 < I.n + I.m := hbnd u0 (List.getElem_mem hts)
      have htake : (Segments.slice (cutEnds, cutVerts) kk).take (t + 1) =
          (Segments.slice (cutEnds, cutVerts) kk).take t ++ [u0] :=
        List.take_succ_eq_append_getElem hts
      unfold markCutStep
      dsimp only [ctx]
      rw [hread]
      refine ⟨by rw [List.length_set, hl], fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
      · by_cases heq : u0 = u
        · subst heq
          have hlt' : u0 < cur.1.length := by omega
          simp [Coordinates.read, List.getElem?_set_self hlt']
        · rw [Coordinates.read, List.getElem?_set_ne heq]
          exact hle u hu
      · rw [htake, List.mem_append, List.mem_singleton]
        by_cases heq : u0 = u
        · subst heq
          have hlt' : u0 < cur.1.length := by omega
          simp [Coordinates.read, List.getElem?_set_self hlt']
        · rw [Coordinates.read, List.getElem?_set_ne heq]
          have hne' : u ≠ u0 := Ne.symm heq
          simp only [hne', or_false]
          exact hiff u hu
      · rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hs1]
      · rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hs2]
  obtain ⟨hl, hle, hiff, hs1, hs2⟩ := hfold len le_rfl
  have htakeAll : (Segments.slice (cutEnds, cutVerts) kk).take len =
      Segments.slice (cutEnds, cutVerts) kk := by
    dsimp only [len]; rw [rowLen_eq_slice_length, List.take_length]
  rw [htakeAll] at hiff hs1 hs2
  refine ⟨hl, hle, fun u => (hiff u.val u.isLt).trans (hmem u), ?_, ?_⟩
  · rw [hs1]; exact list_sum_map_eq_finset_sum _ C hnodup hbnd hmem _
  · rw [hs2]; exact list_sum_map_eq_finset_sum _ C hnodup hbnd hmem _

private theorem markOnlyStep_spec {I : BlockInstance}
    (cutEnds cutVerts : List ℕ) (kk tag : ℕ)
    (C : Finset (Fin (I.n + I.m)))
    (hbnd : ∀ u ∈ Segments.slice (cutEnds, cutVerts) kk, u < I.n + I.m)
    (hmem : ∀ u : Fin (I.n + I.m), u.val ∈ Segments.slice (cutEnds, cutVerts) kk ↔ u ∈ C)
    (mark : List ℕ) (hmlen : mark.length = I.n + I.m)
    (hmprev : ∀ u < I.n + I.m, Coordinates.read mark u < tag) :
    let start := segStart cutEnds kk
    let len := rowLen cutEnds cutVerts kk
    let out := (List.range len).foldl (markOnlyStep ((start, len, tag), cutVerts)) mark
    out.length = I.n + I.m ∧
    (∀ u < I.n + I.m, Coordinates.read out u ≤ tag) ∧
    (∀ u : Fin (I.n + I.m), Coordinates.read out u.val = tag ↔ u ∈ C) := by
  intro start len
  set ctx : MarkOnlyCtx := ((start, len, tag), cutVerts)
  have hfold : ∀ t ≤ len,
      let out := (List.range t).foldl (markOnlyStep ctx) mark
      let pref := (Segments.slice (cutEnds, cutVerts) kk).take t
      out.length = I.n + I.m ∧
      (∀ u < I.n + I.m, Coordinates.read out u ≤ tag) ∧
      (∀ u < I.n + I.m, Coordinates.read out u = tag ↔ u ∈ pref) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨hmlen, fun u hu => (hmprev u hu).le, fun u hu => ?_⟩
      simp only [List.take_zero, List.not_mem_nil, iff_false]
      exact (hmprev u hu).ne
    | succ t ih =>
      have ht' : t < len := Nat.lt_of_succ_le ht
      obtain ⟨hl, hle, hiff⟩ := ih ht'.le
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (markOnlyStep ctx) mark
      have hts : t < (Segments.slice (cutEnds, cutVerts) kk).length :=
        rowLen_eq_slice_length cutEnds cutVerts kk ▸ ht'
      have hread : Coordinates.read cutVerts (start + t) =
          (Segments.slice (cutEnds, cutVerts) kk)[t]'hts :=
        read_segStart_add_eq_slice cutEnds cutVerts kk t ht'
      set u0 := (Segments.slice (cutEnds, cutVerts) kk)[t]'hts
      have hu0_lt : u0 < I.n + I.m := hbnd u0 (List.getElem_mem hts)
      have htake : (Segments.slice (cutEnds, cutVerts) kk).take (t + 1) =
          (Segments.slice (cutEnds, cutVerts) kk).take t ++ [u0] :=
        List.take_succ_eq_append_getElem hts
      unfold markOnlyStep
      dsimp only [ctx]
      rw [hread]
      refine ⟨by rw [List.length_set, hl], fun u hu => ?_, fun u hu => ?_⟩
      · by_cases heq : u0 = u
        · subst heq
          have hlt' : u0 < cur.length := by omega
          simp [Coordinates.read, List.getElem?_set_self hlt']
        · rw [Coordinates.read, List.getElem?_set_ne heq]
          exact hle u hu
      · rw [htake, List.mem_append, List.mem_singleton]
        by_cases heq : u0 = u
        · subst heq
          have hlt' : u0 < cur.length := by omega
          simp [Coordinates.read, List.getElem?_set_self hlt']
        · rw [Coordinates.read, List.getElem?_set_ne heq]
          have hne' : u ≠ u0 := Ne.symm heq
          simp only [hne', or_false]
          exact hiff u hu
  obtain ⟨hl, hle, hiff⟩ := hfold len le_rfl
  have htakeAll : (Segments.slice (cutEnds, cutVerts) kk).take len =
      Segments.slice (cutEnds, cutVerts) kk := by
    dsimp only [len]; rw [rowLen_eq_slice_length, List.take_length]
  rw [htakeAll] at hiff
  exact ⟨hl, hle, fun u => (hiff u.val u.isLt).trans (hmem u)⟩

/-- Per-vertex crossing count contribution at split-graph vertex `u`. -/
private def vertCrossCount (I : BlockInstance) (C : Finset (Fin (I.n + I.m)))
    (u : Fin (I.n + I.m)) : ℕ :=
  if h : u.val < I.n then
    let v : Fin I.n := ⟨u.val, h⟩
    (∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0) +
    (∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0)
  else
    let e : Fin I.m := ⟨u.val - I.n, by omega⟩
    (if Fin.castAdd I.m (I.G.tail e) ∉ C then 1 else 0) +
    (if Fin.castAdd I.m (I.G.head e) ∉ C then 1 else 0)

/-- Per-vertex crossing weight contribution at split-graph vertex `u`. -/
private def vertCrossWeight (I : BlockInstance) (flows slacks : List ℕ)
    (C : Finset (Fin (I.n + I.m))) (u : Fin (I.n + I.m)) : ℕ :=
  if h : u.val < I.n then
    let v : Fin I.n := ⟨u.val, h⟩
    (∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then Coordinates.read flows e.val else 0) +
    (∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then Coordinates.read slacks e.val else 0)
  else
    let e : Fin I.m := ⟨u.val - I.n, by omega⟩
    (if Fin.castAdd I.m (I.G.tail e) ∉ C then Coordinates.read flows e.val else 0) +
    (if Fin.castAdd I.m (I.G.head e) ∉ C then Coordinates.read slacks e.val else 0)

private theorem sum_vertCross_eq (I : BlockInstance) (flows slacks : List ℕ)
    (C : Finset (Fin (I.n + I.m))) :
    (∑ u ∈ C, vertCrossCount I C u) = cutCrossCount I C ∧
    (∑ u ∈ C, vertCrossWeight I flows slacks C u) = cutWeightNat I flows slacks C := by
  have haux : ∀ (wF wS : Fin I.m → ℕ),
      (∑ u ∈ C,
        if h : u.val < I.n then
          let v : Fin I.n := ⟨u.val, h⟩
          (∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then wF e else 0) +
          (∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then wS e else 0)
        else
          let e : Fin I.m := ⟨u.val - I.n, by omega⟩
          (if Fin.castAdd I.m (I.G.tail e) ∉ C then wF e else 0) +
          (if Fin.castAdd I.m (I.G.head e) ∉ C then wS e else 0)) =
      (∑ e : Fin I.m, if (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then wF e else 0) +
      (∑ e : Fin I.m, if (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then wS e else 0) := by
    intro wF wS
    have hsplit : ∀ (f : Fin (I.n + I.m) → ℕ),
        (∑ u ∈ C, f u) =
        (∑ v : Fin I.n, if Fin.castAdd I.m v ∈ C then f (Fin.castAdd I.m v) else 0) +
        (∑ e : Fin I.m, if Fin.natAdd I.n e ∈ C then f (Fin.natAdd I.n e) else 0) := by
      intro f
      rw [← Finset.sum_filter, ← Finset.sum_filter,
        show ∑ u ∈ C, f u = ∑ u : Fin (I.n + I.m), if u ∈ C then f u else 0 by
          simp [Finset.sum_filter]]
      rw [Fin.sum_univ_add]
      congr 1 <;> simp [Finset.sum_filter]
    rw [hsplit]
    have h1 : ∀ v : Fin I.n, (Fin.castAdd I.m v).val < I.n := fun v => v.isLt
    have h2 : ∀ e : Fin I.m, ¬(Fin.natAdd I.n e).val < I.n := fun e => by
      simp [Fin.natAdd]
    have h1eq : ∀ v : Fin I.n, (⟨(Fin.castAdd I.m v).val, h1 v⟩ : Fin I.n) = v := fun v =>
      Fin.ext rfl
    have h3 : ∀ e : Fin I.m, (⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩ : Fin I.m) = e := by
      intro e; apply Fin.ext; simp [Fin.natAdd]
    simp only [h1, h2, dite_true, dite_false, h1eq]
    have hL : (∑ v : Fin I.n, if Fin.castAdd I.m v ∈ C then
        (∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then wF e else 0) +
        (∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then wS e else 0) else 0) =
        (∑ e : Fin I.m, if Fin.castAdd I.m (I.G.tail e) ∈ C ∧ Fin.natAdd I.n e ∉ C then wF e else 0) +
        (∑ e : Fin I.m, if Fin.castAdd I.m (I.G.head e) ∈ C ∧ Fin.natAdd I.n e ∉ C then wS e else 0) := by
      have hite : ∀ v : Fin I.n, (if Fin.castAdd I.m v ∈ C then
          (∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then wF e else 0) +
          (∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then wS e else 0) else 0) =
          (∑ e : Fin I.m, if Fin.castAdd I.m v ∈ C ∧ I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then wF e else 0) +
          (∑ e : Fin I.m, if Fin.castAdd I.m v ∈ C ∧ I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then wS e else 0) := by
        intro v
        by_cases hv : Fin.castAdd I.m v ∈ C <;> simp [hv]
      simp_rw [hite]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        rw [Finset.sum_eq_single (I.G.tail e)]
        · simp
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _
        rw [Finset.sum_eq_single (I.G.head e)]
        · simp
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
    have hR : (∑ e : Fin I.m, if Fin.natAdd I.n e ∈ C then
        (if Fin.castAdd I.m (I.G.tail ⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩) ∉ C then
          wF ⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩ else 0) +
        (if Fin.castAdd I.m (I.G.head ⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩) ∉ C then
          wS ⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩ else 0) else 0) =
        (∑ e : Fin I.m, if Fin.castAdd I.m (I.G.tail e) ∉ C ∧ Fin.natAdd I.n e ∈ C then wF e else 0) +
        (∑ e : Fin I.m, if Fin.castAdd I.m (I.G.head e) ∉ C ∧ Fin.natAdd I.n e ∈ C then wS e else 0) := by
      simp_rw [h3]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      by_cases h1 : Fin.castAdd I.m (I.G.tail e) ∈ C <;>
        by_cases h2 : Fin.castAdd I.m (I.G.head e) ∈ C <;>
        by_cases h3 : Fin.natAdd I.n e ∈ C <;> simp [h1, h2, h3]
    rw [hL, hR]
    have hcomb : ∀ (P Q : Fin I.m → Prop) [DecidablePred P] [DecidablePred Q] (w : Fin I.m → ℕ),
        (∑ e : Fin I.m, if P e ∧ ¬Q e then w e else 0) +
        (∑ e : Fin I.m, if ¬P e ∧ Q e then w e else 0) =
        ∑ e : Fin I.m, if P e ≠ Q e then w e else 0 := by
      intro P Q _ _ w
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
    have h1' := hcomb (fun e => Fin.castAdd I.m (I.G.tail e) ∈ C)
      (fun e => Fin.natAdd I.n e ∈ C) wF
    have h2' := hcomb (fun e => Fin.castAdd I.m (I.G.head e) ∈ C)
      (fun e => Fin.natAdd I.n e ∈ C) wS
    omega
  constructor
  · have h := haux (fun _ => 1) (fun _ => 1)
    unfold vertCrossCount cutCrossCount
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact h
  · exact haux (fun e => Coordinates.read flows e.val) (fun e => Coordinates.read slacks e.val)

private theorem vertCountStep_spec {I : BlockInstance}
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks mark : List ℕ)
    (tag : ℕ) (C : Finset (Fin (I.n + I.m)))
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hmark : ∀ v : Fin (I.n + I.m), Coordinates.read mark v.val = tag ↔ v ∈ C)
    (u : Fin (I.n + I.m)) (st : ℕ × ℕ) :
    let ctx : VertCountCtx := ((I.n, u.val, tag), edges, (incEnds, incFlat), (flows, slacks), mark)
    (List.range (vertScanLen ctx)).foldl (vertCountStep ctx) st =
      (st.1 + vertCrossCount I C u, st.2 + vertCrossWeight I flows slacks C u) := by
  intro ctx
  have hed : ∀ e : Fin I.m, Coordinates.read edges e.val =
      ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) := by
    intro e; rw [hedges]; simp [Coordinates.read, List.getElem?_ofFn, e.isLt]
  by_cases hu : u.val < I.n
  · set v : Fin I.n := ⟨u.val, hu⟩
    obtain ⟨hnodup, hbnd, hmem⟩ := hinc v
    have hlen : vertScanLen ctx = rowLen incEnds incFlat v.val := by
      simp [vertScanLen, ctx, hu, v]
    rw [hlen]
    have hfold : ∀ t ≤ rowLen incEnds incFlat v.val,
        let out := (List.range t).foldl (vertCountStep ctx) st
        let pref := (Segments.slice (incEnds, incFlat) v.val).take t
        out.1 = st.1 + (pref.map fun e =>
          (if (Coordinates.read edges e).1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then 1 else 0) +
          (if (Coordinates.read edges e).2.1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then 1 else 0)).sum ∧
        out.2 = st.2 + (pref.map fun e =>
          (if (Coordinates.read edges e).1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then
            Coordinates.read flows e else 0) +
          (if (Coordinates.read edges e).2.1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then
            Coordinates.read slacks e else 0)).sum := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have ht' : t < rowLen incEnds incFlat v.val := Nat.lt_of_succ_le ht
        obtain ⟨h1, h2⟩ := ih ht'.le
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hts : t < (Segments.slice (incEnds, incFlat) v.val).length :=
          rowLen_eq_slice_length incEnds incFlat v.val ▸ ht'
        have hread : Coordinates.read incFlat (segStart incEnds v.val + t) =
            (Segments.slice (incEnds, incFlat) v.val)[t]'hts :=
          read_segStart_add_eq_slice incEnds incFlat v.val t ht'
        have htake : (Segments.slice (incEnds, incFlat) v.val).take (t + 1) =
            (Segments.slice (incEnds, incFlat) v.val).take t ++
              [(Segments.slice (incEnds, incFlat) v.val)[t]'hts] :=
          List.take_succ_eq_append_getElem hts
        set cur := (List.range t).foldl (vertCountStep ctx) st
        have h1' : cur.1 = st.1 + (((Segments.slice (incEnds, incFlat) v.val).take t).map fun e =>
            (if (Coordinates.read edges e).1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then 1 else 0) +
            (if (Coordinates.read edges e).2.1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then 1 else 0)).sum := h1
        have h2' : cur.2 = st.2 + (((Segments.slice (incEnds, incFlat) v.val).take t).map fun e =>
            (if (Coordinates.read edges e).1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then
              Coordinates.read flows e else 0) +
            (if (Coordinates.read edges e).2.1 = v.val ∧ Coordinates.read mark (I.n + e) ≠ tag then
              Coordinates.read slacks e else 0)).sum := h2
        unfold vertCountStep
        dsimp only [ctx]
        rw [if_pos hu]
        have hread' : Coordinates.read incFlat (segStart incEnds u.val + t) =
            (Segments.slice (incEnds, incFlat) v.val)[t]'hts := hread
        rw [hread', htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, h1', h2']
        change _ ∧ _
        dsimp only [v]
        constructor <;> omega
    obtain ⟨h1, h2⟩ := hfold (rowLen incEnds incFlat v.val) le_rfl
    have htakeAll : (Segments.slice (incEnds, incFlat) v.val).take (rowLen incEnds incFlat v.val) =
        Segments.slice (incEnds, incFlat) v.val := by
      rw [rowLen_eq_slice_length, List.take_length]
    rw [htakeAll] at h1 h2
    set S := univ.filter fun e : Fin I.m => I.G.tail e = v ∨ I.G.head e = v
    have hmemS : ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔ e ∈ S := fun e => by
      simpa [S] using hmem e
    have hmarkE : ∀ e : Fin I.m, Coordinates.read mark (I.n + e.val) ≠ tag ↔ Fin.natAdd I.n e ∉ C :=
      fun e => not_congr (hmark (Fin.natAdd I.n e))
    apply Prod.ext
    · rw [h1, list_sum_map_eq_finset_sum _ S hnodup hbnd hmemS]
      unfold vertCrossCount; rw [dif_pos hu]; dsimp only
      rw [Finset.sum_add_distrib]
      congr 1
      have hL : (∑ e ∈ S, if (Coordinates.read edges e.val).1 = v.val ∧
          Coordinates.read mark (I.n + e.val) ≠ tag then 1 else 0) =
          ∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro e _
          rw [hed e]; simp [Fin.ext_iff, hmarkE e]
        · intro e _ hnot
          simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
          simp [hnot.1]
      have hR : (∑ e ∈ S, if (Coordinates.read edges e.val).2.1 = v.val ∧
          Coordinates.read mark (I.n + e.val) ≠ tag then 1 else 0) =
          ∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro e _
          rw [hed e]; simp [Fin.ext_iff, hmarkE e]
        · intro e _ hnot
          simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
          simp [hnot.2]
      rw [hL, hR]
    · rw [h2, list_sum_map_eq_finset_sum _ S hnodup hbnd hmemS]
      unfold vertCrossWeight; rw [dif_pos hu]; dsimp only
      rw [Finset.sum_add_distrib]
      congr 1
      have hL : (∑ e ∈ S, if (Coordinates.read edges e.val).1 = v.val ∧
          Coordinates.read mark (I.n + e.val) ≠ tag then Coordinates.read flows e.val else 0) =
          ∑ e : Fin I.m, if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then
            Coordinates.read flows e.val else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro e _
          rw [hed e]; simp [Fin.ext_iff, hmarkE e]
        · intro e _ hnot
          simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
          simp [hnot.1]
      have hR : (∑ e ∈ S, if (Coordinates.read edges e.val).2.1 = v.val ∧
          Coordinates.read mark (I.n + e.val) ≠ tag then Coordinates.read slacks e.val else 0) =
          ∑ e : Fin I.m, if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then
            Coordinates.read slacks e.val else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro e _
          rw [hed e]; simp [Fin.ext_iff, hmarkE e]
        · intro e _ hnot
          simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
          simp [hnot.2]
      rw [hL, hR]
  · have hlen : vertScanLen ctx = 1 := by simp [vertScanLen, ctx, hu]
    rw [hlen]
    simp only [List.range_one, List.foldl_cons, List.foldl_nil]
    unfold vertCountStep vertCrossCount vertCrossWeight
    dsimp only [ctx]
    rw [if_neg hu, dif_neg hu, dif_neg hu]
    set e : Fin I.m := ⟨u.val - I.n, by omega⟩
    have hed' := hed e
    have hmt : Coordinates.read mark (I.G.tail e).val ≠ tag ↔ Fin.castAdd I.m (I.G.tail e) ∉ C :=
      not_congr (hmark (Fin.castAdd I.m (I.G.tail e)))
    have hmh : Coordinates.read mark (I.G.head e).val ≠ tag ↔ Fin.castAdd I.m (I.G.head e) ∉ C :=
      not_congr (hmark (Fin.castAdd I.m (I.G.head e)))
    rw [show Coordinates.read edges (u.val - I.n) =
      ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) from hed']
    simp only [hmt, hmh]
    apply Prod.ext <;> omega

private theorem scan1_spec {I : BlockInstance}
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks cutEnds cutVerts mark : List ℕ)
    (kk tag : ℕ) (C : Finset (Fin (I.n + I.m)))
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hnodup : (Segments.slice (cutEnds, cutVerts) kk).Nodup)
    (hbnd : ∀ u ∈ Segments.slice (cutEnds, cutVerts) kk, u < I.n + I.m)
    (hmem : ∀ u : Fin (I.n + I.m), u.val ∈ Segments.slice (cutEnds, cutVerts) kk ↔ u ∈ C)
    (hmark : ∀ v : Fin (I.n + I.m), Coordinates.read mark v.val = tag ↔ v ∈ C) :
    let start := segStart cutEnds kk
    let len := rowLen cutEnds cutVerts kk
    let sIn : Scan1State := (len, (start, tag, 0, 0),
      (I.n, edges, (incEnds, incFlat), (flows, slacks), cutVerts, mark))
    let sOut := Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step sIn
    sOut.2.1.2.2.1 = cutCrossCount I C ∧
    sOut.2.1.2.2.2 = cutWeightNat I flows slacks C ∧
    sOut.2.2 = sIn.2.2 := by
  intro start len sIn
  set ro : Scan1RO := (I.n, edges, (incEnds, incFlat), (flows, slacks), cutVerts, mark)
  have haux : ∀ k (t deg W : ℕ), t + k ≤ len →
      let out := Countdown.run (fun _ => 0) scan1Step k (k, (start + t, tag, deg, W), ro)
      let seg := ((Segments.slice (cutEnds, cutVerts) kk).drop t).take k
      out.2.1.2.2.1 = deg + (seg.map fun u =>
        if h : u < I.n + I.m then vertCrossCount I C ⟨u, h⟩ else 0).sum ∧
      out.2.1.2.2.2 = W + (seg.map fun u =>
        if h : u < I.n + I.m then vertCrossWeight I flows slacks C ⟨u, h⟩ else 0).sum ∧
      out.2.2 = ro := by
    intro k
    induction k with
    | zero => intro t deg W _; simp [Countdown.run]
    | succ k ih =>
      intro t deg W htk
      simp only [Countdown.run, ↓reduceIte]
      have ht_lt : t < len := by omega
      have hts : t < (Segments.slice (cutEnds, cutVerts) kk).length :=
        rowLen_eq_slice_length cutEnds cutVerts kk ▸ ht_lt
      have hread : Coordinates.read cutVerts (start + t) =
          (Segments.slice (cutEnds, cutVerts) kk)[t]'hts :=
        read_segStart_add_eq_slice cutEnds cutVerts kk t ht_lt
      set u0 := (Segments.slice (cutEnds, cutVerts) kk)[t]'hts
      have hu0_lt : u0 < I.n + I.m := hbnd u0 (List.getElem_mem hts)
      have hvc := vertCountStep_spec edges incEnds incFlat flows slacks mark tag C
        hedges hinc hmark ⟨u0, hu0_lt⟩ (deg, W)
      have hstep : scan1Step (k + 1, (start + t, tag, deg, W), ro) =
          (k, (start + (t + 1), tag,
            deg + vertCrossCount I C ⟨u0, hu0_lt⟩,
            W + vertCrossWeight I flows slacks C ⟨u0, hu0_lt⟩), ro) := by
        unfold scan1Step
        dsimp only [ro]
        rw [hread]
        dsimp only at hvc
        rw [hvc]
        simp only [Nat.add_sub_cancel, Nat.add_assoc]
      rw [hstep]
      obtain ⟨h1, h2, h3⟩ := ih (t + 1) (deg + vertCrossCount I C ⟨u0, hu0_lt⟩)
        (W + vertCrossWeight I flows slacks C ⟨u0, hu0_lt⟩) (by omega)
      have hseg : ((Segments.slice (cutEnds, cutVerts) kk).drop t).take (k + 1) =
          u0 :: ((Segments.slice (cutEnds, cutVerts) kk).drop (t + 1)).take k := by
        rw [List.drop_eq_getElem_cons hts, List.take_succ_cons]
      rw [hseg, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, dif_pos hu0_lt,
        dif_pos hu0_lt]
      exact ⟨by omega, by omega, h3⟩
  have h0 := haux len 0 0 0 (by omega)
  simp only [Nat.add_zero, Nat.zero_add, List.drop_zero] at h0
  have htakeL : (Segments.slice (cutEnds, cutVerts) kk).take len =
      Segments.slice (cutEnds, cutVerts) kk := by
    dsimp only [len]; rw [rowLen_eq_slice_length, List.take_length]
  rw [htakeL] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  have hsum := sum_vertCross_eq I flows slacks C
  have hconv1 : ((Segments.slice (cutEnds, cutVerts) kk).map fun u =>
      if h : u < I.n + I.m then vertCrossCount I C ⟨u, h⟩ else 0).sum =
      ∑ u ∈ C, vertCrossCount I C u := by
    rw [list_sum_map_eq_finset_sum _ C hnodup hbnd hmem]
    apply Finset.sum_congr rfl; intro u _; rw [dif_pos u.isLt]
  have hconv2 : ((Segments.slice (cutEnds, cutVerts) kk).map fun u =>
      if h : u < I.n + I.m then vertCrossWeight I flows slacks C ⟨u, h⟩ else 0).sum =
      ∑ u ∈ C, vertCrossWeight I flows slacks C u := by
    rw [list_sum_map_eq_finset_sum _ C hnodup hbnd hmem]
    apply Finset.sum_congr rfl; intro u _; rw [dif_pos u.isLt]
  exact ⟨h1.trans (hconv1.trans hsum.1), h2.trans (hconv2.trans hsum.2), h3⟩

/-- Full Pass 1 specification: `cutDeg`, `cutW`, `cutG`. -/
theorem pass1_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S nG hN hD : ℕ)
    (hD_pos : 0 < D) (hS_pos : 0 < S) (hhD_pos : 0 < hD) (hhN_pos : 0 < hN)
    (hh : c.params.h = (hN : ℝ) / hD)
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks cutEnds cutVerts : List ℕ)
    (splitRes : List Parts)
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hcutsLen : cutEnds.length = c.cuts.length)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice (cutEnds, cutVerts) kk.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) kk.val ↔ v ∈ c.cuts.get kk)
    (hsr : splitRes.length = I.n + I.m ∧
      (∀ v : Fin I.n,
        ((Coordinates.read splitRes v.val).1 : ℝ) - ((Coordinates.read splitRes v.val).2 : ℝ) =
          (S : ℝ) * (D : ℝ) *
            ((I.A c.t.X (.inl v) - I.rhs (.inl v)) -
              ∑ e : Fin I.m with I.G.head e = v,
                (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) ∧
      ∀ e : Fin I.m,
        ((Coordinates.read splitRes (I.n + e.val)).1 : ℝ) -
            ((Coordinates.read splitRes (I.n + e.val)).2 : ℝ) =
          (S : ℝ) * (D : ℝ) * (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h) :
    let L := c.cuts.length
    let ro1 : CutRO1 := ((I.n, I.m, D, nG, hN, hD), edges, (incEnds, incFlat),
      (flows, slacks), (cutEnds, cutVerts), splitRes)
    let p1In : Pass1State :=
      (L, (0, zeroNatList (I.n + I.m), zeroNatList L, zeroNatList L, zeroPartsList L), ro1)
    let p1Out := Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step p1In
    p1Out.2.1.2.2.1.length = L ∧
    p1Out.2.1.2.2.2.1.length = L ∧
    p1Out.2.1.2.2.2.2.length = L ∧
    (∀ kk : Fin L, Coordinates.read p1Out.2.1.2.2.1 kk.val = cutCrossCount I (c.cuts.get kk)) ∧
    (∀ kk : Fin L, Coordinates.read p1Out.2.1.2.2.2.1 kk.val =
      cutWeightNat I flows slacks (c.cuts.get kk)) ∧
    (∀ kk : Fin L, Coordinates.read p1Out.2.1.2.2.2.2 kk.val =
      truncateReal nG (c.saddle.g (priceIx c (.inl kk)))) := by
  intro L ro1 p1In
  have haux : ∀ k (kk0 : ℕ) (mark cutDeg cutW : List ℕ) (cutG : List Parts),
      kk0 + k = L →
      mark.length = I.n + I.m →
      (∀ u < I.n + I.m, Coordinates.read mark u ≤ kk0) →
      cutDeg.length = L → cutW.length = L → cutG.length = L →
      (∀ kk : Fin L, kk.val < kk0 →
        Coordinates.read cutDeg kk.val = cutCrossCount I (c.cuts.get kk) ∧
        Coordinates.read cutW kk.val = cutWeightNat I flows slacks (c.cuts.get kk) ∧
        Coordinates.read cutG kk.val = truncateReal nG (c.saddle.g (priceIx c (.inl kk)))) →
      let out := Countdown.run (fun _ => 0) pass1Step k (k, (kk0, mark, cutDeg, cutW, cutG), ro1)
      out.2.1.2.2.1.length = L ∧
      out.2.1.2.2.2.1.length = L ∧
      out.2.1.2.2.2.2.length = L ∧
      (∀ kk : Fin L,
        Coordinates.read out.2.1.2.2.1 kk.val = cutCrossCount I (c.cuts.get kk) ∧
        Coordinates.read out.2.1.2.2.2.1 kk.val = cutWeightNat I flows slacks (c.cuts.get kk) ∧
        Coordinates.read out.2.1.2.2.2.2 kk.val =
          truncateReal nG (c.saddle.g (priceIx c (.inl kk)))) := by
    intro k
    induction k with
    | zero =>
      intro kk0 mark cutDeg cutW cutG hkk0 _ _ hdl hWl hGl hprev
      refine ⟨hdl, hWl, hGl, fun kk => hprev kk (by omega)⟩
    | succ k ih =>
      intro kk0 mark cutDeg cutW cutG hkk0 hml hmbnd hdl hWl hGl hprev
      simp only [Countdown.run, ↓reduceIte]
      have hkkLt : kk0 < L := by omega
      obtain ⟨hnodup, hbnd, hmem⟩ := hcuts ⟨kk0, hkkLt⟩
      have hmprev : ∀ u < I.n + I.m, Coordinates.read mark u < kk0 + 1 := fun u hu =>
        Nat.lt_succ_of_le (hmbnd u hu)
      obtain ⟨hm1l, hm1le, hm1iff, hsr1, hsr2⟩ :=
        markCutStep_spec cutEnds cutVerts splitRes kk0 (kk0 + 1) (c.cuts.get ⟨kk0, hkkLt⟩)
          hnodup hbnd hmem mark hml hmprev
      set mOut := (List.range (rowLen cutEnds cutVerts kk0)).foldl
        (markCutStep ((segStart cutEnds kk0, rowLen cutEnds cutVerts kk0, kk0 + 1),
          cutVerts, splitRes)) (mark, (0, 0))
      obtain ⟨hdeg0, hW0, hro0⟩ :=
        scan1_spec edges incEnds incFlat flows slacks cutEnds cutVerts mOut.1 kk0 (kk0 + 1)
          (c.cuts.get ⟨kk0, hkkLt⟩) hedges hinc hnodup hbnd hmem hm1iff
      have hg0 : truncSigned nG (mOut.2.1 * hD, mOut.2.2 * hD)
          (D * cutWeightNat I flows slacks (c.cuts.get ⟨kk0, hkkLt⟩) * hN) =
          truncateReal nG (c.saddle.g (priceIx c (.inl ⟨kk0, hkkLt⟩))) := by
        have hgEq := g_cut_eq c D S hN hD hD_pos hS_pos hhD_pos flows slacks splitRes
          hflow hslack hh hg hsr.2.1 hsr.2.2 ⟨kk0, hkkLt⟩
        dsimp only at hgEq
        rw [← hsr1, ← hsr2] at hgEq
        set W := cutWeightNat I flows slacks (c.cuts.get ⟨kk0, hkkLt⟩)
        by_cases hWzero : W = 0
        · rw [hWzero] at hgEq ⊢
          simp [hgEq, truncSigned, truncateReal]
        · rw [hgEq, truncSigned_eq]
          rfl
      unfold pass1Step
      dsimp only [ro1]
      have hmkEq : (Countdown.output (fun z : Scan1State => z.1) (fun _ => 0) scan1Step
          (rowLen cutEnds cutVerts kk0, (segStart cutEnds kk0, kk0 + 1, 0, 0),
            (I.n, edges, (incEnds, incFlat), (flows, slacks), cutVerts, mOut.1))).2.2.2.2.2.2.2 =
          mOut.1 := congrArg (fun z => z.2.2.2.2.2) hro0
      rw [hmkEq, hdeg0, hW0, hg0]
      apply ih (kk0 + 1) mOut.1 _ _ _ (by omega) hm1l hm1le
        (by simp [hdl]) (by simp [hWl]) (by simp [hGl])
      intro kk hkk
      by_cases heq : kk.val = kk0
      · have hkk' : kk = ⟨kk0, hkkLt⟩ := Fin.ext heq
        subst hkk'
        refine ⟨?_, ?_, ?_⟩
        · simp [Coordinates.read, List.getElem?_set_self (by omega : kk0 < cutDeg.length)]
        · simp [Coordinates.read, List.getElem?_set_self (by omega : kk0 < cutW.length)]
        · simp [Coordinates.read, List.getElem?_set_self (by omega : kk0 < cutG.length)]
      · have hne : kk0 ≠ kk.val := Ne.symm heq
        have hlt : kk.val < kk0 := by omega
        obtain ⟨hp1, hp2, hp3⟩ := hprev kk hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [Coordinates.read, List.getElem?_set_ne hne]; exact hp1
        · rw [Coordinates.read, List.getElem?_set_ne hne]; exact hp2
        · rw [Coordinates.read, List.getElem?_set_ne hne]; exact hp3
  have h0 := haux L 0 (zeroNatList (I.n + I.m)) (zeroNatList L) (zeroNatList L) (zeroPartsList L)
    (Nat.zero_add L) (by simp [zeroNatList])
    (fun u _ => by simp [Coordinates.read, zeroNatList])
    (by simp [zeroNatList]) (by simp [zeroNatList]) (by simp [zeroPartsList])
    (fun kk h => absurd h (Nat.not_lt_zero _))
  obtain ⟨h1, h2, h3, h4⟩ := h0
  exact ⟨h1, h2, h3, fun kk => (h4 kk).1, fun kk => (h4 kk).2.1, fun kk => (h4 kk).2.2⟩

/-! ## Step 3: Cut Pass 2 correctness (`cutRaw` and its per-cut slices) -/

/-- Exact value written by Pass 2 for a crossing half-edge at coordinate `a < 2*m` of cut `kk`. -/
def cutEntryVal {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (kk : Fin c.cuts.length) (a : ℕ) : Parts :=
  if h : a < I.m then
    truncateReal nG (c.saddle.M (coordIx c (.inl ⟨a, h⟩)) (priceIx c (.inl kk)))
  else if h2 : a < 2 * I.m then
    truncateReal nG (c.saddle.M (coordIx c (.inr (.inl ⟨a - I.m, by omega⟩))) (priceIx c (.inl kk)))
  else (0, 0)

/-- Nonzero predicate for coordinate `a < 2*m` in cut column `kk`. -/
def cutEntryNz {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (kk : Fin c.cuts.length) (a : ℕ) : Prop :=
  if h : a < I.m then
    c.saddle.M (coordIx c (.inl ⟨a, h⟩)) (priceIx c (.inl kk)) ≠ 0
  else if h2 : a < 2 * I.m then
    c.saddle.M (coordIx c (.inr (.inl ⟨a - I.m, by omega⟩))) (priceIx c (.inl kk)) ≠ 0
  else False

/-- The half-edges written by `vertFillStep` for vertex `u ∈ C`, as a list of `Bucket.Tagged`. -/
private def vertEmitList {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (incEnds incFlat : List ℕ) (kk : Fin c.cuts.length)
    (u : Fin (I.n + I.m)) : List Bucket.Tagged :=
  let C := c.cuts.get kk
  if hu : u.val < I.n then
    (Segments.slice (incEnds, incFlat) u.val).flatMap fun e =>
      (if h : e < I.m then
        (if I.G.tail ⟨e, h⟩ = ⟨u.val, hu⟩ ∧ Fin.natAdd I.n ⟨e, h⟩ ∉ C then
          [(e, (kk.val, cutEntryVal c nG kk e))] else []) ++
        (if I.G.head ⟨e, h⟩ = ⟨u.val, hu⟩ ∧ Fin.natAdd I.n ⟨e, h⟩ ∉ C then
          [(I.m + e, (kk.val, cutEntryVal c nG kk (I.m + e)))] else [])
      else [])
  else
    let e : Fin I.m := ⟨u.val - I.n, by omega⟩
    (if Fin.castAdd I.m (I.G.tail e) ∉ C then
      [(e.val, (kk.val, cutEntryVal c nG kk e.val))] else []) ++
    (if Fin.castAdd I.m (I.G.head e) ∉ C then
      [(I.m + e.val, (kk.val, cutEntryVal c nG kk (I.m + e.val)))] else [])

private theorem vertEmitList_length {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (incEnds incFlat : List ℕ)
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (kk : Fin c.cuts.length) (u : Fin (I.n + I.m)) :
    (vertEmitList c nG incEnds incFlat kk u).length = vertCrossCount I (c.cuts.get kk) u := by
  unfold vertEmitList vertCrossCount
  set C := c.cuts.get kk
  by_cases hu : u.val < I.n
  · rw [dif_pos hu, dif_pos hu]
    set v : Fin I.n := ⟨u.val, hu⟩
    obtain ⟨hnodup, hbnd, hmem⟩ := hinc v
    rw [List.length_flatMap]
    set S := univ.filter fun e : Fin I.m => I.G.tail e = v ∨ I.G.head e = v
    have hmemS : ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔ e ∈ S :=
      fun e => by simpa [S] using hmem e
    rw [list_sum_map_eq_finset_sum _ S hnodup hbnd hmemS]
    dsimp only
    have hpt : ∀ e ∈ S,
        (if h : e.val < I.m then
          (if I.G.tail ⟨e.val, h⟩ = v ∧ Fin.natAdd I.n ⟨e.val, h⟩ ∉ C then
            [(e.val, (kk.val, cutEntryVal c nG kk e.val))] else []) ++
          (if I.G.head ⟨e.val, h⟩ = v ∧ Fin.natAdd I.n ⟨e.val, h⟩ ∉ C then
            [(I.m + e.val, (kk.val, cutEntryVal c nG kk (I.m + e.val)))] else [])
        else []).length =
        (if I.G.tail e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0) +
        (if I.G.head e = v ∧ Fin.natAdd I.n e ∉ C then 1 else 0) := by
      intro e _
      rw [dif_pos e.isLt, List.length_append]
      congr 1 <;> (split_ifs <;> simp)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro e _ hnot
      simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
      simp [hnot.1]
    · rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro e _ hnot
      simp only [S, mem_filter, mem_univ, true_and, not_or] at hnot
      simp [hnot.2]
  · rw [dif_neg hu, dif_neg hu, List.length_append]
    congr 1 <;> (split_ifs <;> simp)

private theorem write_tagged_eq (raw : List ℕ) (ptr : ℕ) (t : Bucket.Tagged)
    (hptr : 4 * ptr + 3 < raw.length) :
    let raw' := (((raw.set (4 * ptr) t.1).set (4 * ptr + 1) t.2.1).set (4 * ptr + 2) t.2.2.1).set
      (4 * ptr + 3) t.2.2.2
    raw'.length = raw.length ∧
    (∀ k, k < 4 * ptr ∨ 4 * ptr + 4 ≤ k → Coordinates.read raw' k = Coordinates.read raw k) ∧
    (Coordinates.read raw' (4 * ptr),
      (Coordinates.read raw' (4 * ptr + 1),
        (Coordinates.read raw' (4 * ptr + 2), Coordinates.read raw' (4 * ptr + 3)))) = t := by
  dsimp only
  refine ⟨by simp, fun k hk => ?_, ?_⟩
  · have h0 : 4 * ptr ≠ k := by omega
    have h1 : 4 * ptr + 1 ≠ k := by omega
    have h2 : 4 * ptr + 2 ≠ k := by omega
    have h3 : 4 * ptr + 3 ≠ k := by omega
    simp [Coordinates.read, List.getElem?_set_ne h3, List.getElem?_set_ne h2,
      List.getElem?_set_ne h1, List.getElem?_set_ne h0]
  · have hl0 : 4 * ptr < raw.length := by omega
    have hl1 : 4 * ptr + 1 < raw.length := by omega
    have hl2 : 4 * ptr + 2 < raw.length := by omega
    have hl3 : 4 * ptr + 3 < raw.length := by omega
    have h01 : 4 * ptr + 1 ≠ 4 * ptr := by omega
    have h02 : 4 * ptr + 2 ≠ 4 * ptr := by omega
    have h03 : 4 * ptr + 3 ≠ 4 * ptr := by omega
    have h12 : 4 * ptr + 2 ≠ 4 * ptr + 1 := by omega
    have h13 : 4 * ptr + 3 ≠ 4 * ptr + 1 := by omega
    have h23 : 4 * ptr + 3 ≠ 4 * ptr + 2 := by omega
    have hl1' : 4 * ptr + 1 < (raw.set (4 * ptr) t.1).length := by simp; omega
    have hl2' : 4 * ptr + 2 < ((raw.set (4 * ptr) t.1).set (4 * ptr + 1) t.2.1).length := by
      simp; omega
    have hl3' : 4 * ptr + 3 <
        (((raw.set (4 * ptr) t.1).set (4 * ptr + 1) t.2.1).set (4 * ptr + 2) t.2.2.1).length := by
      simp; omega
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Coordinates.read, List.getElem?_set_ne h03, List.getElem?_set_ne h02,
        List.getElem?_set_ne h01, List.getElem?_set_self hl0]
    · dsimp only
      simp [Coordinates.read, List.getElem?_set_ne h13, List.getElem?_set_ne h12,
        List.getElem?_set_self hl1']
    · dsimp only
      simp [Coordinates.read, List.getElem?_set_ne h23,
        List.getElem?_set_self hl2']
    · dsimp only
      simp [Coordinates.read, List.getElem?_set_self hl3']

private theorem vertFillStep_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks mark raw : List ℕ)
    (kk : Fin c.cuts.length) (u : Fin (I.n + I.m)) (ptr0 : ℕ)
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hmark : ∀ v : Fin (I.n + I.m), Coordinates.read mark v.val = kk.val + 1 ↔ v ∈ c.cuts.get kk)
    (huC : u ∈ c.cuts.get kk)
    (hcap : 4 * (ptr0 + (vertEmitList c nG incEnds incFlat kk u).length) ≤ raw.length) :
    let W := cutWeightNat I flows slacks (c.cuts.get kk)
    let ctx : VertFillCtx := ((I.n, I.m, nG, u.val, kk.val, W), edges, (incEnds, incFlat),
      (flows, slacks), mark)
    let out := (List.range (vertFillLen ctx)).foldl (vertFillStep ctx) (ptr0, raw)
    let em := vertEmitList c nG incEnds incFlat kk u
    out.1 = ptr0 + em.length ∧
    out.2.length = raw.length ∧
    (∀ k, k < 4 * ptr0 ∨ 4 * (ptr0 + em.length) ≤ k →
      Coordinates.read out.2 k = Coordinates.read raw k) ∧
    (∀ r (hr : r < em.length),
      (Coordinates.read out.2 (4 * (ptr0 + r)),
        (Coordinates.read out.2 (4 * (ptr0 + r) + 1),
          (Coordinates.read out.2 (4 * (ptr0 + r) + 2),
            Coordinates.read out.2 (4 * (ptr0 + r) + 3)))) = em[r]'hr) := by
  intro W ctx
  set C := c.cuts.get kk
  have hed : ∀ e : Fin I.m, Coordinates.read edges e.val =
      ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) := by
    intro e; rw [hedges]; simp [Coordinates.read, List.getElem?_ofFn, e.isLt]
  have hMf := M_cut_formulas c S hS_pos flows slacks hflow hslack hM kk
  have hW_pos_of_flow : ∀ e : Fin I.m, (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) →
      0 < W := by
    intro e hne
    have hfpos : 0 < Coordinates.read flows e.val := by
      have hx := c.trimmedInv.pos (.inl e)
      rw [hflow e] at hx
      have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
      have hfp : (0 : ℝ) < (flows.getD e.val 0 : ℝ) := (div_pos_iff_of_pos_right hSr).mp hx
      exact_mod_cast hfp
    have hle : Coordinates.read flows e.val ≤ W := by
      refine le_trans ?_ (Nat.le_add_right _ _)
      have h1 : (if (Fin.castAdd I.m (I.G.tail e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then
          Coordinates.read flows e.val else 0) ≤
          ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.tail e') ∈ C) ≠ (Fin.natAdd I.n e' ∈ C) then
            Coordinates.read flows e'.val else 0 :=
        Finset.single_le_sum (f := fun e' : Fin I.m =>
          if (Fin.castAdd I.m (I.G.tail e') ∈ C) ≠ (Fin.natAdd I.n e' ∈ C) then
            Coordinates.read flows e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
      rw [if_pos hne] at h1
      exact h1
    omega
  have hW_pos_of_slack : ∀ e : Fin I.m, (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) →
      0 < W := by
    intro e hne
    have hspos : 0 < Coordinates.read slacks e.val := by
      have hx := c.trimmedInv.pos (.inr (.inl e))
      rw [hslack e] at hx
      have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
      have hsp : (0 : ℝ) < (slacks.getD e.val 0 : ℝ) := (div_pos_iff_of_pos_right hSr).mp hx
      exact_mod_cast hsp
    have hle : Coordinates.read slacks e.val ≤ W := by
      refine le_trans ?_ (Nat.le_add_left _ _)
      have h1 : (if (Fin.castAdd I.m (I.G.head e) ∈ C) ≠ (Fin.natAdd I.n e ∈ C) then
          Coordinates.read slacks e.val else 0) ≤
          ∑ e' : Fin I.m, if (Fin.castAdd I.m (I.G.head e') ∈ C) ≠ (Fin.natAdd I.n e' ∈ C) then
            Coordinates.read slacks e'.val else 0 :=
        Finset.single_le_sum (f := fun e' : Fin I.m =>
          if (Fin.castAdd I.m (I.G.head e') ∈ C) ≠ (Fin.natAdd I.n e' ∈ C) then
            Coordinates.read slacks e'.val else 0) (fun _ _ => Nat.zero_le _) (mem_univ e)
      rw [if_pos hne] at h1
      exact h1
    omega
  have hval_flow_neg : ∀ e : Fin I.m, Fin.castAdd I.m (I.G.tail e) ∈ C → Fin.natAdd I.n e ∉ C →
      truncSigned nG (0, Coordinates.read flows e.val) W = cutEntryVal c nG kk e.val := by
    intro e h1 h2
    unfold cutEntryVal
    rw [dif_pos e.isLt, hMf.1 e, if_pos ⟨h1, h2⟩, truncSigned_eq nG _ _]
    congr 1; simp [FixedGrid.raw, neg_div, W, C]
  have hval_flow_pos : ∀ e : Fin I.m, Fin.castAdd I.m (I.G.tail e) ∉ C → Fin.natAdd I.n e ∈ C →
      truncSigned nG (Coordinates.read flows e.val, 0) W = cutEntryVal c nG kk e.val := by
    intro e h1 h2
    unfold cutEntryVal
    rw [dif_pos e.isLt, hMf.1 e, if_neg (fun h => h1 h.1), if_pos ⟨h1, h2⟩, truncSigned_eq nG _ _]
    congr 1; simp [FixedGrid.raw, W]
  have hval_slack_neg : ∀ e : Fin I.m, Fin.castAdd I.m (I.G.head e) ∈ C → Fin.natAdd I.n e ∉ C →
      truncSigned nG (0, Coordinates.read slacks e.val) W = cutEntryVal c nG kk (I.m + e.val) := by
    intro e h1 h2
    unfold cutEntryVal
    rw [dif_neg (by omega), dif_pos (by omega)]
    have heq : (⟨I.m + e.val - I.m, by omega⟩ : Fin I.m) = e := Fin.ext (by simp)
    rw [heq, hMf.2.1 e, if_pos ⟨h1, h2⟩, truncSigned_eq nG _ _]
    congr 1; simp [FixedGrid.raw, neg_div, W, C]
  have hval_slack_pos : ∀ e : Fin I.m, Fin.castAdd I.m (I.G.head e) ∉ C → Fin.natAdd I.n e ∈ C →
      truncSigned nG (Coordinates.read slacks e.val, 0) W = cutEntryVal c nG kk (I.m + e.val) := by
    intro e h1 h2
    unfold cutEntryVal
    rw [dif_neg (by omega), dif_pos (by omega)]
    have heq : (⟨I.m + e.val - I.m, by omega⟩ : Fin I.m) = e := Fin.ext (by simp)
    rw [heq, hMf.2.1 e, if_neg (fun h => h1 h.1), if_pos ⟨h1, h2⟩, truncSigned_eq nG _ _]
    congr 1; simp [FixedGrid.raw, W]
  -- Helper: advancing two steps (flow + slack)
  have hpair_step : ∀ (st : ℕ × List ℕ) (idx : ℕ) (em1 em2 : List Bucket.Tagged),
      let r1 := vertFillStep ctx st (2 * idx)
      let r2 := vertFillStep ctx r1 (2 * idx + 1)
      (∀ (p : ℕ × List ℕ) (b : ℕ) (em : List Bucket.Tagged),
        (b = 0 → p = st → em = em1) → True) → True := fun _ _ _ _ _ => trivial
  clear hpair_step
  by_cases hu : u.val < I.n
  · set v : Fin I.n := ⟨u.val, hu⟩
    have hvC : Fin.castAdd I.m v ∈ C := by
      have : Fin.castAdd I.m v = u := Fin.ext rfl
      rw [this]; exact huC
    obtain ⟨hnodup, hbnd, hmem⟩ := hinc v
    have hlen : vertFillLen ctx = 2 * rowLen incEnds incFlat v.val := by
      simp [vertFillLen, ctx, hu, v]
    rw [hlen]
    set edgeEmit : ℕ → List Bucket.Tagged := fun e =>
      if h : e < I.m then
        (if I.G.tail ⟨e, h⟩ = v ∧ Fin.natAdd I.n ⟨e, h⟩ ∉ C then
          [(e, (kk.val, cutEntryVal c nG kk e))] else []) ++
        (if I.G.head ⟨e, h⟩ = v ∧ Fin.natAdd I.n ⟨e, h⟩ ∉ C then
          [(I.m + e, (kk.val, cutEntryVal c nG kk (I.m + e)))] else [])
      else []
    have hem_def : vertEmitList c nG incEnds incFlat kk u =
        (Segments.slice (incEnds, incFlat) v.val).flatMap edgeEmit := by
      unfold vertEmitList; rw [dif_pos hu]
    have hfold : ∀ t ≤ rowLen incEnds incFlat v.val,
        let out := (List.range (2 * t)).foldl (vertFillStep ctx) (ptr0, raw)
        let em := ((Segments.slice (incEnds, incFlat) v.val).take t).flatMap edgeEmit
        out.1 = ptr0 + em.length ∧
        out.2.length = raw.length ∧
        (∀ k, k < 4 * ptr0 ∨ 4 * (ptr0 + em.length) ≤ k →
          Coordinates.read out.2 k = Coordinates.read raw k) ∧
        (∀ r (hr : r < em.length),
          (Coordinates.read out.2 (4 * (ptr0 + r)),
            (Coordinates.read out.2 (4 * (ptr0 + r) + 1),
              (Coordinates.read out.2 (4 * (ptr0 + r) + 2),
                Coordinates.read out.2 (4 * (ptr0 + r) + 3)))) = em[r]'hr) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨by simp, rfl, fun _ _ => rfl, fun r hr => by simp at hr⟩
      | succ t ih =>
        have ht' : t < rowLen incEnds incFlat v.val := Nat.lt_of_succ_le ht
        obtain ⟨hptr, hlen_r, hout, hget⟩ := ih ht'.le
        dsimp only
        have h2s : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
        rw [h2s, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range (2 * t)).foldl (vertFillStep ctx) (ptr0, raw)
        set emPrev := ((Segments.slice (incEnds, incFlat) v.val).take t).flatMap edgeEmit
        have hts : t < (Segments.slice (incEnds, incFlat) v.val).length :=
          rowLen_eq_slice_length incEnds incFlat v.val ▸ ht'
        have hread : Coordinates.read incFlat (segStart incEnds u.val + t) =
            (Segments.slice (incEnds, incFlat) v.val)[t]'hts :=
          read_segStart_add_eq_slice incEnds incFlat v.val t ht'
        set e0 := (Segments.slice (incEnds, incFlat) v.val)[t]'hts
        have he0_lt : e0 < I.m := hbnd e0 (List.getElem_mem hts)
        set ef : Fin I.m := ⟨e0, he0_lt⟩
        have htake : (Segments.slice (incEnds, incFlat) v.val).take (t + 1) =
            (Segments.slice (incEnds, incFlat) v.val).take t ++ [e0] :=
          List.take_succ_eq_append_getElem hts
        have hem_len_le : emPrev.length + (edgeEmit e0).length ≤
            (vertEmitList c nG incEnds incFlat kk u).length := by
          rw [hem_def]
          have hsub : (Segments.slice (incEnds, incFlat) v.val).take (t + 1) ++
              (Segments.slice (incEnds, incFlat) v.val).drop (t + 1) =
              Segments.slice (incEnds, incFlat) v.val := List.take_append_drop _ _
          have hle := congrArg (fun l => (l.flatMap edgeEmit).length) hsub
          rw [List.flatMap_append, List.length_append, htake, List.flatMap_append,
            List.length_append, List.flatMap_singleton] at hle
          dsimp only [emPrev]
          omega
        -- Step A: `2 * t` (flow half-edge)
        set emA := if I.G.tail ef = v ∧ Fin.natAdd I.n ef ∉ C then
          [(e0, (kk.val, cutEntryVal c nG kk e0))] else []
        set st1 := vertFillStep ctx cur (2 * t)
        have hst1 : st1.1 = ptr0 + (emPrev ++ emA).length ∧
            st1.2.length = raw.length ∧
            (∀ k, k < 4 * ptr0 ∨ 4 * (ptr0 + (emPrev ++ emA).length) ≤ k →
              Coordinates.read st1.2 k = Coordinates.read raw k) ∧
            (∀ r (hr : r < (emPrev ++ emA).length),
              (Coordinates.read st1.2 (4 * (ptr0 + r)),
                (Coordinates.read st1.2 (4 * (ptr0 + r) + 1),
                  (Coordinates.read st1.2 (4 * (ptr0 + r) + 2),
                    Coordinates.read st1.2 (4 * (ptr0 + r) + 3)))) = (emPrev ++ emA)[r]'hr) := by
          unfold st1 vertFillStep
          dsimp only [ctx]
          have hdiv : 2 * t / 2 = t := by omega
          have hmod : 2 * t % 2 = 0 := by omega
          simp only [hdiv, hmod, hu, ↓reduceIte]
          rw [hread, show Coordinates.read edges e0 =
            ((I.G.tail ef).val, (I.G.head ef).val, (I.group ef).val) from hed ef]
          have hmarkE : Coordinates.read mark (I.n + e0) ≠ kk.val + 1 ↔ Fin.natAdd I.n ef ∉ C :=
            not_congr (hmark (Fin.natAdd I.n ef))
          by_cases hc1 : I.G.tail ef = v ∧ Fin.natAdd I.n ef ∉ C
          · have hcond : (I.G.tail ef).val = u.val ∧ Coordinates.read mark (I.n + e0) ≠ kk.val + 1 :=
              ⟨congrArg Fin.val hc1.1, hmarkE.mpr hc1.2⟩
            rw [if_pos hcond]
            have hemA_eq : emA = [(e0, (kk.val, cutEntryVal c nG kk e0))] := if_pos hc1
            have hval := hval_flow_neg ef (by rw [hc1.1]; exact hvC) hc1.2
            have hfit : 4 * cur.1 + 3 < cur.2.length := by
              have : emA.length ≤ (edgeEmit e0).length := by
                simp [edgeEmit, he0_lt, emA, ef]
              rw [hemA_eq, List.length_singleton] at this
              omega
            obtain ⟨hl', hpres', hwr'⟩ := write_tagged_eq cur.2 cur.1
              (e0, (kk.val, cutEntryVal c nG kk e0)) hfit
            rw [hval]
            refine ⟨by rw [List.length_append, hemA_eq, List.length_singleton]; omega, hl'.trans hlen_r,
              fun k hk => ?_, fun r hr => ?_⟩
            · rw [List.length_append, hemA_eq, List.length_singleton] at hk
              rw [hpres' k (by omega), hout k (by omega)]
            · rw [List.length_append, hemA_eq, List.length_singleton] at hr
              by_cases hr1 : r < emPrev.length
              · rw [hpres' _ (by omega), hpres' _ (by omega), hpres' _ (by omega),
                  hpres' _ (by omega), hget r hr1, List.getElem_append_left hr1]
              · have hreq : r = emPrev.length := by omega
                subst hreq
                rw [show ptr0 + emPrev.length = cur.1 from hptr.symm, hwr',
                  List.getElem_append_right le_rfl]
                simp [hemA_eq]
          · have hcond : ¬((I.G.tail ef).val = u.val ∧
                Coordinates.read mark (I.n + e0) ≠ kk.val + 1) := by
              intro ⟨h1, h2⟩; exact hc1 ⟨Fin.ext h1, hmarkE.mp h2⟩
            rw [if_neg hcond]
            have hemA_eq : emA = [] := if_neg hc1
            simp only [hemA_eq, List.append_nil]
            exact ⟨hptr, hlen_r, hout, hget⟩
        -- Step B: `2 * t + 1` (slack half-edge)
        set emB := if I.G.head ef = v ∧ Fin.natAdd I.n ef ∉ C then
          [(I.m + e0, (kk.val, cutEntryVal c nG kk (I.m + e0)))] else []
        have hemAB : emPrev ++ emA ++ emB =
            ((Segments.slice (incEnds, incFlat) v.val).take (t + 1)).flatMap edgeEmit := by
          rw [htake, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          congr 1; simp [edgeEmit, he0_lt, emA, emB, ef]
        rw [← hemAB]
        obtain ⟨hptr1, hlen1, hout1, hget1⟩ := hst1
        unfold vertFillStep
        dsimp only [ctx]
        have hdiv : (2 * t + 1) / 2 = t := by omega
        have hmod : (2 * t + 1) % 2 = 1 := by omega
        simp only [hdiv, hmod, hu, ↓reduceIte, Nat.one_ne_zero]
        rw [hread, show Coordinates.read edges e0 =
          ((I.G.tail ef).val, (I.G.head ef).val, (I.group ef).val) from hed ef]
        have hmarkE : Coordinates.read mark (I.n + e0) ≠ kk.val + 1 ↔ Fin.natAdd I.n ef ∉ C :=
          not_congr (hmark (Fin.natAdd I.n ef))
        by_cases hc2 : I.G.head ef = v ∧ Fin.natAdd I.n ef ∉ C
        · have hcond : (I.G.head ef).val = u.val ∧ Coordinates.read mark (I.n + e0) ≠ kk.val + 1 :=
            ⟨congrArg Fin.val hc2.1, hmarkE.mpr hc2.2⟩
          rw [if_pos hcond]
          have hemB_eq : emB = [(I.m + e0, (kk.val, cutEntryVal c nG kk (I.m + e0)))] := if_pos hc2
          have hval := hval_slack_neg ef (by rw [hc2.1]; exact hvC) hc2.2
          have hfit : 4 * st1.1 + 3 < st1.2.length := by
            have : (emA ++ emB).length = (edgeEmit e0).length := by
              simp [edgeEmit, he0_lt, emA, emB, ef]
            rw [List.length_append] at this
            rw [hptr1, hlen1, List.length_append]
            rw [hemB_eq, List.length_singleton] at this
            omega
          obtain ⟨hl', hpres', hwr'⟩ := write_tagged_eq st1.2 st1.1
            (I.m + e0, (kk.val, cutEntryVal c nG kk (I.m + e0))) hfit
          rw [hval]
          refine ⟨by rw [List.length_append, hemB_eq, List.length_singleton]; omega, hl'.trans hlen1,
            fun k hk => ?_, fun r hr => ?_⟩
          · rw [List.length_append, hemB_eq, List.length_singleton] at hk
            rw [hpres' k (by omega), hout1 k (by omega)]
          · rw [List.length_append, hemB_eq, List.length_singleton] at hr
            by_cases hr1 : r < (emPrev ++ emA).length
            · rw [hpres' _ (by omega), hpres' _ (by omega), hpres' _ (by omega),
                hpres' _ (by omega), hget1 r hr1, List.getElem_append_left hr1]
            · have hreq : r = (emPrev ++ emA).length := by omega
              subst hreq
              rw [show ptr0 + (emPrev ++ emA).length = st1.1 from hptr1.symm, hwr',
                List.getElem_append_right le_rfl]
              simp [hemB_eq]
        · have hcond : ¬((I.G.head ef).val = u.val ∧
              Coordinates.read mark (I.n + e0) ≠ kk.val + 1) := by
            intro ⟨h1, h2⟩; exact hc2 ⟨Fin.ext h1, hmarkE.mp h2⟩
          rw [if_neg hcond]
          have hemB_eq : emB = [] := if_neg hc2
          simp only [hemB_eq, List.append_nil]
          exact ⟨hptr1, hlen1, hout1, hget1⟩
    have h0 := hfold (rowLen incEnds incFlat v.val) le_rfl
    have htakeAll : (Segments.slice (incEnds, incFlat) v.val).take (rowLen incEnds incFlat v.val) =
        Segments.slice (incEnds, incFlat) v.val := by
      rw [rowLen_eq_slice_length, List.take_length]
    rw [htakeAll, ← hem_def] at h0
    exact h0
  · -- Midpoint vertex `u = n + e`
    set e : Fin I.m := ⟨u.val - I.n, by omega⟩
    have heC : Fin.natAdd I.n e ∈ C := by
      have : Fin.natAdd I.n e = u := Fin.ext (by simp [e]; omega)
      rw [this]; exact huC
    have hlen : vertFillLen ctx = 2 := by simp [vertFillLen, ctx, hu]
    rw [hlen]
    have hrange2 : List.range 2 = [0, 1] := rfl
    rw [hrange2, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    set emA := if Fin.castAdd I.m (I.G.tail e) ∉ C then
      [(e.val, (kk.val, cutEntryVal c nG kk e.val))] else []
    set emB := if Fin.castAdd I.m (I.G.head e) ∉ C then
      [(I.m + e.val, (kk.val, cutEntryVal c nG kk (I.m + e.val)))] else []
    have hem_def : vertEmitList c nG incEnds incFlat kk u = emA ++ emB := by
      unfold vertEmitList; rw [dif_neg hu]
    rw [hem_def] at hcap ⊢
    have hmt : Coordinates.read mark (I.G.tail e).val ≠ kk.val + 1 ↔
        Fin.castAdd I.m (I.G.tail e) ∉ C :=
      not_congr (hmark (Fin.castAdd I.m (I.G.tail e)))
    have hmh : Coordinates.read mark (I.G.head e).val ≠ kk.val + 1 ↔
        Fin.castAdd I.m (I.G.head e) ∉ C :=
      not_congr (hmark (Fin.castAdd I.m (I.G.head e)))
    set st1 := vertFillStep ctx (ptr0, raw) 0
    have hst1 : st1.1 = ptr0 + emA.length ∧
        st1.2.length = raw.length ∧
        (∀ k, k < 4 * ptr0 ∨ 4 * (ptr0 + emA.length) ≤ k →
          Coordinates.read st1.2 k = Coordinates.read raw k) ∧
        (∀ r (hr : r < emA.length),
          (Coordinates.read st1.2 (4 * (ptr0 + r)),
            (Coordinates.read st1.2 (4 * (ptr0 + r) + 1),
              (Coordinates.read st1.2 (4 * (ptr0 + r) + 2),
                Coordinates.read st1.2 (4 * (ptr0 + r) + 3)))) = emA[r]'hr) := by
      unfold st1 vertFillStep
      dsimp only [ctx]
      simp only [hu, ↓reduceIte]
      rw [show Coordinates.read edges (u.val - I.n) =
        ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) from hed e]
      by_cases hc1 : Fin.castAdd I.m (I.G.tail e) ∉ C
      · rw [if_pos (hmt.mpr hc1)]
        have hemA_eq : emA = [(e.val, (kk.val, cutEntryVal c nG kk e.val))] := if_pos hc1
        have hval := hval_flow_pos e hc1 heC
        have hfit : 4 * ptr0 + 3 < raw.length := by
          rw [List.length_append, hemA_eq, List.length_singleton] at hcap; omega
        obtain ⟨hl', hpres', hwr'⟩ := write_tagged_eq raw ptr0
          (e.val, (kk.val, cutEntryVal c nG kk e.val)) hfit
        change ((ptr0 + 1, _).1 = _) ∧ _
        rw [show u.val - I.n = e.val from rfl, hval]
        refine ⟨by simp [hemA_eq], hl', fun k hk => hpres' k (by simp [hemA_eq] at hk; omega),
          fun r hr => ?_⟩
        have hr0 : r = 0 := by simp [hemA_eq] at hr; omega
        subst hr0; simpa [hemA_eq] using hwr'
      · rw [if_neg (mt hmt.mp hc1)]
        have hemA_eq : emA = [] := if_neg hc1
        simp [hemA_eq]
    obtain ⟨hptr1, hlen1, hout1, hget1⟩ := hst1
    unfold vertFillStep
    dsimp only [ctx]
    simp only [hu, ↓reduceIte, show (1 : ℕ) % 2 = 1 from rfl, Nat.one_ne_zero]
    rw [show Coordinates.read edges (u.val - I.n) =
      ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) from hed e]
    by_cases hc2 : Fin.castAdd I.m (I.G.head e) ∉ C
    · rw [if_pos (hmh.mpr hc2)]
      have hemB_eq : emB = [(I.m + e.val, (kk.val, cutEntryVal c nG kk (I.m + e.val)))] := if_pos hc2
      have hval := hval_slack_pos e hc2 heC
      have hfit : 4 * st1.1 + 3 < st1.2.length := by
        rw [hptr1, hlen1]; rw [List.length_append, hemB_eq, List.length_singleton] at hcap; omega
      obtain ⟨hl', hpres', hwr'⟩ := write_tagged_eq st1.2 st1.1
        (I.m + e.val, (kk.val, cutEntryVal c nG kk (I.m + e.val))) hfit
      rw [show u.val - I.n = e.val from rfl, hval]
      refine ⟨by rw [List.length_append, hemB_eq, List.length_singleton]; omega, hl'.trans hlen1,
        fun k hk => ?_, fun r hr => ?_⟩
      · rw [List.length_append, hemB_eq, List.length_singleton] at hk
        rw [hpres' k (by omega), hout1 k (by omega)]
      · rw [List.length_append, hemB_eq, List.length_singleton] at hr
        by_cases hr1 : r < emA.length
        · rw [hpres' _ (by omega), hpres' _ (by omega), hpres' _ (by omega),
            hpres' _ (by omega), hget1 r hr1, List.getElem_append_left hr1]
        · have hreq : r = emA.length := by omega
          subst hreq
          rw [show ptr0 + emA.length = st1.1 from hptr1.symm, hwr',
            List.getElem_append_right le_rfl]
          simp [hemB_eq]
    · rw [if_neg (mt hmh.mp hc2)]
      have hemB_eq : emB = [] := if_neg hc2
      simp only [hemB_eq, List.append_nil]
      exact ⟨hptr1, hlen1, hout1, hget1⟩

/-- The list of `Bucket.Tagged` emitted for cut `kk` during Pass 2. -/
private def cutEmitList {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (incEnds incFlat cutEnds cutVerts : List ℕ)
    (kk : Fin c.cuts.length) : List Bucket.Tagged :=
  (Segments.slice (cutEnds, cutVerts) kk.val).flatMap fun u =>
    if h : u < I.n + I.m then vertEmitList c nG incEnds incFlat kk ⟨u, h⟩ else []

private theorem cutEmitList_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (incEnds incFlat flows slacks cutEnds cutVerts : List ℕ)
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice (cutEnds, cutVerts) kk.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) kk.val ↔ v ∈ c.cuts.get kk)
    (kk : Fin c.cuts.length) :
    let em := cutEmitList c nG incEnds incFlat cutEnds cutVerts kk
    em.length = cutCrossCount I (c.cuts.get kk) ∧
    (em.map Prod.fst).Nodup ∧
    (∀ e ∈ em, e.1 < 2 * I.m ∧ e.2 = (kk.val, cutEntryVal c nG kk e.1)) ∧
    (∀ a < 2 * I.m, (∃ e ∈ em, e.1 = a) ↔ cutEntryNz c kk a) := by
  intro em
  set C := c.cuts.get kk
  obtain ⟨hnodup, hbnd, hmem⟩ := hcuts kk
  have hMnz := M_cut_ne_zero_iff c S hS_pos flows slacks hflow hslack hM kk
  -- Length
  have hlen : em.length = cutCrossCount I C := by
    unfold em cutEmitList
    rw [List.length_flatMap, list_sum_map_eq_finset_sum _ C hnodup hbnd hmem]
    have hcongr : (∑ u ∈ C, (if h : u.val < I.n + I.m then
        vertEmitList c nG incEnds incFlat kk ⟨u.val, h⟩ else []).length) =
        ∑ u ∈ C, vertCrossCount I C u := by
      apply Finset.sum_congr rfl; intro u _
      rw [dif_pos u.isLt]
      exact vertEmitList_length c nG incEnds incFlat hinc kk u
    rw [hcongr]
    exact (sum_vertCross_eq I flows slacks C).1
  -- Membership and shape of every element
  have hshape : ∀ x ∈ em, x.1 < 2 * I.m ∧ x.2 = (kk.val, cutEntryVal c nG kk x.1) := by
    intro x hx
    unfold em cutEmitList at hx
    obtain ⟨u, hu_mem, hx_u⟩ := List.mem_flatMap.mp hx
    have hu_lt := hbnd u hu_mem
    rw [dif_pos hu_lt] at hx_u
    unfold vertEmitList at hx_u
    dsimp only at hx_u
    by_cases hu : u < I.n
    · rw [dif_pos hu] at hx_u
      obtain ⟨e, he_mem, hx_e⟩ := List.mem_flatMap.mp hx_u
      have he_lt := (hinc ⟨u, hu⟩).2.1 e he_mem
      rw [dif_pos he_lt] at hx_e
      rcases List.mem_append.mp hx_e with h1 | h2
      · split_ifs at h1 <;> simp at h1
        subst h1; exact ⟨by omega, rfl⟩
      · split_ifs at h2 <;> simp at h2
        subst h2; exact ⟨by omega, rfl⟩
    · rw [dif_neg hu] at hx_u
      rcases List.mem_append.mp hx_u with h1 | h2
      · split_ifs at h1 <;> simp at h1
        subst h1; exact ⟨by omega, rfl⟩
      · split_ifs at h2 <;> simp at h2
        subst h2; exact ⟨by omega, rfl⟩
  -- For every a < 2*m, characterize membership of `a` in `em.map Prod.fst`
  have hmem_fst : ∀ a < 2 * I.m, a ∈ em.map Prod.fst ↔ cutEntryNz c kk a := by
    intro a ha
    have hmem_iff : a ∈ em.map Prod.fst ↔ ∃ u : Fin (I.n + I.m), u ∈ C ∧
        a ∈ (vertEmitList c nG incEnds incFlat kk u).map Prod.fst := by
      unfold em cutEmitList
      rw [List.map_flatMap, List.mem_flatMap]
      constructor
      · rintro ⟨u, hu, ha_u⟩
        have hlt := hbnd u hu
        rw [dif_pos hlt] at ha_u
        exact ⟨⟨u, hlt⟩, (hmem ⟨u, hlt⟩).mp hu, ha_u⟩
      · rintro ⟨u, huC, ha_u⟩
        exact ⟨u.val, (hmem u).mpr huC, by rw [dif_pos u.isLt]; exact ha_u⟩
    rw [hmem_iff]
    by_cases ha1 : a < I.m
    · set e : Fin I.m := ⟨a, ha1⟩
      unfold cutEntryNz; rw [dif_pos ha1, hMnz.1 e]
      constructor
      · rintro ⟨u, huC, hau⟩
        unfold vertEmitList at hau
        by_cases hu : u.val < I.n
        · rw [dif_pos hu] at hau
          rw [List.map_flatMap, List.mem_flatMap] at hau
          obtain ⟨e', he'_mem, hae'⟩ := hau
          have he'_lt := (hinc ⟨u.val, hu⟩).2.1 e' he'_mem
          rw [dif_pos he'_lt] at hae'
          rw [List.map_append, List.mem_append] at hae'
          rcases hae' with h1 | h2
          · split_ifs at h1 with hc
            · simp only [List.map_singleton, List.mem_singleton] at h1
              have heeq : ⟨e', he'_lt⟩ = e := Fin.ext h1.symm
              rw [heeq] at hc
              have htail : Fin.castAdd I.m (I.G.tail e) ∈ C := by
                have : Fin.castAdd I.m (I.G.tail e) = u :=
                  Fin.ext (show (I.G.tail e).val = u.val from congrArg Fin.val hc.1)
                rw [this]; exact huC
              intro heq; exact hc.2 ((eq_iff_iff.mp heq).mp htail)
            · simp at h1
          · split_ifs at h2 with hc
            · simp only [List.map_singleton, List.mem_singleton] at h2; omega
            · simp at h2
        · rw [dif_neg hu] at hau
          rw [List.map_append, List.mem_append] at hau
          rcases hau with h1 | h2
          · by_cases hc : Fin.castAdd I.m (I.G.tail ⟨u.val - I.n, by omega⟩) ∉ C
            · rw [if_pos hc] at h1
              simp only [List.map_singleton, List.mem_singleton] at h1
              have heeq : (⟨u.val - I.n, by omega⟩ : Fin I.m) = e := Fin.ext h1.symm
              rw [heeq] at hc
              have hmid : Fin.natAdd I.n e ∈ C := by
                have : Fin.natAdd I.n e = u := Fin.ext (by simp [← heeq]; omega)
                rw [this]; exact huC
              intro heq; exact hc ((eq_iff_iff.mp heq).mpr hmid)
            · rw [if_neg hc] at h1; simp at h1
          · by_cases hc : Fin.castAdd I.m (I.G.head ⟨u.val - I.n, by omega⟩) ∉ C
            · rw [if_pos hc] at h2
              simp only [List.map_singleton, List.mem_singleton] at h2; omega
            · rw [if_neg hc] at h2; simp at h2
      · intro hcross
        by_cases htail : Fin.castAdd I.m (I.G.tail e) ∈ C
        · have hmid : Fin.natAdd I.n e ∉ C := fun h => hcross (propext ⟨fun _ => h, fun _ => htail⟩)
          refine ⟨Fin.castAdd I.m (I.G.tail e), htail, ?_⟩
          unfold vertEmitList
          simp only [Fin.val_castAdd]
          rw [dif_pos (I.G.tail e).isLt, List.map_flatMap, List.mem_flatMap]
          refine ⟨e.val, (hinc (I.G.tail e)).2.2 e |>.mpr (Or.inl rfl), ?_⟩
          rw [dif_pos e.isLt, List.map_append, List.mem_append]
          left
          rw [if_pos ⟨rfl, hmid⟩]
          simp [e]
        · have hmid : Fin.natAdd I.n e ∈ C := by
            by_contra h; exact hcross (propext ⟨fun h' => absurd h' htail, fun h' => absurd h' h⟩)
          refine ⟨Fin.natAdd I.n e, hmid, ?_⟩
          unfold vertEmitList
          rw [dif_neg (by simp [Fin.natAdd]), List.map_append, List.mem_append]
          left
          have heq : (⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩ : Fin I.m) = e :=
            Fin.ext (by simp [Fin.natAdd])
          rw [heq, if_pos htail]
          simp [e]
    · set e : Fin I.m := ⟨a - I.m, by omega⟩
      unfold cutEntryNz; rw [dif_neg ha1, dif_pos ha, hMnz.2 e]
      constructor
      · rintro ⟨u, huC, hau⟩
        unfold vertEmitList at hau
        by_cases hu : u.val < I.n
        · rw [dif_pos hu, List.map_flatMap, List.mem_flatMap] at hau
          obtain ⟨e', he'_mem, hae'⟩ := hau
          have he'_lt := (hinc ⟨u.val, hu⟩).2.1 e' he'_mem
          rw [dif_pos he'_lt, List.map_append, List.mem_append] at hae'
          rcases hae' with h1 | h2
          · split_ifs at h1 with hc
            · simp only [List.map_singleton, List.mem_singleton] at h1; omega
            · simp at h1
          · split_ifs at h2 with hc
            · simp only [List.map_singleton, List.mem_singleton] at h2
              have heeq : ⟨e', he'_lt⟩ = e := Fin.ext (by simp [e]; omega)
              rw [heeq] at hc
              have hhead : Fin.castAdd I.m (I.G.head e) ∈ C := by
                have : Fin.castAdd I.m (I.G.head e) = u :=
                  Fin.ext (show (I.G.head e).val = u.val from congrArg Fin.val hc.1)
                rw [this]; exact huC
              intro heq; exact hc.2 ((eq_iff_iff.mp heq).mp hhead)
            · simp at h2
        · rw [dif_neg hu, List.map_append, List.mem_append] at hau
          rcases hau with h1 | h2
          · by_cases hc : Fin.castAdd I.m (I.G.tail ⟨u.val - I.n, by omega⟩) ∉ C
            · rw [if_pos hc] at h1
              simp only [List.map_singleton, List.mem_singleton] at h1; omega
            · rw [if_neg hc] at h1; simp at h1
          · by_cases hc : Fin.castAdd I.m (I.G.head ⟨u.val - I.n, by omega⟩) ∉ C
            · rw [if_pos hc] at h2
              simp only [List.map_singleton, List.mem_singleton] at h2
              have heeq : (⟨u.val - I.n, by omega⟩ : Fin I.m) = e := Fin.ext (by simp [e]; omega)
              rw [heeq] at hc
              have hmid : Fin.natAdd I.n e ∈ C := by
                have : Fin.natAdd I.n e = u := Fin.ext (by simp [← heeq]; omega)
                rw [this]; exact huC
              intro heq; exact hc ((eq_iff_iff.mp heq).mpr hmid)
            · rw [if_neg hc] at h2; simp at h2
      · intro hcross
        by_cases hhead : Fin.castAdd I.m (I.G.head e) ∈ C
        · have hmid : Fin.natAdd I.n e ∉ C := fun h => hcross (propext ⟨fun _ => h, fun _ => hhead⟩)
          refine ⟨Fin.castAdd I.m (I.G.head e), hhead, ?_⟩
          unfold vertEmitList
          simp only [Fin.val_castAdd]
          rw [dif_pos (I.G.head e).isLt, List.map_flatMap, List.mem_flatMap]
          refine ⟨e.val, (hinc (I.G.head e)).2.2 e |>.mpr (Or.inr rfl), ?_⟩
          rw [dif_pos e.isLt, List.map_append, List.mem_append]
          right
          rw [if_pos ⟨rfl, hmid⟩]
          simp [e]; omega
        · have hmid : Fin.natAdd I.n e ∈ C := by
            by_contra h; exact hcross (propext ⟨fun h' => absurd h' hhead, fun h' => absurd h' h⟩)
          refine ⟨Fin.natAdd I.n e, hmid, ?_⟩
          unfold vertEmitList
          rw [dif_neg (by simp [Fin.natAdd]), List.map_append, List.mem_append]
          right
          have heq : (⟨(Fin.natAdd I.n e).val - I.n, by simp [Fin.natAdd]⟩ : Fin I.m) = e :=
            Fin.ext (by simp [Fin.natAdd])
          rw [heq, if_pos hhead]
          simp [e]; omega
  -- Nodup of `em.map Prod.fst`: its length equals the cardinality of the set of elements it covers!
  have hnodup_fst : (em.map Prod.fst).Nodup := by
    classical
    set nzSet : Finset (Fin (2 * I.m)) := univ.filter fun a => cutEntryNz c kk a.val
    have hcard : nzSet.card = cutCrossCount I C := by
      have hsplit : nzSet.card =
          (univ.filter fun e : Fin I.m => cutEntryNz c kk e.val).card +
          (univ.filter fun e : Fin I.m => cutEntryNz c kk (I.m + e.val)).card := by
        have h2m : 2 * I.m = I.m + I.m := by omega
        have := Fin.sum_univ_add (f := fun a : Fin (I.m + I.m) =>
          if cutEntryNz c kk a.val then 1 else 0)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        unfold nzSet
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact (Finset.sum_equiv (finCongr h2m) (fun _ => by simp) (fun a _ => by
          simp [finCongr])).trans this
      rw [hsplit]
      unfold cutCrossCount
      congr 1
      · congr 1; ext e
        simp only [mem_filter, mem_univ, true_and]
        unfold cutEntryNz; rw [dif_pos e.isLt, hMnz.1 e]
      · congr 1; ext e
        simp only [mem_filter, mem_univ, true_and]
        unfold cutEntryNz
        rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨I.m + e.val - I.m, by omega⟩ : Fin I.m) = e := Fin.ext (by simp)
        rw [heq, hMnz.2 e]
    have htoFinset : (em.map Prod.fst).toFinset.card = nzSet.card := by
      have himg : (em.map Prod.fst).toFinset = nzSet.image Fin.val := by
        ext a
        simp only [List.mem_toFinset, Finset.mem_image, nzSet, mem_filter, mem_univ, true_and]
        constructor
        · intro ha
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          have hlt := (hshape e he).1
          exact ⟨⟨e.1, hlt⟩, (hmem_fst e.1 hlt).mp ha, rfl⟩
        · rintro ⟨a', ha', rfl⟩
          exact (hmem_fst a'.val a'.isLt).mpr ha'
      rw [himg, Finset.card_image_of_injective _ Fin.val_injective]
    have hcard_eq : (em.map Prod.fst).toFinset.card = (em.map Prod.fst).length := by
      rw [htoFinset, hcard, List.length_map, hlen]
    exact nodup_of_toFinset_card _ hcard_eq
  refine ⟨hlen, hnodup_fst, hshape, fun a ha => ?_⟩
  rw [← hmem_fst a ha, List.mem_map]

private theorem scan2_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks cutEnds cutVerts mark raw : List ℕ)
    (kk : Fin c.cuts.length) (ptr0 : ℕ)
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice (cutEnds, cutVerts) kk.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) kk.val ↔ v ∈ c.cuts.get kk)
    (hmark : ∀ v : Fin (I.n + I.m), Coordinates.read mark v.val = kk.val + 1 ↔ v ∈ c.cuts.get kk)
    (hcap : 4 * (ptr0 + (cutEmitList c nG incEnds incFlat cutEnds cutVerts kk).length) ≤
      raw.length) :
    let start := segStart cutEnds kk.val
    let len := rowLen cutEnds cutVerts kk.val
    let W := cutWeightNat I flows slacks (c.cuts.get kk)
    let sIn : Scan2State := (len, (start, kk.val, W, ptr0, raw),
      ((I.n, I.m, nG), edges, (incEnds, incFlat), (flows, slacks), cutVerts, mark))
    let sOut := Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step sIn
    let em := cutEmitList c nG incEnds incFlat cutEnds cutVerts kk
    sOut.2.1.2.2.2.1 = ptr0 + em.length ∧
    sOut.2.1.2.2.2.2.length = raw.length ∧
    (∀ k, k < 4 * ptr0 ∨ 4 * (ptr0 + em.length) ≤ k →
      Coordinates.read sOut.2.1.2.2.2.2 k = Coordinates.read raw k) ∧
    (∀ r (hr : r < em.length),
      (Coordinates.read sOut.2.1.2.2.2.2 (4 * (ptr0 + r)),
        (Coordinates.read sOut.2.1.2.2.2.2 (4 * (ptr0 + r) + 1),
          (Coordinates.read sOut.2.1.2.2.2.2 (4 * (ptr0 + r) + 2),
            Coordinates.read sOut.2.1.2.2.2.2 (4 * (ptr0 + r) + 3)))) = em[r]'hr) ∧
    sOut.2.2 = sIn.2.2 := by
  intro start len W sIn
  set ro : Scan2RO := ((I.n, I.m, nG), edges, (incEnds, incFlat), (flows, slacks), cutVerts, mark)
  obtain ⟨_, hbnd, hmem⟩ := hcuts kk
  set fEmit : ℕ → List Bucket.Tagged := fun u =>
    if h : u < I.n + I.m then vertEmitList c nG incEnds incFlat kk ⟨u, h⟩ else []
  have haux : ∀ k (t p : ℕ) (rCur : List ℕ), t + k ≤ len →
      4 * (p + ((((Segments.slice (cutEnds, cutVerts) kk.val).drop t).take k).flatMap fEmit).length) ≤
        rCur.length →
      let seg := (((Segments.slice (cutEnds, cutVerts) kk.val).drop t).take k).flatMap fEmit
      let out := Countdown.run (fun _ => 0) scan2Step k (k, (start + t, kk.val, W, p, rCur), ro)
      out.2.1.2.2.2.1 = p + seg.length ∧
      out.2.1.2.2.2.2.length = rCur.length ∧
      (∀ idx, idx < 4 * p ∨ 4 * (p + seg.length) ≤ idx →
        Coordinates.read out.2.1.2.2.2.2 idx = Coordinates.read rCur idx) ∧
      (∀ r (hr : r < seg.length),
        (Coordinates.read out.2.1.2.2.2.2 (4 * (p + r)),
          (Coordinates.read out.2.1.2.2.2.2 (4 * (p + r) + 1),
            (Coordinates.read out.2.1.2.2.2.2 (4 * (p + r) + 2),
              Coordinates.read out.2.1.2.2.2.2 (4 * (p + r) + 3)))) = seg[r]'hr) ∧
      out.2.2 = ro := by
    intro k
    induction k with
    | zero =>
      intro t p rCur _ _
      exact ⟨by simp [Countdown.run], rfl, fun _ _ => rfl, fun r hr => by simp at hr, rfl⟩
    | succ k ih =>
      intro t p rCur htk hcap'
      simp only [Countdown.run, ↓reduceIte]
      have ht_lt : t < len := by omega
      have hts : t < (Segments.slice (cutEnds, cutVerts) kk.val).length :=
        rowLen_eq_slice_length cutEnds cutVerts kk.val ▸ ht_lt
      have hread : Coordinates.read cutVerts (start + t) =
          (Segments.slice (cutEnds, cutVerts) kk.val)[t]'hts :=
        read_segStart_add_eq_slice cutEnds cutVerts kk.val t ht_lt
      set u0 := (Segments.slice (cutEnds, cutVerts) kk.val)[t]'hts
      have hu0_lt : u0 < I.n + I.m := hbnd u0 (List.getElem_mem hts)
      have hu0C : ⟨u0, hu0_lt⟩ ∈ c.cuts.get kk := (hmem ⟨u0, hu0_lt⟩).mp (List.getElem_mem hts)
      have hseg : (((Segments.slice (cutEnds, cutVerts) kk.val).drop t).take (k + 1)).flatMap fEmit =
          vertEmitList c nG incEnds incFlat kk ⟨u0, hu0_lt⟩ ++
          (((Segments.slice (cutEnds, cutVerts) kk.val).drop (t + 1)).take k).flatMap fEmit := by
        rw [List.drop_eq_getElem_cons hts, List.take_succ_cons, List.flatMap_cons]
        simp [fEmit, u0, hu0_lt]
      set em0 := vertEmitList c nG incEnds incFlat kk ⟨u0, hu0_lt⟩
      set emRest := (((Segments.slice (cutEnds, cutVerts) kk.val).drop (t + 1)).take k).flatMap fEmit
      have hcap0 : 4 * (p + em0.length) ≤ rCur.length := by
        rw [hseg, List.length_append] at hcap'; omega
      obtain ⟨hp1, hl1, hout1, hget1⟩ := vertFillStep_spec c S nG hS_pos edges incEnds incFlat
        flows slacks mark rCur kk ⟨u0, hu0_lt⟩ p hedges hinc hflow hslack hM hmark hu0C hcap0
      set r1 := ((List.range (vertFillLen ((I.n, I.m, nG, u0, kk.val, W), edges,
        (incEnds, incFlat), (flows, slacks), mark))).foldl
          (vertFillStep ((I.n, I.m, nG, u0, kk.val, W), edges, (incEnds, incFlat),
            (flows, slacks), mark)) (p, rCur)).2
      have hstep : scan2Step (k + 1, (start + t, kk.val, W, p, rCur), ro) =
          (k, (start + (t + 1), kk.val, W, p + em0.length, r1), ro) := by
        unfold scan2Step; dsimp only [ro]; rw [hread]; dsimp only at hp1; rw [hp1]
        simp only [Nat.add_sub_cancel, Nat.add_assoc]; rfl
      rw [hstep]
      have hcapRest : 4 * (p + em0.length + emRest.length) ≤ r1.length := by
        rw [hl1]; rw [hseg, List.length_append] at hcap'; omega
      obtain ⟨hp2, hl2, hout2, hget2, hro2⟩ := ih (t + 1) (p + em0.length) r1 (by omega) hcapRest
      rw [hseg]
      have hlen_er : ((((Segments.slice (cutEnds, cutVerts) kk.val).drop (t + 1)).take k).flatMap
          fEmit).length = emRest.length := rfl
      rw [hlen_er] at hp2 hout2
      refine ⟨by rw [hp2, List.length_append]; omega, hl2.trans hl1, fun idx hidx => ?_,
        fun r hr => ?_, hro2⟩
      · rw [List.length_append] at hidx
        rw [hlen_er] at hidx
        have hlen_e0 : (vertEmitList c nG incEnds incFlat kk ⟨u0, hu0_lt⟩).length = em0.length := rfl
        rw [hlen_e0] at hout1
        rw [hout2 idx (by omega), hout1 idx (by omega)]
      · rw [List.length_append] at hr
        by_cases hr0 : r < em0.length
        · rw [hout2 _ (by omega), hout2 _ (by omega), hout2 _ (by omega), hout2 _ (by omega),
            hget1 r hr0, List.getElem_append_left hr0]
        · have hr' : r - em0.length < emRest.length := by omega
          have heq : p + r = p + em0.length + (r - em0.length) := by omega
          rw [heq, hget2 (r - em0.length) (hlen_er.symm ▸ hr'), List.getElem_append_right (by omega)]
  have htk : (Segments.slice (cutEnds, cutVerts) kk.val).take len =
      Segments.slice (cutEnds, cutVerts) kk.val := by
    rw [show len = rowLen cutEnds cutVerts kk.val from rfl, rowLen_eq_slice_length, List.take_length]
  have h0 := haux len 0 ptr0 raw (by omega) (by
    simpa [List.drop_zero, htk, cutEmitList, fEmit] using hcap)
  dsimp only at h0
  simpa [Countdown.output, List.drop_zero, htk, cutEmitList, fEmit, sIn, ro] using h0

/-- Full Pass 1 + Pass 2 output `runPasses` equals `(List.finRange L).flatMap cutEmitList`. -/
theorem runPasses_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (D S nG hN hD : ℕ)
    (hD_pos : 0 < D) (hS_pos : 0 < S) (hhD_pos : 0 < hD) (hhN_pos : 0 < hN)
    (hh : c.params.h = (hN : ℝ) / hD)
    (edges : List (ℕ × ℕ × ℕ)) (incEnds incFlat flows slacks cutEnds cutVerts : List ℕ)
    (splitRes loadRes : List Parts)
    (hedges : edges = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔
        I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hcutsLen : cutEnds.length = c.cuts.length)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice (cutEnds, cutVerts) kk.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) kk.val ↔ v ∈ c.cuts.get kk)
    (hsr : splitRes.length = I.n + I.m ∧
      (∀ v : Fin I.n,
        ((Coordinates.read splitRes v.val).1 : ℝ) - ((Coordinates.read splitRes v.val).2 : ℝ) =
          (S : ℝ) * (D : ℝ) *
            ((I.A c.t.X (.inl v) - I.rhs (.inl v)) -
              ∑ e : Fin I.m with I.G.head e = v,
                (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))) ∧
      ∀ e : Fin I.m,
        ((Coordinates.read splitRes (I.n + e.val)).1 : ℝ) -
            ((Coordinates.read splitRes (I.n + e.val)).2 : ℝ) =
          (S : ℝ) * (D : ℝ) * (I.A c.t.X (.inr (.inl e)) - I.rhs (.inr (.inl e))))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h) :
    let L := c.cuts.length
    let r : ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
      List (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ×
      (List ℕ × List ℕ) × List Parts × List Parts) :=
      ((I.n, I.m, D, nG, hN, hD, L), edges, (incEnds, incFlat), (flows, slacks),
        (cutEnds, cutVerts), splitRes, loadRes)
    let out := runPasses r
    out.1 = (I.m, L, nG) ∧
    out.2.1 = loadRes ∧
    out.2.2.1.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.2.1 kk.val =
      truncateReal nG (c.saddle.g (priceIx c (.inl kk)))) ∧
    out.2.2.2 = (List.finRange L).flatMap (cutEmitList c nG incEnds incFlat cutEnds cutVerts) := by
  intro L r
  obtain ⟨hdl, hWl, hGl, hdeg, hW, hcutG⟩ :=
    pass1_spec c D S nG hN hD hD_pos hS_pos hhD_pos hhN_pos hh edges incEnds incFlat flows slacks
      cutEnds cutVerts splitRes hedges hinc hflow hslack hcutsLen hcuts hsr hg
  unfold runPasses runPassesKeep runPassesRaw
  dsimp only [r]
  set ro1 : CutRO1 := ((I.n, I.m, D, nG, hN, hD), edges, (incEnds, incFlat), (flows, slacks),
    (cutEnds, cutVerts), splitRes)
  set p1Out := Countdown.output (fun z : Pass1State => z.1) (fun _ => 0) pass1Step
    (L, (0, zeroNatList (I.n + I.m), zeroNatList L, zeroNatList L, zeroPartsList L), ro1)
  set cutDeg := p1Out.2.1.2.2.1
  set cutW := p1Out.2.1.2.2.2.1
  set cutG := p1Out.2.1.2.2.2.2
  set pref := Bucket.prefixStartsEnds cutDeg
  set tot := Coordinates.read pref.2 (L - 1)
  obtain ⟨hpl1, hpl2, hpstart, hpend, _⟩ := Bucket.prefixStartsEnds_spec cutDeg
  have hsum_deg : ∀ k ≤ L,
      ((cutDeg.take k).sum) =
      (((List.finRange L).take k).flatMap (cutEmitList c nG incEnds incFlat cutEnds cutVerts)).length := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < L := Nat.lt_of_succ_le hk
      have htake1 : cutDeg.take (k + 1) = cutDeg.take k ++ [Coordinates.read cutDeg k] := by
        rw [List.take_succ_eq_append_getElem (by omega : k < cutDeg.length)]
        simp [Coordinates.read, List.getElem?_eq_getElem (by omega : k < cutDeg.length)]
      have htake2 : (List.finRange L).take (k + 1) = (List.finRange L).take k ++ [⟨k, hk'⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk'])]
        simp
      rw [htake1, List.sum_append, List.sum_singleton, htake2, List.flatMap_append,
        List.length_append, List.flatMap_singleton, ih hk'.le, hdeg ⟨k, hk'⟩,
        (cutEmitList_spec c S nG hS_pos incEnds incFlat flows slacks cutEnds cutVerts
          hinc hflow hslack hM hcuts ⟨k, hk'⟩).1]
  have htot_eq : tot =
      ((List.finRange L).flatMap (cutEmitList c nG incEnds incFlat cutEnds cutVerts)).length := by
    by_cases hL0 : L = 0
    · have hcd0 : cutDeg = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hfr0 : List.finRange L = [] := List.eq_nil_of_length_eq_zero (by simp [hL0])
      simp [tot, pref, hcd0, hfr0, Bucket.prefixStartsEnds, Coordinates.read]
    · have hL1 : L - 1 < cutDeg.length := by omega
      have htakeL : cutDeg.take (L - 1 + 1) = cutDeg.take L := by congr 1; omega
      have htakeFr : (List.finRange L).take L = List.finRange L :=
        List.take_of_length_le (by simp)
      rw [show tot = Coordinates.read pref.2 (L - 1) from rfl, hpend (L - 1) hL1, htakeL,
        hsum_deg L le_rfl, htakeFr]
  -- Prove Pass 2 fills `raw` with `(List.finRange L).flatMap cutEmitList`
  set ro2 : CutRO2 := ((I.n, I.m, nG), edges, (incEnds, incFlat), (flows, slacks),
    (cutEnds, cutVerts), (pref.1, cutW))
  have hp2 : ∀ k (kk0 : ℕ) (mark raw : List ℕ),
      kk0 + k = L →
      mark.length = I.n + I.m →
      (∀ u < I.n + I.m, Coordinates.read mark u ≤ kk0) →
      raw.length = 4 * tot →
      (∀ r (hr : r < (((List.finRange L).take kk0).flatMap
          (cutEmitList c nG incEnds incFlat cutEnds cutVerts)).length),
        (Coordinates.read raw (4 * r),
          (Coordinates.read raw (4 * r + 1),
            (Coordinates.read raw (4 * r + 2), Coordinates.read raw (4 * r + 3)))) =
          (((List.finRange L).take kk0).flatMap
            (cutEmitList c nG incEnds incFlat cutEnds cutVerts))[r]'hr) →
      let out := Countdown.run (fun _ => 0) pass2Step k (k, (kk0, mark, raw), ro2)
      let allEm := (List.finRange L).flatMap (cutEmitList c nG incEnds incFlat cutEnds cutVerts)
      out.2.1.2.2.length = 4 * tot ∧
      ∀ r (hr : r < allEm.length),
        (Coordinates.read out.2.1.2.2 (4 * r),
          (Coordinates.read out.2.1.2.2 (4 * r + 1),
            (Coordinates.read out.2.1.2.2 (4 * r + 2),
              Coordinates.read out.2.1.2.2 (4 * r + 3)))) = allEm[r]'hr := by
    intro k
    induction k with
    | zero =>
      intro kk0 mark raw hkk0 _ _ hrl hprev
      have hkkL : kk0 = L := by omega
      subst hkkL
      have htakeFr : (List.finRange L).take L = List.finRange L :=
        List.take_of_length_le (by simp)
      simp only [htakeFr] at hprev
      exact ⟨hrl, hprev⟩
    | succ k ih =>
      intro kk0 mark raw hkk0 hml hmbnd hrl hprev
      simp only [Countdown.run, ↓reduceIte]
      have hkkLt : kk0 < L := by omega
      obtain ⟨_, hbnd, hmem⟩ := hcuts ⟨kk0, hkkLt⟩
      have hmprev : ∀ u < I.n + I.m, Coordinates.read mark u < kk0 + 1 := fun u hu =>
        Nat.lt_succ_of_le (hmbnd u hu)
      obtain ⟨hm1l, hm1le, hm1iff⟩ := markOnlyStep_spec cutEnds cutVerts kk0 (kk0 + 1)
        (c.cuts.get ⟨kk0, hkkLt⟩) hbnd hmem mark hml hmprev
      set mark1 := (List.range (rowLen cutEnds cutVerts kk0)).foldl
        (markOnlyStep ((segStart cutEnds kk0, rowLen cutEnds cutVerts kk0, kk0 + 1), cutVerts)) mark
      have hptr0 : Coordinates.read pref.1 kk0 =
          (((List.finRange L).take kk0).flatMap
            (cutEmitList c nG incEnds incFlat cutEnds cutVerts)).length := by
        rw [hpstart kk0 (by omega), hsum_deg kk0 hkkLt.le]
      have hW0 : Coordinates.read cutW kk0 = cutWeightNat I flows slacks (c.cuts.get ⟨kk0, hkkLt⟩) :=
        hW ⟨kk0, hkkLt⟩
      set prefEm := ((List.finRange L).take kk0).flatMap
        (cutEmitList c nG incEnds incFlat cutEnds cutVerts)
      set em0 := cutEmitList c nG incEnds incFlat cutEnds cutVerts ⟨kk0, hkkLt⟩
      have htake_next : ((List.finRange L).take (kk0 + 1)).flatMap
          (cutEmitList c nG incEnds incFlat cutEnds cutVerts) = prefEm ++ em0 := by
        rw [List.take_succ_eq_append_getElem (by simp [hkkLt]), List.flatMap_append,
          List.flatMap_singleton]
        simp [prefEm, em0]
      have hcap0 : 4 * (prefEm.length + em0.length) ≤ raw.length := by
        rw [hrl, htot_eq]
        have hsub : (List.finRange L).take (kk0 + 1) ++ (List.finRange L).drop (kk0 + 1) =
            List.finRange L := List.take_append_drop _ _
        have hle := congrArg (fun l => (l.flatMap
          (cutEmitList c nG incEnds incFlat cutEnds cutVerts)).length) hsub
        rw [List.flatMap_append, List.length_append, htake_next, List.length_append] at hle
        omega
      obtain ⟨_, hrl1, hout1, hget1, hro1⟩ :=
        scan2_spec c S nG hS_pos edges incEnds incFlat flows slacks cutEnds cutVerts mark1 raw
          ⟨kk0, hkkLt⟩ prefEm.length hedges hinc hflow hslack hM hcuts hm1iff hcap0
      unfold pass2Step
      dsimp only [ro2]
      rw [hptr0, hW0]
      have hmkEq : (Countdown.output (fun z : Scan2State => z.1) (fun _ => 0) scan2Step
          (rowLen cutEnds cutVerts kk0, (segStart cutEnds kk0, kk0,
            cutWeightNat I flows slacks (c.cuts.get ⟨kk0, hkkLt⟩), prefEm.length, raw),
            ((I.n, I.m, nG), edges, (incEnds, incFlat), (flows, slacks), cutVerts, mark1))).2.2.2.2.2.2.2 =
          mark1 := congrArg (fun z => z.2.2.2.2.2) hro1
      rw [hmkEq]
      apply ih (kk0 + 1) mark1 _ (by omega) hm1l hm1le (hrl1.trans hrl)
      intro r hr
      simp only [htake_next] at hr ⊢
      rw [List.length_append] at hr
      by_cases hr0 : r < prefEm.length
      · rw [hout1 _ (by omega), hout1 _ (by omega), hout1 _ (by omega), hout1 _ (by omega),
          hprev r hr0, List.getElem_append_left hr0]
      · have hr' : r - prefEm.length < em0.length := by omega
        have heq : prefEm.length + (r - prefEm.length) = r := by omega
        have hg := hget1 (r - prefEm.length) hr'
        rw [heq] at hg
        rw [hg, List.getElem_append_right (by omega)]
  obtain ⟨_, hget_all⟩ := hp2 L 0 (zeroNatList (I.n + I.m)) (zeroNatList (4 * tot))
    (Nat.zero_add L) (by simp [zeroNatList])
    (fun u _ => by simp [Coordinates.read, zeroNatList])
    (by simp [zeroNatList]) (fun r hr => by simp at hr)
  refine ⟨rfl, rfl, hGl, hcutG, ?_⟩
  apply List.ext_getElem
  · simp [unpackTagged, htot_eq]
  · intro r hr1 hr2
    simp only [unpackTagged, List.getElem_map, List.getElem_range]
    exact hget_all r hr2

/-! ## Step 4: Double bucketing (`buildCuts`) specification -/

/-- Exact canonical row list of cut entries for coordinate `a < 2*m` (sorted by `kk`). -/
def expectedCutRow {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (a : ℕ) : List (ℕ × Parts) :=
  ((List.finRange c.cuts.length).filter fun kk => decide (cutEntryNz c kk a)).map fun kk =>
    (kk.val, cutEntryVal c nG kk a)

/-- Exact canonical column list of cut entries for cut `kk < L` (sorted by `a < 2*m`). -/
def expectedCutCol {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (nG : ℕ) (kk : Fin c.cuts.length) : List (ℕ × Parts) :=
  ((List.finRange (2 * I.m)).filter fun a => decide (cutEntryNz c kk a.val)).map fun a =>
    (a.val, cutEntryVal c nG kk a.val)

private theorem expandRowFold_spec (twoM : ℕ) (ends : List ℕ) (flat : List (ℕ × Parts))
    (hLen : ends.length = twoM)
    (hMono : ∀ a < twoM, Segments.start (ends, flat) a ≤ Coordinates.read ends a)
    (hEnd : ∀ a < twoM, Coordinates.read ends a ≤ flat.length)
    (hLast : twoM = 0 ∧ flat.length = 0 ∨
      0 < twoM ∧ Coordinates.read ends (twoM - 1) = flat.length) :
    let out := ((List.range (twoM + flat.length)).foldl
      (expandRowStep (twoM, ends, flat)) (0, 0, zeroNatList (4 * flat.length))).2.2
    unpackTagged flat.length out =
      (List.finRange twoM).flatMap fun a =>
        (Segments.slice (ends, flat) a.val).map fun e => (e.1, (a.val, e.2)) := by
  set expected := (List.finRange twoM).flatMap fun a =>
    (Segments.slice (ends, flat) a.val).map fun e => (e.1, (a.val, e.2))
  have hprefix_len : ∀ a ≤ twoM,
      (((List.finRange twoM).take a).flatMap fun i =>
        (Segments.slice (ends, flat) i.val).map fun e => (e.1, (i.val, e.2))).length =
      if a = 0 then 0 else Coordinates.read ends (a - 1) := by
    intro a ha
    induction a with
    | zero => simp
    | succ a ih =>
      have ha' : a < twoM := Nat.lt_of_succ_le ha
      rw [List.take_succ_eq_append_getElem (by simp [ha']), List.flatMap_append,
        List.length_append, List.flatMap_singleton, List.length_map, ih ha'.le]
      simp only [List.getElem_finRange, Fin.val_cast, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      rw [slice_length_gen]
      have hst : Segments.start (ends, flat) a = if a = 0 then 0 else Coordinates.read ends (a - 1) := rfl
      have hm := hMono a ha'
      have he := hEnd a ha'
      rw [hst] at hm ⊢
      omega
  have hexp_len : expected.length = flat.length := by
    have h := hprefix_len twoM le_rfl
    have htk : (List.finRange twoM).take twoM = List.finRange twoM :=
      List.take_of_length_le (by simp)
    rw [htk] at h
    rw [show expected.length = _ from h]
    rcases hLast with ⟨h0, hf0⟩ | ⟨hp, hlast⟩
    · simp [h0, hf0]
    · rw [if_neg (Nat.ne_of_gt hp), hlast]
  have hfold : ∀ k ≤ twoM + flat.length,
      let st := (List.range k).foldl (expandRowStep (twoM, ends, flat))
        (0, 0, zeroNatList (4 * flat.length))
      st.1 + st.2.1 = k ∧
      st.1 ≤ twoM ∧
      st.2.1 ≤ flat.length ∧
      (st.1 < twoM → Segments.start (ends, flat) st.1 ≤ st.2.1 ∧
        st.2.1 ≤ Coordinates.read ends st.1) ∧
      (st.1 = twoM → st.2.1 = flat.length) ∧
      st.2.2.length = 4 * flat.length ∧
      ∀ r (hr : r < expected.length), r < st.2.1 →
        (Coordinates.read st.2.2 (4 * r),
          (Coordinates.read st.2.2 (4 * r + 1),
            (Coordinates.read st.2.2 (4 * r + 2), Coordinates.read st.2.2 (4 * r + 3)))) =
        expected[r]'hr := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [List.range_zero, List.foldl_nil]
      refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun h => ⟨Nat.zero_le _, Nat.zero_le _⟩,
        fun h => ?_, by simp [zeroNatList], fun r _ hr => by omega⟩
      rcases hLast with ⟨_, hf0⟩ | ⟨hp, _⟩
      · exact hf0.symm
      · omega
    | succ k ih =>
      obtain ⟨hsum, ha_le, hpos_le, hwin, hdone, hlen_r, hget⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (expandRowStep (twoM, ends, flat))
        (0, 0, zeroNatList (4 * flat.length))
      unfold expandRowStep
      dsimp only
      by_cases hcond : cur.1 < twoM ∧ cur.2.1 = Coordinates.read ends cur.1
      · rw [if_pos hcond]
        dsimp only
        refine ⟨by omega, by omega, hpos_le, fun hlt => ?_, fun heq => ?_, hlen_r, hget⟩
        · have hst : Segments.start (ends, flat) (cur.1 + 1) = Coordinates.read ends cur.1 := rfl
          rw [hst, ← hcond.2]
          exact ⟨le_rfl, hcond.2 ▸ hst ▸ hMono (cur.1 + 1) hlt⟩
        · rcases hLast with ⟨h0, _⟩ | ⟨hp, hlast⟩
          · omega
          · rw [hcond.2, show cur.1 = twoM - 1 by omega, hlast]
      · rw [if_neg hcond]
        dsimp only
        have ha_lt : cur.1 < twoM := by
          by_contra h
          have heq : cur.1 = twoM := by omega
          have := hdone heq
          omega
        obtain ⟨hst_le, hend_le⟩ := hwin ha_lt
        have hpos_lt : cur.2.1 < Coordinates.read ends cur.1 := by omega
        have hpos_fl : cur.2.1 < flat.length := lt_of_lt_of_le hpos_lt (hEnd cur.1 ha_lt)
        set e := Coordinates.read flat cur.2.1
        have hfit : 4 * cur.2.1 + 3 < cur.2.2.length := by omega
        obtain ⟨hl', hpres', hwr'⟩ := write_tagged_eq cur.2.2 cur.2.1 (e.1, (cur.1, e.2)) hfit
        -- Show `expected[cur.2.1] = (e.1, (cur.1, e.2))`
        have hexp_at : expected[cur.2.1]'(by omega) = (e.1, (cur.1, e.2)) := by
          set prefL := ((List.finRange twoM).take cur.1).flatMap fun i =>
            (Segments.slice (ends, flat) i.val).map fun e => (e.1, (i.val, e.2))
          set curL := (Segments.slice (ends, flat) cur.1).map fun e => (e.1, (cur.1, e.2))
          set restL := ((List.finRange twoM).drop (cur.1 + 1)).flatMap fun i =>
            (Segments.slice (ends, flat) i.val).map fun e => (e.1, (i.val, e.2))
          have hsplit : expected = prefL ++ curL ++ restL := by
            unfold expected
            have hfr : List.finRange twoM = (List.finRange twoM).take cur.1 ++
                [⟨cur.1, ha_lt⟩] ++ (List.finRange twoM).drop (cur.1 + 1) := by
              conv_lhs =>
                rw [← List.take_append_drop (cur.1 + 1) (List.finRange twoM),
                  List.take_succ_eq_append_getElem (by simp [ha_lt])]
              simp
            conv_lhs => rw [hfr]
            simp [prefL, curL, restL, List.flatMap_append]
          have hpref_len : prefL.length = Segments.start (ends, flat) cur.1 := by
            rw [hprefix_len cur.1 ha_lt.le]; rfl
          have hcur_len : curL.length = Coordinates.read ends cur.1 - Segments.start (ends, flat) cur.1 := by
            rw [List.length_map, slice_length_gen]
            have he := hEnd cur.1 ha_lt
            omega
          have hidx_lt : cur.2.1 - prefL.length < curL.length := by omega
          have hget_exp : (prefL ++ curL ++ restL)[cur.2.1]'(by rw [← hsplit]; omega) =
              curL[cur.2.1 - prefL.length]'hidx_lt := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          have hget_cur : curL[cur.2.1 - prefL.length]'hidx_lt = (e.1, (cur.1, e.2)) := by
            simp only [curL, List.getElem_map]
            have hslice : (Segments.slice (ends, flat) cur.1)[cur.2.1 - prefL.length]'(by
                simpa [curL] using hidx_lt) = e := by
              simp only [Segments.slice, List.getElem_take, List.getElem_drop, hpref_len]
              have hadd : Segments.start (ends, flat) cur.1 +
                  (cur.2.1 - Segments.start (ends, flat) cur.1) = cur.2.1 := by omega
              simp only [e, Coordinates.read, List.getElem?_eq_getElem hpos_fl, Option.getD_some, hadd]
            rw [hslice]
          simp only [hsplit] at hget_exp ⊢
          exact hget_exp.trans hget_cur
        refine ⟨by omega, ha_lt.le, by omega, fun _ => ⟨by omega, by omega⟩, fun h => by omega,
          hl'.trans hlen_r, fun r hr hlt => ?_⟩
        by_cases hr0 : r < cur.2.1
        · rw [hpres' _ (by omega), hpres' _ (by omega), hpres' _ (by omega), hpres' _ (by omega),
            hget r hr hr0]
        · have hreq : r = cur.2.1 := by omega
          subst hreq
          rw [hwr', hexp_at]
  obtain ⟨hsum, ha_le, hpos_le, _, _, hlen_r, hget⟩ := hfold (twoM + flat.length) le_rfl
  have hpos_eq : ((List.range (twoM + flat.length)).foldl (expandRowStep (twoM, ends, flat))
      (0, 0, zeroNatList (4 * flat.length))).2.1 = flat.length := by omega
  apply List.ext_getElem
  · simp [unpackTagged, hexp_len]
  · intro r hr1 hr2
    simp only [unpackTagged, List.getElem_map, List.getElem_range]
    exact hget r hr2 (by rw [hpos_eq]; simpa [unpackTagged] using hr1)

private theorem cutStatsFold_spec (L nG : ℕ) (ends : List ℕ) (flat : List (ℕ × Parts))
    (hLen : ends.length = L)
    (hMono : ∀ k < L, Segments.start (ends, flat) k ≤ Coordinates.read ends k)
    (hEnd : ∀ k < L, Coordinates.read ends k ≤ flat.length)
    (hLast : L = 0 ∧ flat.length = 0 ∨ 0 < L ∧ Coordinates.read ends (L - 1) = flat.length) :
    let out := (List.range (L + flat.length)).foldl
      (cutStatsStep ((L, nG), ends, flat)) (0, 0, 0, zeroNatList L, zeroNatList L)
    out.2.2.2.1.length = L ∧ out.2.2.2.2.length = L ∧
    (∀ k < L, Coordinates.read out.2.2.2.1 k =
      ((Segments.slice (ends, flat) k).map fun e => valMag e.2).sum) ∧
    (∀ k < L, Coordinates.read out.2.2.2.2 k =
      nG * ((Segments.slice (ends, flat) k).map fun e => valMag e.2).sum) := by
  have hfold : ∀ t ≤ L + flat.length,
      let st := (List.range t).foldl (cutStatsStep ((L, nG), ends, flat))
        (0, 0, 0, zeroNatList L, zeroNatList L)
      st.1 + st.2.1 = t ∧
      st.1 ≤ L ∧
      st.2.1 ≤ flat.length ∧
      (st.1 < L → Segments.start (ends, flat) st.1 ≤ st.2.1 ∧
        st.2.1 ≤ Coordinates.read ends st.1 ∧
        st.2.2.1 = (((Segments.slice (ends, flat) st.1).take
          (st.2.1 - Segments.start (ends, flat) st.1)).map fun e => valMag e.2).sum) ∧
      (st.1 = L → st.2.1 = flat.length) ∧
      st.2.2.2.1.length = L ∧ st.2.2.2.2.length = L ∧
      (∀ k < st.1,
        Coordinates.read st.2.2.2.1 k =
          ((Segments.slice (ends, flat) k).map fun e => valMag e.2).sum ∧
        Coordinates.read st.2.2.2.2 k =
          nG * ((Segments.slice (ends, flat) k).map fun e => valMag e.2).sum) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only [List.range_zero, List.foldl_nil]
      refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩,
        fun h => ?_, by simp [zeroNatList], by simp [zeroNatList], fun _ hk => by omega⟩
      rcases hLast with ⟨_, hf0⟩ | ⟨hp, _⟩
      · exact hf0.symm
      · omega
    | succ t ih =>
      obtain ⟨hsum, hk_le, hpos_le, hwin, hdone, hl1, hl2, hprev⟩ := ih (Nat.le_of_succ_le ht)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl (cutStatsStep ((L, nG), ends, flat))
        (0, 0, 0, zeroNatList L, zeroNatList L)
      unfold cutStatsStep
      dsimp only
      by_cases hcond : cur.1 < L ∧ cur.2.1 = Coordinates.read ends cur.1
      · rw [if_pos hcond]
        dsimp only
        obtain ⟨hst_le, _, hacc⟩ := hwin hcond.1
        have hlen_sl : (Segments.slice (ends, flat) cur.1).length =
            Coordinates.read ends cur.1 - Segments.start (ends, flat) cur.1 := by
          rw [slice_length_gen]
          have he := hEnd cur.1 hcond.1
          omega
        have hacc_full : cur.2.2.1 = ((Segments.slice (ends, flat) cur.1).map fun e => valMag e.2).sum := by
          rw [hacc, hcond.2, ← hlen_sl, List.take_length]
        refine ⟨by omega, by omega, hpos_le, fun hlt => ?_, fun heq => ?_,
          by simp [hl1], by simp [hl2], fun k hk => ?_⟩
        · have hst : Segments.start (ends, flat) (cur.1 + 1) = Coordinates.read ends cur.1 := rfl
          rw [hst, ← hcond.2]
          exact ⟨le_rfl, hcond.2 ▸ hst ▸ hMono (cur.1 + 1) hlt, by simp⟩
        · rcases hLast with ⟨h0, _⟩ | ⟨hp, hlast⟩
          · omega
          · rw [hcond.2, show cur.1 = L - 1 by omega, hlast]
        · by_cases heq : k = cur.1
          · subst heq
            simp [Coordinates.read, List.getElem?_set_self (by omega : cur.1 < cur.2.2.2.1.length),
              List.getElem?_set_self (by omega : cur.1 < cur.2.2.2.2.length), hacc_full]
          · have hne : cur.1 ≠ k := Ne.symm heq
            rw [Coordinates.read, List.getElem?_set_ne hne, Coordinates.read, List.getElem?_set_ne hne]
            exact hprev k (by omega)
      · rw [if_neg hcond]
        dsimp only
        have hk_lt : cur.1 < L := by
          by_contra h
          have heq : cur.1 = L := by omega
          have hpos_eq := hdone heq
          omega
        obtain ⟨hst_le, hend_le, hacc⟩ := hwin hk_lt
        have hpos_lt : cur.2.1 < Coordinates.read ends cur.1 := by omega
        have hpos_fl : cur.2.1 < flat.length := lt_of_lt_of_le hpos_lt (hEnd cur.1 hk_lt)
        refine ⟨by omega, hk_lt.le, by omega, fun _ => ⟨by omega, by omega, ?_⟩,
          fun h => by omega, hl1, hl2, hprev⟩
        have hsub : cur.2.1 + 1 - Segments.start (ends, flat) cur.1 =
            (cur.2.1 - Segments.start (ends, flat) cur.1) + 1 := by omega
        have hlt_sl : cur.2.1 - Segments.start (ends, flat) cur.1 <
            (Segments.slice (ends, flat) cur.1).length := by
          rw [slice_length_gen]
          have he := hEnd cur.1 hk_lt
          omega
        rw [hsub, List.take_succ_eq_append_getElem hlt_sl, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ← hacc]
        congr 1
        have hget_sl : (Segments.slice (ends, flat) cur.1)[cur.2.1 - Segments.start (ends, flat) cur.1]'hlt_sl =
            Coordinates.read flat cur.2.1 := by
          simp only [Segments.slice, List.getElem_take, List.getElem_drop]
          have hadd : Segments.start (ends, flat) cur.1 +
              (cur.2.1 - Segments.start (ends, flat) cur.1) = cur.2.1 := by omega
          simp only [Coordinates.read, List.getElem?_eq_getElem hpos_fl, Option.getD_some, hadd]
        rw [hget_sl]
  obtain ⟨hsum, hk_le, hpos_le, _, _, hl1, hl2, hprev⟩ := hfold (L + flat.length) le_rfl
  have hk_eq : ((List.range (L + flat.length)).foldl (cutStatsStep ((L, nG), ends, flat))
      (0, 0, 0, zeroNatList L, zeroNatList L)).1 = L := by omega
  rw [hk_eq] at hprev
  exact ⟨hl1, hl2, fun k hk => (hprev k hk).1, fun k hk => (hprev k hk).2⟩

private theorem prefixEnds_props (counts : List ℕ) (B : ℕ) (hLen : counts.length = B)
    (flat : List (ℕ × Parts)) (hSum : counts.sum = flat.length) :
    let ends := Segments.prefixEnds 0 counts
    ends.length = B ∧
    (∀ a < B, Segments.start (ends, flat) a ≤ Coordinates.read ends a) ∧
    (∀ a < B, Coordinates.read ends a ≤ flat.length) ∧
    (B = 0 ∧ flat.length = 0 ∨ 0 < B ∧ Coordinates.read ends (B - 1) = flat.length) := by
  have hpe_get : ∀ (base : ℕ) (cs : List ℕ) (i : ℕ) (hi : i < cs.length),
      (Segments.prefixEnds base cs)[i]? = some (base + (cs.take (i + 1)).sum) := by
    intro base cs
    induction cs generalizing base with
    | nil => intro i hi; simp at hi
    | cons c rest ih =>
      intro i hi
      cases i with
      | zero => simp [Segments.prefixEnds, Kernel.scanResult]
      | succ i =>
        have hi' : i < rest.length := by simpa using hi
        simpa [Segments.prefixEnds, Kernel.scanResult, Nat.add_assoc] using ih (base + c) i hi'
  have hpe_len : ∀ (base : ℕ) (cs : List ℕ), (Segments.prefixEnds base cs).length = cs.length := by
    intro base cs
    induction cs generalizing base with
    | nil => rfl
    | cons c rest ih =>
      simp only [Segments.prefixEnds, Kernel.scanResult, List.length_cons]
      exact congrArg Nat.succ (ih (base + c))
  have hread : ∀ a < B, Coordinates.read (Segments.prefixEnds 0 counts) a =
      (counts.take (a + 1)).sum := by
    intro a ha
    simp [Coordinates.read, hpe_get 0 counts a (by omega)]
  refine ⟨by rw [hpe_len, hLen], fun a ha => ?_, fun a ha => ?_, ?_⟩
  · cases a with
    | zero => simp [Segments.start]
    | succ a =>
      have hst : Segments.start (Segments.prefixEnds 0 counts, flat) (a + 1) =
          Coordinates.read (Segments.prefixEnds 0 counts) a := rfl
      rw [hst, hread a (by omega), hread (a + 1) ha,
        List.take_succ_eq_append_getElem (by omega : a + 1 < counts.length), List.sum_append]
      omega
  · rw [hread a ha, ← hSum]
    have hsp := List.take_append_drop (a + 1) counts
    have := congrArg List.sum hsp
    rw [List.sum_append] at this; omega
  · by_cases hB : B = 0
    · left; refine ⟨hB, ?_⟩
      have hc0 : counts = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hc0] at hSum; exact hSum.symm
    · right; refine ⟨by omega, ?_⟩
      rw [hread (B - 1) (by omega), show B - 1 + 1 = counts.length by omega, List.take_length, hSum]

private theorem sum_bucketEntries_counts (B : ℕ) (xs : List Bucket.Tagged)
    (hB : ∀ e ∈ xs, e.1 < B) :
    (Bucket.bucketEntries B xs).1.sum = xs.length := by
  obtain ⟨hcL, _, _, hcR, _, _⟩ := Bucket.bucketEntries_spec B xs hB
  have hmap : (List.range B).map (fun b => Coordinates.read (Bucket.bucketEntries B xs).1 b) =
      (Bucket.bucketEntries B xs).1 := by
    apply List.ext_getElem
    · simp [hcL]
    · intro i hi _
      simp [Coordinates.read,
        List.getElem?_eq_getElem (by omega : i < (Bucket.bucketEntries B xs).1.length)]
  rw [← hmap]
  have hcongr : (List.range B).map (fun b => Coordinates.read (Bucket.bucketEntries B xs).1 b) =
      (List.range B).map (fun b => (xs.filter fun e => decide (e.1 = b)).length) :=
    List.map_congr_left fun b hb => hcR b (List.mem_range.mp hb)
  rw [hcongr]
  have haux : ∀ (ys : List Bucket.Tagged), (∀ e ∈ ys, e.1 < B) →
      ((List.range B).map fun b => (ys.filter fun e => decide (e.1 = b)).length).sum = ys.length := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons e rest ih =>
      intro hys
      have heB : e.1 < B := hys e (by simp)
      have hrest := ih fun x hx => hys x (by simp [hx])
      have hstep : ((List.range B).map fun b =>
          ((e :: rest).filter fun x => decide (x.1 = b)).length).sum =
          ((List.range B).map fun b => if e.1 = b then 1 else 0).sum +
          ((List.range B).map fun b => (rest.filter fun x => decide (x.1 = b)).length).sum := by
        have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
            (l.map fun b => f b + g b).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
        rw [← hadd]
        congr 1; apply List.map_congr_left; intro b _
        rw [List.filter_cons]
        by_cases h : e.1 = b <;> simp [h, Nat.add_comm]
      have hone : ((List.range B).map fun b => if e.1 = b then 1 else 0).sum = 1 := by
        have hsp : List.range B = List.range e.1 ++ [e.1] ++
            (List.range (B - e.1 - 1)).map (fun t => e.1 + 1 + t) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.getElem_range]
            by_cases h1 : i < e.1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
              simp
            · by_cases h2 : i = e.1
              · subst h2
                rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
                simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_append, List.length_range, List.length_singleton,
                  List.getElem_map, List.getElem_range]
                omega
        rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append]
        have hz1 : ((List.range e.1).map fun b => if e.1 = b then 1 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro y hy
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          have := List.mem_range.mp hb; simp [show e.1 ≠ b by omega]
        have hz2 : (((List.range (B - e.1 - 1)).map fun t => e.1 + 1 + t).map
            fun b => if e.1 = b then 1 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro y hy
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
          simp [show e.1 ≠ e.1 + 1 + t by omega]
        rw [hz1, hz2]; simp
      rw [hstep, hone, hrest, List.length_cons]; omega
  exact haux xs hB

private theorem expectedCutCol_total {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) :
    ((expectedCutCol c nG kk).map fun e => valMag e.2).sum =
      (PriceTable.column c.saddle nG (priceIx c (.inl kk))).2 := by
  unfold expectedCutCol PriceTable.column
  rw [List.map_map]
  dsimp only [Function.comp_def]
  have hsum_fin : (((List.finRange (2 * I.m)).filter fun a => decide (cutEntryNz c kk a.val)).map
      fun a => valMag (cutEntryVal c nG kk a.val)).sum =
      ∑ a : Fin (2 * I.m), valMag (cutEntryVal c nG kk a.val) := by
    have hconv : ∀ (l : List (Fin (2 * I.m))),
        ((l.filter fun a => decide (cutEntryNz c kk a.val)).map
          fun a => valMag (cutEntryVal c nG kk a.val)).sum =
        (l.map fun a => valMag (cutEntryVal c nG kk a.val)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.filter_cons]
        by_cases h : cutEntryNz c kk a.val
        · simp [h, ih]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          have hz : valMag (cutEntryVal c nG kk a.val) = 0 := by
            unfold cutEntryNz at h; unfold cutEntryVal
            by_cases ha1 : a.val < I.m
            · rw [dif_pos ha1] at h ⊢
              have hM0 : c.saddle.M (coordIx c (.inl ⟨a.val, ha1⟩)) (priceIx c (.inl kk)) = 0 :=
                by_contra h
              rw [hM0]; simp [truncateReal, valMag]
            · rw [dif_neg ha1, dif_pos a.isLt] at h ⊢
              have hM0 : c.saddle.M (coordIx c (.inr (.inl ⟨a.val - I.m, by omega⟩)))
                  (priceIx c (.inl kk)) = 0 := by_contra h
              rw [hM0]; simp [truncateReal, valMag]
          omega
    rw [hconv (List.finRange (2 * I.m)), ← List.ofFn_eq_map]
    exact List.sum_ofFn
  rw [hsum_fin]
  have hsumN : (∑ a : Fin c.saddle.N, magnitude (truncateReal nG (c.saddle.M a (priceIx c (.inl kk))))) =
      (∑ e : Fin I.m, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inl e)) (priceIx c (.inl kk))))) +
      (∑ e : Fin I.m, magnitude (truncateReal nG (c.saddle.M (coordIx c (.inr (.inl e))) (priceIx c (.inl kk))))) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective (coordIx c) (coordIx_bijective c))]
    simp only [Equiv.ofBijective_apply, Fintype.sum_sum_type]
    have hload0 : (∑ l : Fin I.J, magnitude (truncateReal nG
        (c.saddle.M (coordIx c (.inr (.inr l))) (priceIx c (.inl kk))))) = 0 := by
      apply Finset.sum_eq_zero; intro l _
      have hM0 := (M_cut_formulas c S hS_pos flows slacks hflow hslack hM kk).2.2 l
      rw [hM0]; simp [truncateReal, magnitude]
    rw [hload0, add_zero]
  rw [hsumN]
  have h2m : 2 * I.m = I.m + I.m := by omega
  rw [← Equiv.sum_comp (finCongr h2m).symm, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro e _
    unfold cutEntryVal
    have hlt : ((finCongr h2m).symm (Fin.castAdd I.m e)).val < I.m := by simp [finCongr]
    rw [dif_pos hlt, valMag_truncateReal]
    congr 2
  · apply Finset.sum_congr rfl; intro e _
    unfold cutEntryVal
    have hge : ¬((finCongr h2m).symm (Fin.natAdd I.m e)).val < I.m := by simp [finCongr]
    have hlt2 : ((finCongr h2m).symm (Fin.natAdd I.m e)).val < 2 * I.m :=
      ((finCongr h2m).symm (Fin.natAdd I.m e)).isLt
    rw [dif_neg hge, dif_pos hlt2, valMag_truncateReal]
    congr 2
    have : (⟨((finCongr h2m).symm (Fin.natAdd I.m e)).val - I.m, by omega⟩ : Fin I.m) = e :=
      Fin.ext (by simp [finCongr])
    rw [this]

private theorem expectedCutCol_weight {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (flows slacks : List ℕ)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (kk : Fin c.cuts.length) :
    nG * ((expectedCutCol c nG kk).map fun e => valMag e.2).sum =
      Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG)
        (priceIx c (.inl kk)) := by
  rw [expectedCutCol_total c S nG hS_pos flows slacks hflow hslack hM kk]
  unfold Seed.weight Seed.weighted Seed.entries PriceTable.column
  dsimp only
  congr 1
  rw [List.map_ofFn, List.sum_ofFn]
  set cols := ColumnMasses.canonicalGrid c.saddle nG
  set j := priceIx c (.inl kk)
  have hdim1 : ∀ l : Fin (cols.len j), Seed.dimension c.saddle (cols.key j l) = 1 := by
    intro l
    have hmem : cols.key j l ∈ originalColumnSupport c.saddle j :=
      ((originalColumnSupport c.saddle j).orderIsoOfFin rfl l).2
    have hmb : c.saddle.mBlock (cols.key j l) j ≠ 0 := by
      simpa [originalColumnSupport] using hmem
    rcases blockIx_cases c (cols.key j l) with ⟨e, he⟩ | ⟨e, he⟩ | ⟨B, hB⟩
    · rw [he.1]; unfold Seed.dimension
      exact (Fintype.card_subtype (fun a => c.saddle.blk a = blockIx c (.inl e))).symm.trans
        (fiber_flow c hblk e).1
    · rw [he.1]; unfold Seed.dimension
      exact (Fintype.card_subtype (fun a => c.saddle.blk a = blockIx c (.inr (.inl e)))).symm.trans
        (fiber_slack c hblk e).1
    · exfalso; apply hmb
      rw [hB.1]; unfold SaddleSystem.mBlock
      apply Finset.sum_eq_zero; intro a ha
      have ha' : c.saddle.blk a = blockIx c (.inr (.inr B)) := (mem_filter.mp ha).2
      obtain ⟨x, rfl⟩ := exists_coordIx c a
      rcases x with e | e | l'
      · rw [hblk] at ha'; exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
      · rw [hblk] at ha'; exact absurd ((blockIx_bijective c).1 ha') (by simp [blkOf])
      · have hM0 := (M_cut_formulas c S hS_pos flows slacks hflow hslack hM kk).2.2 l'
        simp [j, hM0]
  have hsum_supp : (∑ l : Fin (cols.len j), cols.mass j l * Seed.dimension c.saddle (cols.key j l)) =
      ∑ i : Fin c.saddle.q, blockGridMass c.saddle nG i j := by
    have h1 : (∑ l : Fin (cols.len j), cols.mass j l * Seed.dimension c.saddle (cols.key j l)) =
        ∑ l : Fin (cols.len j), blockGridMass c.saddle nG (cols.key j l) j :=
      Finset.sum_congr rfl fun l _ => by rw [hdim1 l, mul_one]; rfl
    rw [h1]
    have hinj : Function.Injective (cols.key j) := (originalColumnKey_ordered c.saddle j).injective
    rw [← Finset.sum_image (f := fun i => blockGridMass c.saddle nG i j) hinj.injOn]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hnot
    have hm0 : c.saddle.mBlock i j = 0 := by
      by_contra hne
      obtain ⟨l, hl⟩ := originalColumnKey_cover c.saddle j i hne
      exact hnot (Finset.mem_image.mpr ⟨l, mem_univ l, hl⟩)
    unfold blockGridMass
    apply Finset.sum_eq_zero; intro a ha
    have ha0 : c.saddle.M a j = 0 := by
      have hle : |c.saddle.M a j| ≤ c.saddle.mBlock i j := by
        unfold SaddleSystem.mBlock
        exact Finset.single_le_sum (f := fun x => |c.saddle.M x j|) (fun _ _ => abs_nonneg _) ha
      rw [hm0] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    rw [ha0]; simp [truncateReal, magnitude]
  dsimp only [Function.comp_def]
  rw [hsum_supp]
  unfold blockGridMass
  rw [Finset.sum_fiberwise_of_maps_to (g := c.saddle.blk) (fun _ _ => mem_univ _)]

/-- Abstract specification of `bucketAndStats` given the output of `runPasses`. -/
private theorem bucketAndStats_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (S nG : ℕ) (hS_pos : 0 < S)
    (incEnds incFlat flows slacks cutEnds cutVerts : List ℕ)
    (loadRes cutG : List Parts) (cutRaw : List Bucket.Tagged)
    (hinc : ∀ v : Fin I.n, (Segments.slice (incEnds, incFlat) v.val).Nodup ∧
      (∀ e ∈ Segments.slice (incEnds, incFlat) v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice (incEnds, incFlat) v.val ↔ I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (flows.getD e.val 0 : ℝ) / S)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (slacks.getD e.val 0 : ℝ) / S)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice (cutEnds, cutVerts) kk.val).Nodup ∧
      (∀ v ∈ Segments.slice (cutEnds, cutVerts) kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice (cutEnds, cutVerts) kk.val ↔ v ∈ c.cuts.get kk)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hcutRaw_eq : cutRaw = (List.finRange c.cuts.length).flatMap
      (cutEmitList c nG incEnds incFlat cutEnds cutVerts)) :
    let L := c.cuts.length
    let out := bucketAndStats ((I.m, L, nG), loadRes, cutG, cutRaw)
    out.1 = loadRes ∧
    out.2.1.1 = cutG ∧
    out.2.1.2.1.length = L ∧
    out.2.1.2.2.1.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.1 kk.val = (expectedCutCol c nG kk).length) ∧
    (∀ kk : Fin L, Segments.slice (out.2.1.2.2.1, out.2.1.2.2.2.1) kk.val =
      expectedCutCol c nG kk) ∧
    out.2.1.2.2.2.1 = (List.finRange L).flatMap (expectedCutCol c nG) ∧
    out.2.1.2.2.2.2.1.length = L ∧
    out.2.1.2.2.2.2.2.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.2.2.2.1 kk.val =
      (PriceTable.column c.saddle nG (priceIx c (.inl kk))).2) ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.2.2.2.2 kk.val =
      Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG)
        (priceIx c (.inl kk))) ∧
    out.2.2.1.length = 2 * I.m ∧
    (∀ a < 2 * I.m, Segments.slice out.2.2 a = expectedCutRow c nG a) ∧
    (∀ a < 2 * I.m, Segments.start out.2.2 a ≤ Coordinates.read out.2.2.1 a ∧
      Coordinates.read out.2.2.1 a ≤ out.2.2.2.length) ∧
    (2 * I.m = 0 ∧ out.2.2.2.length = 0 ∨
      0 < 2 * I.m ∧ Coordinates.read out.2.2.1 (2 * I.m - 1) = out.2.2.2.length) := by
  intro L
  unfold bucketAndStats bucketColsAndStats expandRowRaw
  dsimp only
  have hcutRaw_B : ∀ e ∈ cutRaw, e.1 < 2 * I.m := by
    intro e he
    rw [hcutRaw_eq, List.mem_flatMap] at he
    obtain ⟨kk, _, hkk⟩ := he
    exact ((cutEmitList_spec c S nG hS_pos incEnds incFlat flows slacks cutEnds cutVerts
      hinc hflow hslack hM hcuts kk).2.2.1 e hkk).1
  obtain ⟨hrcLen, hreLen, hrfLen, hrcRead, hrePref, hrowSlice⟩ :=
    Bucket.bucketEntries_spec (2 * I.m) cutRaw hcutRaw_B
  set rowBkt := Bucket.bucketEntries (2 * I.m) cutRaw
  -- Every row slice equals `expectedCutRow c nG a`
  have hrow_exp : ∀ a < 2 * I.m, Segments.slice (rowBkt.2.1, rowBkt.2.2) a =
      expectedCutRow c nG a := by
    intro a ha
    rw [hrowSlice a ha, hcutRaw_eq, List.filter_flatMap, List.map_flatMap]
    unfold expectedCutRow
    have hstep : ∀ kk : Fin L,
        ((cutEmitList c nG incEnds incFlat cutEnds cutVerts kk).filter
          fun e => decide (e.1 = a)).map Prod.snd =
        if cutEntryNz c kk a then [(kk.val, cutEntryVal c nG kk a)] else [] := by
      intro kk
      obtain ⟨_, hnd, hsh, hnz⟩ := cutEmitList_spec c S nG hS_pos incEnds incFlat flows slacks
        cutEnds cutVerts hinc hflow hslack hM hcuts kk
      set em := cutEmitList c nG incEnds incFlat cutEnds cutVerts kk
      by_cases h : cutEntryNz c kk a
      · rw [if_pos h]
        obtain ⟨e0, he0, he01⟩ := (hnz a ha).mpr h
        have hfilt_len : (em.filter fun e => decide (e.1 = a)).length = 1 := by
          have hle1 : (em.filter fun e => decide (e.1 = a)).length ≤ 1 := by
            have hcnt : List.count a (em.map Prod.fst) ≤ 1 :=
              List.nodup_iff_count_le_one.mp hnd a
            have hceq : (em.filter fun e => decide (e.1 = a)).length =
                List.count a (em.map Prod.fst) := by
              rw [List.count_eq_length_filter, List.filter_map, List.length_map]
              congr 1
            omega
          have hge1 : 1 ≤ (em.filter fun e => decide (e.1 = a)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨he0, by simp [he01]⟩)
          omega
        obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp hfilt_len
        rw [hx0, List.map_singleton]
        have hx0_mem : x0 ∈ em.filter fun e => decide (e.1 = a) := by rw [hx0]; simp
        obtain ⟨hx0_em, hx0_eq⟩ := List.mem_filter.mp hx0_mem
        have hx01 : x0.1 = a := by simpa using hx0_eq
        rw [(hsh x0 hx0_em).2, hx01]
      · rw [if_neg h]
        have hnil : em.filter (fun e => decide (e.1 = a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he hdec
          have he1 : e.1 = a := by simpa using hdec
          exact h ((hnz a ha).mp ⟨e, he, he1⟩)
        rw [hnil]; rfl
    have hfm : ∀ (ks : List (Fin L)),
        (ks.flatMap fun kk =>
          ((cutEmitList c nG incEnds incFlat cutEnds cutVerts kk).filter
            fun e => decide (e.1 = a)).map Prod.snd) =
        (ks.filter fun kk => decide (cutEntryNz c kk a)).map
          fun kk => (kk.val, cutEntryVal c nG kk a) := by
      intro ks
      induction ks with
      | nil => simp
      | cons kk rest ih =>
        rw [List.flatMap_cons, hstep kk, ih, List.filter_cons]
        by_cases h : cutEntryNz c kk a <;> simp [h]
    exact hfm (List.finRange L)
  -- Prefix-ends properties for rowBkt
  have hrcSum : rowBkt.1.sum = rowBkt.2.2.length := by
    rw [hrfLen]; exact sum_bucketEntries_counts (2 * I.m) cutRaw hcutRaw_B
  obtain ⟨_, hrowMono, hrowEnd, hrowLast⟩ :=
    prefixEnds_props rowBkt.1 (2 * I.m) hrcLen rowBkt.2.2 hrcSum
  rw [← hrePref] at hrowMono hrowEnd hrowLast
  -- Tag expansion
  have hexp := expandRowFold_spec (2 * I.m) rowBkt.2.1 rowBkt.2.2 hreLen hrowMono hrowEnd hrowLast
  dsimp only at hexp
  set tagged := unpackTagged rowBkt.2.2.length
    (((List.range (2 * I.m + rowBkt.2.2.length)).foldl
      (expandRowStep (2 * I.m, rowBkt.2.1, rowBkt.2.2))
      (0, 0, zeroNatList (4 * rowBkt.2.2.length))).2.2)
  have htagged_eq : tagged = (List.finRange (2 * I.m)).flatMap fun a =>
      (expectedCutRow c nG a.val).map fun e => (e.1, (a.val, e.2)) := by
    rw [hexp]
    congr 1; funext a; rw [hrow_exp a.val a.isLt]
  have htagged_B : ∀ e ∈ tagged, e.1 < L := by
    intro e he
    rw [htagged_eq, List.mem_flatMap] at he
    obtain ⟨a, _, ha⟩ := he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    unfold expectedCutRow at hp
    obtain ⟨kk, _, rfl⟩ := List.mem_map.mp hp
    exact kk.isLt
  -- Second bucket by `kk < L`
  obtain ⟨hccLen, hceLen, hcfLen, hccRead, hcePref, hcolSlice⟩ :=
    Bucket.bucketEntries_spec L tagged htagged_B
  set colBkt := Bucket.bucketEntries L tagged
  have hcol_exp : ∀ kk : Fin L, Segments.slice (colBkt.2.1, colBkt.2.2) kk.val =
      expectedCutCol c nG kk := by
    intro kk
    rw [hcolSlice kk.val kk.isLt, htagged_eq, List.filter_flatMap, List.map_flatMap]
    unfold expectedCutCol
    have hstep : ∀ a : Fin (2 * I.m),
        (((expectedCutRow c nG a.val).map fun e => (e.1, (a.val, e.2))).filter
          fun e => decide (e.1 = kk.val)).map Prod.snd =
        if cutEntryNz c kk a.val then [(a.val, cutEntryVal c nG kk a.val)] else [] := by
      intro a
      unfold expectedCutRow
      rw [List.map_map, List.filter_map, List.map_map]
      have hfilt : ((List.finRange L).filter fun k => decide (cutEntryNz c k a.val)).filter
          (fun k => decide (k.val = kk.val)) =
          if cutEntryNz c kk a.val then [kk] else [] := by
        rw [List.filter_filter]
        by_cases h : cutEntryNz c kk a.val
        · rw [if_pos h]
          have hpred : (fun k : Fin L =>
              (decide (k.val = kk.val) && decide (cutEntryNz c k a.val))) =
              (fun k : Fin L => decide (k = kk)) := by
            funext k
            by_cases hk : k = kk
            · subst hk; simp [h]
            · have hne : k.val ≠ kk.val := fun he => hk (Fin.ext he)
              simp [hk, hne]
          rw [hpred]
          have hfr : (List.finRange L).filter (fun k => decide (k = kk)) = [kk] := by
            have hnodup : (List.finRange L).Nodup := List.nodup_finRange L
            have hmem : kk ∈ (List.finRange L).filter (fun k => decide (k = kk)) :=
              List.mem_filter.mpr ⟨List.mem_finRange kk, by simp⟩
            have hle : ((List.finRange L).filter (fun k => decide (k = kk))).length ≤ 1 := by
              have hcnt := List.nodup_iff_count_le_one.mp hnodup kk
              rw [List.count_eq_length_filter] at hcnt
              have hpeq : (fun k : Fin L => decide (k = kk)) = (fun x : Fin L => x == kk) := by
                funext x; by_cases h : x = kk <;> simp [h]
              rw [hpeq]; exact hcnt
            have hge := List.length_pos_of_mem hmem
            obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.mp (by omega :
              ((List.finRange L).filter (fun k => decide (k = kk))).length = 1)
            rw [hx0] at hmem
            simp only [List.mem_singleton] at hmem
            subst hmem; exact hx0
          exact hfr
        · rw [if_neg h, List.filter_eq_nil_iff]
          intro k _ hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
          have heq : k = kk := Fin.ext hd.1
          subst heq; exact h hd.2
      change (((List.finRange L).filter fun k => decide (cutEntryNz c k a.val)).filter
        fun k => decide (k.val = kk.val)).map (fun k => (a.val, cutEntryVal c nG k a.val)) = _
      rw [hfilt]
      by_cases h : cutEntryNz c kk a.val <;> simp [h]
    have hfm : ∀ (as : List (Fin (2 * I.m))),
        (as.flatMap fun a =>
          (((expectedCutRow c nG a.val).map fun e => (e.1, (a.val, e.2))).filter
            fun e => decide (e.1 = kk.val)).map Prod.snd) =
        (as.filter fun a => decide (cutEntryNz c kk a.val)).map
          fun a => (a.val, cutEntryVal c nG kk a.val) := by
      intro as
      induction as with
      | nil => simp
      | cons a rest ih =>
        rw [List.flatMap_cons, hstep a, ih, List.filter_cons]
        by_cases h : cutEntryNz c kk a.val <;> simp [h]
    exact hfm (List.finRange (2 * I.m))
  have hcol_cnt : ∀ kk : Fin L, Coordinates.read colBkt.1 kk.val = (expectedCutCol c nG kk).length := by
    intro kk
    rw [← hcol_exp kk, hcolSlice kk.val kk.isLt, List.length_map, hccRead kk.val kk.isLt]
  -- Prefix-ends properties for colBkt and flat concatenation
  have hccSum : colBkt.1.sum = colBkt.2.2.length := by
    rw [hcfLen]; exact sum_bucketEntries_counts L tagged htagged_B
  obtain ⟨_, hcolMono, hcolEnd, hcolLast⟩ :=
    prefixEnds_props colBkt.1 L hccLen colBkt.2.2 hccSum
  rw [← hcePref] at hcolMono hcolEnd hcolLast
  have hcol_flat : colBkt.2.2 = (List.finRange L).flatMap (expectedCutCol c nG) := by
    have hpart : ∀ k ≤ L,
        colBkt.2.2.take (if k = 0 then 0 else Coordinates.read colBkt.2.1 (k - 1)) =
        ((List.finRange L).take k).flatMap (expectedCutCol c nG) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < L := Nat.lt_of_succ_le hk
        rw [List.take_succ_eq_append_getElem (by simp [hk']), List.flatMap_append,
          List.flatMap_singleton]
        simp only [List.getElem_finRange, Fin.cast_mk, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        rw [← ih hk'.le, ← hcol_exp ⟨k, hk'⟩]
        unfold Segments.slice Segments.size
        have hst : Segments.start (colBkt.2.1, colBkt.2.2) k =
            if k = 0 then 0 else Coordinates.read colBkt.2.1 (k - 1) := rfl
        have hsp : Segments.stop (colBkt.2.1, colBkt.2.2) k = Coordinates.read colBkt.2.1 k := rfl
        rw [hst, hsp]
        set s := if k = 0 then 0 else Coordinates.read colBkt.2.1 (k - 1)
        set e := Coordinates.read colBkt.2.1 k
        have hse : s ≤ e := hcolMono k hk'
        have hefl : e ≤ colBkt.2.2.length := hcolEnd k hk'
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          by_cases hi : i < s
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hmin : min s colBkt.2.2.length = s := Nat.min_eq_left (by omega)
            simp only [List.getElem_take, List.getElem_drop, List.length_take, hmin]
            congr 1; omega
    have hL := hpart L le_rfl
    have htkL : (List.finRange L).take L = List.finRange L :=
      List.take_of_length_le (by simp)
    rw [htkL] at hL
    rcases hcolLast with ⟨hL0, hf0⟩ | ⟨hLp, hlast⟩
    · have hnil1 : colBkt.2.2 = [] := List.eq_nil_of_length_eq_zero hf0
      have hfr0 : List.finRange L = [] := List.eq_nil_of_length_eq_zero (by simp [hL0])
      simp [hfr0, hnil1]
    · rw [if_neg (Nat.ne_of_gt hLp), hlast, List.take_length] at hL
      exact hL
  -- Stats fold (cutColTotals & cutWeights)
  obtain ⟨hst1L, hst2L, hst1, hst2⟩ :=
    cutStatsFold_spec L nG colBkt.2.1 colBkt.2.2 hceLen hcolMono hcolEnd hcolLast
  refine ⟨rfl, rfl, hccLen, hceLen, hcol_cnt, hcol_exp, hcol_flat,
    hst1L, hst2L, fun kk => ?_, fun kk => ?_, hreLen, hrow_exp,
    fun a ha => ⟨hrowMono a ha, hrowEnd a ha⟩, hrowLast⟩
  · rw [hst1 kk.val kk.isLt, hcol_exp kk,
      expectedCutCol_total c S nG hS_pos flows slacks hflow hslack hM kk]
  · rw [hst2 kk.val kk.isLt, hcol_exp kk,
      expectedCutCol_weight c S nG hS_pos flows slacks hflow hslack hblk hM kk]

private theorem buildCuts_eq_bucketAndStats (x : CutsIn)
    (h1 : (runPasses (buildResiduals x)).1 = (x.1.2.1, x.2.2.2.2.2.1.length, x.1.2.2.2.2.2.1)) :
    let rp := runPasses (buildResiduals x)
    buildCuts x = bucketAndStats ((x.1.2.1, x.2.2.2.2.2.1.length, x.1.2.2.2.2.2.1),
      rp.2.1, rp.2.2.1, rp.2.2.2) := by
  unfold buildCuts buildCutsKeep
  dsimp only
  change bucketAndStats (runPasses (buildResiduals x)) = _
  rcases hr : runPasses (buildResiduals x) with ⟨a, b, c1, d1⟩
  rw [hr] at h1
  dsimp only at h1
  subst h1
  rfl

/-- Full specification of `Cuts.buildCuts`: exact sorted cut rows, sorted cut columns, totals,
weights, and `cutG`. -/
theorem buildCuts_spec {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
    (c : Call d q overlap) (x : CutsIn)
    (hdims : x.1.1 = I.n ∧ x.1.2.1 = I.m ∧ x.1.2.2.1 = I.J)
    (hD_pos : 0 < x.1.2.2.2.1) (hS_pos : 0 < x.1.2.2.2.2.1)
    (hhN_pos : 0 < x.1.2.2.2.2.2.2.1) (hhD_pos : 0 < x.1.2.2.2.2.2.2.2)
    (hh : c.params.h = (x.1.2.2.2.2.2.2.1 : ℝ) / x.1.2.2.2.2.2.2.2)
    (hedges : x.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hinc : ∀ v : Fin I.n, (Segments.slice x.2.2.1 v.val).Nodup ∧
      (∀ e ∈ Segments.slice x.2.2.1 v.val, e < I.m) ∧
      ∀ e : Fin I.m, e.val ∈ Segments.slice x.2.2.1 v.val ↔ I.G.tail e = v ∨ I.G.head e = v)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (x.2.2.2.1.1.getD e.val 0 : ℝ) / x.1.2.2.2.2.1)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) =
      (x.2.2.2.1.2.1.getD e.val 0 : ℝ) / x.1.2.2.2.2.1)
    (hload : ∀ j : Fin I.J, c.t.X (.inr (.inr j)) =
      (x.2.2.2.1.2.2.getD j.val 0 : ℝ) / x.1.2.2.2.2.1)
    (hdem : ∀ v : Fin I.n, value x.1.2.2.2.1 (x.2.2.2.2.1.1.getD v.val default) = I.shiftedDemand v)
    (hcap : ∀ e : Fin I.m, value x.1.2.2.2.1 (x.2.2.2.2.1.2.1.getD e.val default) = I.cap e)
    (hcoeff : ∀ e : Fin I.m, value x.1.2.2.2.1 (x.2.2.2.2.1.2.2.getD e.val default) = I.coeff e)
    (hcutsLen : x.2.2.2.2.2.1.length = c.cuts.length)
    (hcuts : ∀ kk : Fin c.cuts.length, (Segments.slice x.2.2.2.2.2 kk.val).Nodup ∧
      (∀ v ∈ Segments.slice x.2.2.2.2.2 kk.val, v < I.n + I.m) ∧
      ∀ v : Fin (I.n + I.m), v.val ∈ Segments.slice x.2.2.2.2.2 kk.val ↔ v ∈ c.cuts.get kk)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hM : ∀ a j, c.saddle.M (coordIx c a) (priceIx c j) = c.t.X a * I.AT (colQ I c.t.X c.cuts j) a)
    (hg : ∀ j, c.saddle.g (priceIx c j) =
      (∑ r, colQ I c.t.X c.cuts j r * (I.A c.t.X r - I.rhs r)) / c.params.h) :
    let nG := x.1.2.2.2.2.2.1
    let L := c.cuts.length
    let out := buildCuts x
    -- loadRes
    out.1.length = I.J ∧
    (∀ l : Fin I.J,
      ((Coordinates.read out.1 l.val).1 : ℝ) - ((Coordinates.read out.1 l.val).2 : ℝ) =
        (x.1.2.2.2.2.1 : ℝ) * (x.1.2.2.2.1 : ℝ) *
          (I.A c.t.X (.inr (.inr l)) - I.rhs (.inr (.inr l)))) ∧
    -- cutG
    out.2.1.1.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.1 kk.val =
      truncateReal nG (c.saddle.g (priceIx c (.inl kk)))) ∧
    -- cutColCounts, cutColEnds, cutColFlat
    out.2.1.2.1.length = L ∧
    out.2.1.2.2.1.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.1 kk.val = (expectedCutCol c nG kk).length) ∧
    (∀ kk : Fin L, Segments.slice (out.2.1.2.2.1, out.2.1.2.2.2.1) kk.val =
      expectedCutCol c nG kk) ∧
    out.2.1.2.2.2.1 = (List.finRange L).flatMap (expectedCutCol c nG) ∧
    -- cutColTotals, cutWeights
    out.2.1.2.2.2.2.1.length = L ∧
    out.2.1.2.2.2.2.2.length = L ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.2.2.2.1 kk.val =
      (PriceTable.column c.saddle nG (priceIx c (.inl kk))).2) ∧
    (∀ kk : Fin L, Coordinates.read out.2.1.2.2.2.2.2 kk.val =
      Seed.weight c.saddle nG (ColumnMasses.canonicalGrid c.saddle nG)
        (priceIx c (.inl kk))) ∧
    -- cutRowEnds, cutRowFlat
    out.2.2.1.length = 2 * I.m ∧
    (∀ a < 2 * I.m, Segments.slice out.2.2 a = expectedCutRow c nG a) ∧
    (∀ a < 2 * I.m, Segments.start out.2.2 a ≤ Coordinates.read out.2.2.1 a ∧
      Coordinates.read out.2.2.1 a ≤ out.2.2.2.length) ∧
    (2 * I.m = 0 ∧ out.2.2.2.length = 0 ∨
      0 < 2 * I.m ∧ Coordinates.read out.2.2.1 (2 * I.m - 1) = out.2.2.2.length) := by
  intro nG L
  rcases hdims with ⟨hn, hm, hJ⟩
  have hsr := buildSplitRes_spec c.t.X x.1.2.2.2.1 x.1.2.2.2.2.1 hD_pos hS_pos
    x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.2.1.1 x.2.2.2.2.1.2.1
    hedges hflow hslack hdem hcap
  have hlr := buildLoadRes_spec c.t.X x.1.2.2.2.1 x.1.2.2.2.2.1 hD_pos hS_pos
    x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.2 x.2.2.2.2.1.2.2
    hedges hflow hload hcoeff
  set rpIn := ((I.n, I.m, x.1.2.2.2.1, nG, x.1.2.2.2.2.2.2.1, x.1.2.2.2.2.2.2.2, L), x.2.1, x.2.2.1,
    (x.2.2.2.1.1, x.2.2.2.1.2.1), x.2.2.2.2.2,
    buildSplitRes I.n I.m x.1.2.2.2.1 x.1.2.2.2.2.1 x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.1
      x.2.2.2.2.1.1 x.2.2.2.2.1.2.1,
    buildLoadRes I.J x.1.2.2.2.1 x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.2 x.2.2.2.2.1.2.2)
  have hres_eq : buildResiduals x = rpIn := by
    unfold buildResiduals; dsimp only; rw [hn, hm, hJ, hcutsLen]
  have hrp := runPasses_spec c x.1.2.2.2.1 x.1.2.2.2.2.1 nG x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2
    hD_pos hS_pos hhD_pos hhN_pos hh x.2.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2.1
    x.2.2.2.2.2.1 x.2.2.2.2.2.2
    (buildSplitRes I.n I.m x.1.2.2.2.1 x.1.2.2.2.2.1 x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.1
      x.2.2.2.2.1.1 x.2.2.2.2.1.2.1)
    (buildLoadRes I.J x.1.2.2.2.1 x.2.1 x.2.2.2.1.1 x.2.2.2.1.2.2 x.2.2.2.2.1.2.2)
    hedges hinc hflow hslack hcutsLen hcuts hsr hM hg
  have h1 : (runPasses (buildResiduals x)).1 = (x.1.2.1, x.2.2.2.2.2.1.length, x.1.2.2.2.2.2.1) := by
    rw [hres_eq, hm, hcutsLen]; exact hrp.1
  have hbc := buildCuts_eq_bucketAndStats x h1
  dsimp only at hbc hrp
  rw [hres_eq, hm, hcutsLen] at hbc
  have hbs := bucketAndStats_spec c x.1.2.2.2.2.1 nG hS_pos
    x.2.2.1.1 x.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
    (runPasses rpIn).2.1 (runPasses rpIn).2.2.1 (runPasses rpIn).2.2.2
    hinc hflow hslack hcuts hblk hM hrp.2.2.2.2
  dsimp only at hbs ⊢
  generalize hb : bucketAndStats ((I.m, L, nG), (runPasses rpIn).2.1, (runPasses rpIn).2.2.1,
    (runPasses rpIn).2.2.2) = bOut at hbc hbs
  rw [hbc]
  obtain ⟨hlrEq, hcgEq, hrest⟩ := hbs
  refine ⟨?_, ?_, ?_, ?_, hrest⟩
  · rw [hlrEq, hrp.2.1]; exact hlr.1
  · rw [hlrEq, hrp.2.1]; exact hlr.2
  · rw [hcgEq]; exact hrp.2.2.1
  · rw [hcgEq]; exact hrp.2.2.2.1

end

end BlockFlow.Word.Setup.CutsSweepProof
