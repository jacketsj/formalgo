import Mathlib

/-!
# Odd-edge cycle extraction (helper for task G6)

Ported from the legacy dyadic-rounding proof.
-/

namespace BlockFlow.Gen.BinaryRounding

open Finset

section CycleAux

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Minimal directed multigraph interface used by the cycle extraction proof. -/
structure Network (V E : Type*) where
  tail : E → V
  head : E → V

/-- Oriented incidence of an arc `e` with orientation `dir : Bool` (`true` = forward,
`false` = backward) at vertex `v`. -/
def orientInc {V E : Type*} [DecidableEq V] (G : Network V E) (e : E) (dir : Bool) (v : V) : ℤ :=
  if dir then (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)
  else (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0)

private def ValidWalk {V E : Type*} (G : Network V E) (O : Finset E)
    (vs : List V) (es : List E) (ds : List Bool) : Prop :=
  es.length + 1 = vs.length ∧ ds.length = es.length ∧ es.Nodup ∧ (∀ e ∈ es, e ∈ O) ∧
  ∀ (i : ℕ) (hi : i < es.length) (hv1 : i < vs.length) (hv2 : i + 1 < vs.length)
    (hd : i < ds.length),
    (if ds[i]'hd then G.tail (es[i]'hi) = vs[i]'hv1 ∧ G.head (es[i]'hi) = vs[i + 1]'hv2
     else G.head (es[i]'hi) = vs[i]'hv1 ∧ G.tail (es[i]'hi) = vs[i + 1]'hv2)

/-- Every nonempty edge subset `O` with even undirected degree at every vertex contains a
nonempty oriented simple cycle `C ⊆ O` whose signed incidences sum to `0` at every vertex. -/
theorem exists_odd_cycle [Finite V] (G : Network V E) (O : Finset E)
    (hne : O.Nonempty)
    (heven : ∀ v, Even ((O.filter fun e => G.head e = v).card +
                        (O.filter fun e => G.tail e = v).card)) :
    ∃ (C : Finset E) (dir : E → Bool),
      C.Nonempty ∧ C ⊆ O ∧
      ∀ v, ∑ e ∈ C, orientInc G e (dir e) v = 0 := by
  classical
  -- Step 1: check for a self-loop in `O`
  by_cases hloop : ∃ e ∈ O, G.tail e = G.head e
  · obtain ⟨e, heO, hloopEq⟩ := hloop
    refine ⟨{e}, fun _ => true, Finset.singleton_nonempty e, Finset.singleton_subset_iff.mpr heO,
      fun v => ?_⟩
    rw [Finset.sum_singleton]; simp [orientInc, hloopEq]
  push Not at hloop
  -- Step 2: greedily build an edge-disjoint undirected walk in `O` until a vertex repeats.
  have hextend : ∀ vs es ds (hw : ValidWalk G O vs es ds), vs.Nodup → 1 ≤ es.length →
      ∃ e ∈ O, e ∉ es ∧
        ((G.tail e = vs[es.length]'(by have := hw.1; omega) ∧ True) ∨
         G.head e = vs[es.length]'(by have := hw.1; omega)) := by
    intro vs es ds ⟨hlen, hdlen, hnodupE, hsubO, hstep⟩ hnodupV hpos
    set w := vs[es.length]'(by omega)
    -- Count how many edges in `es` touch `w` (either head or tail)
    have htouch_last : es[es.length - 1]'(by omega) ∈ O ∧
        (G.head (es[es.length - 1]'(by omega)) = w ∨
         G.tail (es[es.length - 1]'(by omega)) = w) := by
      refine ⟨hsubO _ (List.getElem_mem (by omega)), ?_⟩
      have hs := hstep (es.length - 1) (by omega) (by omega) (by omega) (by omega)
      have hidx : es.length - 1 + 1 = es.length := by omega
      cases hdb : ds[es.length - 1]'(by omega)
      · rw [hdb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        right; simpa [hidx, w] using hs.2
      · rw [hdb] at hs; simp only [↓reduceIte] at hs
        left; simpa [hidx, w] using hs.2
    -- Every earlier edge `es[i]` (`i < es.length - 1`) has both endpoints in `vs[0..es.length-1]`,
    -- which are all distinct from `w = vs[es.length]` because `vs.Nodup`!
    have hnotouch_prev : ∀ i (hi : i < es.length - 1),
        G.head (es[i]' (by omega)) ≠ w ∧ G.tail (es[i]'(by omega)) ≠ w := by
      intro i hi
      have hs := hstep i (by omega) (by omega) (by omega) (by omega)
      have hne1 : vs[i]'(by omega) ≠ w := by
        intro heq
        have hfin := List.nodup_iff_injective_getElem.mp hnodupV
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨es.length, by omega⟩) heq
        have : i = es.length := congrArg Fin.val hfin
        omega
      have hne2 : vs[i + 1]'(by omega) ≠ w := by
        intro heq
        have hfin := List.nodup_iff_injective_getElem.mp hnodupV
          (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨es.length, by omega⟩) heq
        have : i + 1 = es.length := congrArg Fin.val hfin
        omega
      cases hdb : ds[i]'(by omega)
      · rw [hdb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        exact ⟨hs.1.symm ▸ hne1, hs.2.symm ▸ hne2⟩
      · rw [hdb] at hs; simp only [↓reduceIte] at hs
        exact ⟨hs.2.symm ▸ hne2, hs.1.symm ▸ hne1⟩
    -- Since `O` has no self-loops, `(O.filter head=w)` and `(O.filter tail=w)` are disjoint,
    -- so `S_w := O.filter (fun e => head e = w ∨ tail e = w)` has even cardinality ≥ 2.
    let Sw := O.filter fun e => G.head e = w ∨ G.tail e = w
    have hSw_card : Sw.card =
        (O.filter fun e => G.head e = w).card + (O.filter fun e => G.tail e = w).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp [Sw, and_or_left]
      · rw [Finset.disjoint_filter]
        intro e heO h1 h2
        exact hloop e heO (h2.trans h1.symm)
    have hSw_even : Even Sw.card := hSw_card ▸ heven w
    set eLast := es[es.length - 1]'(by omega)
    have heLast_in : eLast ∈ Sw := Finset.mem_filter.mpr htouch_last
    have hSw_ge2 : 2 ≤ Sw.card := by
      have hposSw : 0 < Sw.card := Finset.card_pos.mpr ⟨eLast, heLast_in⟩
      obtain ⟨r, hr⟩ := hSw_even
      omega
    have hne_erase : (Sw.erase eLast).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem heLast_in]; omega
    obtain ⟨eNew, heNew⟩ := hne_erase
    have heNew_ne : eNew ≠ eLast := (Finset.mem_erase.mp heNew).1
    have heNew_Sw := Finset.mem_filter.mp (Finset.mem_erase.mp heNew).2
    refine ⟨eNew, heNew_Sw.1, ?_, ?_⟩
    · intro hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      by_cases hil : i = es.length - 1
      · subst hil; exact heNew_ne rfl
      · have hnt := hnotouch_prev i (by omega)
        rcases heNew_Sw.2 with hh | ht
        · exact hnt.1 hh
        · exact hnt.2 ht
    · rcases heNew_Sw.2 with hh | ht
      · exact Or.inr hh
      · exact Or.inl ⟨ht, trivial⟩
  -- Pick a longest vertex-nodup valid walk of length ≥ 1 (bounded by `Fintype.card E + 1`).
  haveI : Fintype V := Fintype.ofFinite V
  obtain ⟨e0, he0O⟩ := hne
  have hbase : ∃ vs es ds, ValidWalk G O vs es ds ∧ vs.Nodup ∧ 1 ≤ es.length := by
    refine ⟨[G.tail e0, G.head e0], [e0], [true],
      ⟨rfl, rfl, List.nodup_singleton e0,
        fun e he => by simp only [List.mem_singleton] at he; subst he; exact he0O, ?_⟩, ?_, le_refl 1⟩
    · intro i hi _ _ _
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp
    · simp [List.nodup_cons, hloop e0 he0O]
  -- Maximize `es.length` over `ValidWalk G O vs es ds ∧ vs.Nodup ∧ 1 ≤ es.length`
  have hmax : ∃ vs es ds, ValidWalk G O vs es ds ∧ vs.Nodup ∧ 1 ≤ es.length ∧
      ∀ vs' es' ds', ValidWalk G O vs' es' ds' → vs'.Nodup → es'.length ≤ es.length := by
    let S := (Finset.range (Fintype.card E + 1)).filter fun m =>
      ∃ vs es ds, ValidWalk G O vs es ds ∧ vs.Nodup ∧ 1 ≤ es.length ∧ es.length = m
    have hSne : S.Nonempty := by
      obtain ⟨vs, es, ds, hw, hnd, h1⟩ := hbase
      refine ⟨es.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, vs, es, ds, hw, hnd, h1, rfl⟩⟩
      have hcard : es.length = es.toFinset.card := (List.toFinset_card_of_nodup hw.2.2.1).symm
      have hle : es.toFinset.card ≤ Fintype.card E := Finset.card_le_univ _
      omega
    obtain ⟨m, hmS, hmMax⟩ := S.exists_max_image id hSne
    obtain ⟨_, vs, es, ds, hw, hnd, h1, hml⟩ := Finset.mem_filter.mp hmS
    refine ⟨vs, es, ds, hw, hnd, h1, fun vs' es' ds' hw' hnd' => ?_⟩
    by_cases hz : es'.length = 0
    · omega
    have hcard' : es'.length = es'.toFinset.card := (List.toFinset_card_of_nodup hw'.2.2.1).symm
    have hle' : es'.toFinset.card ≤ Fintype.card E := Finset.card_le_univ _
    have hm' : es'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), vs', es', ds', hw', hnd', by omega, rfl⟩
    have := hmMax es'.length hm'
    dsimp only [id] at this
    omega
  obtain ⟨vs, es, ds, hw, hndV, h1, hmaxLen⟩ := hmax
  obtain ⟨hlen, hdlen, hndE, hsubO, hstep⟩ := hw
  obtain ⟨eNew, heNewO, heNewNotIn, hinc⟩ := hextend vs es ds ⟨hlen, hdlen, hndE, hsubO, hstep⟩ hndV h1
  -- Orient `eNew` away from `vs[es.length]` to endpoint `uNew`
  let dNew : Bool := decide (G.tail eNew = vs[es.length]'(by omega))
  let uNew : V := if dNew then G.head eNew else G.tail eNew
  have hNewStep : if dNew then G.tail eNew = vs[es.length]'(by omega) ∧ G.head eNew = uNew
      else G.head eNew = vs[es.length]'(by omega) ∧ G.tail eNew = uNew := by
    by_cases ht : G.tail eNew = vs[es.length]'(by omega)
    · simp [dNew, uNew, ht]
    · rcases hinc with ⟨ht', _⟩ | hh
      · exact absurd ht' ht
      · simp [dNew, uNew, ht, hh]
  -- `uNew` MUST already appear in `vs` (otherwise extending the walk contradicts maximality!)
  have huMem : uNew ∈ vs := by
    by_contra huNot
    have hndV' : (vs ++ [uNew]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hndV, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun h => huNot (h ▸ hx)⟩
    have hndE' : (es ++ [eNew]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hndE, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun h => heNewNotIn (h ▸ hx)⟩
    have hw' : ValidWalk G O (vs ++ [uNew]) (es ++ [eNew]) (ds ++ [dNew]) := by
      refine ⟨by simp [hlen], by simp [hdlen], hndE', fun e he => ?_, fun i hi hv1 hv2 hd => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with h | rfl; exact hsubO e h; exact heNewO
      · simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < es.length
        · simp only [List.getElem_append_left hilt,
            List.getElem_append_left (by omega : i < vs.length),
            List.getElem_append_left (by omega : i + 1 < vs.length),
            List.getElem_append_left (by omega : i < ds.length)]
          exact hstep i hilt (by omega) (by omega) (by omega)
        · have hiEq : i = es.length := by omega
          subst hiEq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
            List.getElem_append_left (by omega : es.length < vs.length),
            List.getElem_append_right (by omega : ds.length ≤ es.length),
            show es.length - ds.length = 0 by omega,
            List.getElem_append_right (by omega : vs.length ≤ es.length + 1),
            show es.length + 1 - vs.length = 0 by omega]
          exact hNewStep
    have hle := hmaxLen (vs ++ [uNew]) (es ++ [eNew]) (ds ++ [dNew]) hw' hndV'
    simp at hle
  -- Let `k = vs.idxOf uNew`. Since `vs[es.length] ≠ uNew` (no self-loop), `k < es.length`.
  obtain ⟨k, hk_def⟩ : ∃ k, k = vs.idxOf uNew := ⟨_, rfl⟩
  have hk_lt_vs : k < vs.length := hk_def ▸ List.idxOf_lt_length_of_mem huMem
  have hvk : vs[k]'hk_lt_vs = uNew := by
    have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem huMem)
    simpa [← hk_def] using h
  clear hk_def
  have hk_ne : k ≠ es.length := by
    intro hkeq
    have huEq : vs[es.length]'(by omega) = uNew := by simpa [hkeq] using hvk
    by_cases ht : G.tail eNew = vs[es.length]'(by omega)
    · have huDef : uNew = G.head eNew := by simp [uNew, dNew, ht]
      exact hloop eNew heNewO (ht.trans (huEq.trans huDef))
    · have huDef : uNew = G.tail eNew := by simp [uNew, dNew, ht]
      rcases hinc with ⟨ht', _⟩ | hh
      · exact absurd ht' ht
      · exact hloop eNew heNewO ((huDef.symm.trans huEq.symm).trans hh.symm)
  have hk_lt : k < es.length := by omega
  -- Take the cycle edges: `es.drop k ++ [eNew]` with orientations `ds.drop k ++ [dNew]`!
  let esC := es.drop k ++ [eNew]
  let dsC := ds.drop k ++ [dNew]
  have hesC_len : esC.length = (es.length - k) + 1 := by simp [esC]
  have hdsC_len : dsC.length = esC.length := by simp [esC, dsC, hdlen]
  have hesC_nodup : esC.Nodup := by
    rw [List.nodup_append]
    exact ⟨hndE.drop, List.nodup_singleton _, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      exact fun h => heNewNotIn (h ▸ List.mem_of_mem_drop hx)⟩
  let dir : E → Bool := fun e =>
    if h : e ∈ esC then dsC[esC.idxOf e]'(by rw [hdsC_len]; exact List.idxOf_lt_length_of_mem h)
    else true
  refine ⟨esC.toFinset, dir, ⟨eNew, List.mem_toFinset.mpr (by simp [esC])⟩, fun e he => ?_,
    fun v => ?_⟩
  · have hmem := List.mem_toFinset.mp he
    simp only [esC, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact hsubO e (List.mem_of_mem_drop h1)
    · exact heNewO
  · -- Convert sum over `esC.toFinset` to sum over `Fin esC.length` and telescope!
    have hsum_fin : ∑ e ∈ esC.toFinset, orientInc G e (dir e) v =
        ∑ i : Fin esC.length, orientInc G (esC[i.val]'i.isLt) (dsC[i.val]'(by omega)) v := by
      refine Finset.sum_bij
        (fun e he => (⟨esC.idxOf e, List.idxOf_lt_length_of_mem (List.mem_toFinset.mp he)⟩ :
          Fin esC.length))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a1 ha1 a2 ha2 hidx
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha1))
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp ha2))
        have hval : esC.idxOf a1 = esC.idxOf a2 := congrArg Fin.val hidx
        rw [← h1, ← h2]; congr 1
      · intro b _
        refine ⟨esC[b.val]'b.isLt, List.mem_toFinset.mpr (List.getElem_mem b.isLt), ?_⟩
        have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem b.isLt)
        have hget : esC[esC.idxOf (esC[b.val]'b.isLt)]'hlt = esC[b.val]'b.isLt :=
          List.getElem_idxOf hlt
        exact List.nodup_iff_injective_getElem.mp hesC_nodup
          (a₁ := ⟨esC.idxOf (esC[b.val]'b.isLt), hlt⟩) (a₂ := b) hget
      · intro e he
        have hmem := List.mem_toFinset.mp he
        have hlt := List.idxOf_lt_length_of_mem hmem
        have hget : esC[esC.idxOf e]'hlt = e := List.getElem_idxOf hlt
        simp only [dir, hmem, ↓reduceDIte, hget]
    rw [hsum_fin]
    -- Split off the last term `eNew` and telescope `0 .. es.length - k - 1`
    have htel : ∀ (m : ℕ) (hm : m ≤ es.length - k),
        ∑ i ∈ Finset.range m,
          (if h : i < esC.length then
            orientInc G (esC[i]'h) (dsC[i]'(by omega)) v else 0) =
        (if vs[k + m]'(by omega) = v then (1 : ℤ) else 0) -
        (if vs[k]'(by omega) = v then (1 : ℤ) else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (by omega), dif_pos (by omega)]
        have hm1 : m < (es.drop k).length := by simp; omega
        have hm2 : m < (ds.drop k).length := by simp [hdlen]; omega
        have hm_esC : m < esC.length := by omega
        have hm_dsC : m < dsC.length := by omega
        have he_eq : esC[m]'hm_esC = es[k + m]'(by omega) :=
          (List.getElem_append_left hm1).trans List.getElem_drop
        have hd_eq : dsC[m]'hm_dsC = ds[k + m]'(by omega) :=
          (List.getElem_append_left hm2).trans List.getElem_drop
        rw [he_eq, hd_eq]
        have hs := hstep (k + m) (by omega) (by omega) (by omega) (by omega)
        unfold orientInc
        have hvs_eq : vs[k + (m + 1)]'(by omega) = vs[k + m + 1]'(by omega) := rfl
        rw [hvs_eq]
        cases hdb : ds[k + m]'(by omega)
        · rw [hdb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
          rw [hs.1, hs.2]; ring
        · rw [hdb] at hs; simp only [↓reduceIte] at hs ⊢
          rw [hs.1, hs.2]; ring
    have hconv := Fin.sum_univ_eq_sum_range (fun i =>
      if h : i < esC.length then orientInc G (esC[i]'h) (dsC[i]'(by omega)) v else 0) esC.length
    have hsum_range : ∑ i : Fin esC.length,
        orientInc G (esC[i.val]'i.isLt) (dsC[i.val]'(by omega)) v =
        ∑ i ∈ Finset.range ((es.length - k) + 1),
          (if h : i < esC.length then orientInc G (esC[i]'h) (dsC[i]'(by omega)) v else 0) := by
      rw [← hesC_len, ← hconv]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [hsum_range, Finset.sum_range_succ, htel (es.length - k) (le_refl _), dif_pos (by omega)]
    have he_last : esC[es.length - k]'(by omega) = eNew := by
      simp [esC, List.getElem_append_right (by simp : (es.drop k).length ≤ es.length - k)]
    have hd_last : dsC[es.length - k]'(by omega) = dNew := by
      simp [dsC, List.getElem_append_right (by simp [hdlen] : (ds.drop k).length ≤ es.length - k),
        hdlen]
    have hvs_end : vs[k + (es.length - k)]'(by omega) = vs[es.length]'(by omega) := by
      congr 1; omega
    rw [he_last, hd_last, hvs_end, hvk]
    unfold orientInc
    cases hdb : dNew
    · rw [hdb] at hNewStep; simp only [Bool.false_eq_true, ↓reduceIte] at hNewStep ⊢
      rw [hNewStep.1, hNewStep.2]; ring
    · rw [hdb] at hNewStep; simp only [Bool.true_eq_false, ↓reduceIte, eq_self_iff_true,
        if_true] at hNewStep ⊢
      rw [hNewStep.1, hNewStep.2]; ring

end CycleAux

end BlockFlow.Gen.BinaryRounding

namespace BlockFlow.Gen.BinaryRounding

open Finset

section OddDegree

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Net inflow of an integer edge vector. -/
def netIn (G : Network V E) (N : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if G.head e = v then N e else 0) - (if G.tail e = v then N e else 0))

/-- In an integer flow with even net inflow at `v`, the number of odd-value edges
incident to `v` (counting loops twice) is even. -/
theorem even_odd_degree (G : Network V E) (N : E → ℤ) (v : V)
    (heven : Even (netIn G N v)) :
    Even ((Finset.univ.filter fun e : E => Odd (N e) ∧ G.head e = v).card +
          (Finset.univ.filter fun e : E => Odd (N e) ∧ G.tail e = v).card) := by
  classical
  have hterm_cast : ∀ (h : E → V),
      (∑ e : E, if h e = v then (N e : ZMod 2) else 0) =
        (((Finset.univ.filter fun e : E => Odd (N e) ∧ h e = v).card : ℕ) : ZMod 2) := by
    intro h
    have hcard : (((Finset.univ.filter fun e : E => Odd (N e) ∧ h e = v).card : ℕ) : ZMod 2)
        = ∑ e : E, if Odd (N e) ∧ h e = v then (1 : ZMod 2) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      simp only [Nat.cast_one]
    rw [hcard]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : h e = v
    · by_cases ho : Odd (N e)
      · simp [hh, ho, ho.intCast_zmod_two]
      · have hev : Even (N e) := Int.not_odd_iff_even.mp ho
        simp [hh, ho, hev.intCast_zmod_two]
    · simp [hh]
  have hcast : ((netIn G N v : ℤ) : ZMod 2) =
      (∑ e : E, if G.head e = v then (N e : ZMod 2) else 0) -
      (∑ e : E, if G.tail e = v then (N e : ZMod 2) else 0) := by
    unfold netIn
    push_cast
    rw [Finset.sum_sub_distrib]
  have h0 : ((netIn G N v : ℤ) : ZMod 2) = 0 := by
    rw [ZMod.intCast_eq_zero_iff_even]
    exact heven
  rw [hcast, hterm_cast G.head, hterm_cast G.tail] at h0
  set a : ZMod 2 := (((Finset.univ.filter fun e : E => Odd (N e) ∧ G.head e = v).card : ℕ) : ZMod 2)
  set b : ZMod 2 := (((Finset.univ.filter fun e : E => Odd (N e) ∧ G.tail e = v).card : ℕ) : ZMod 2)
  have hsum0 : a + b = 0 := by
    rw [sub_eq_add_neg] at h0
    rwa [ZMod.neg_eq_self_mod_two b] at h0
  have hcastadd : ((Finset.univ.filter fun e : E => Odd (N e) ∧ G.head e = v).card +
      (Finset.univ.filter fun e : E => Odd (N e) ∧ G.tail e = v).card : ℕ) = a + b := by
    push_cast; rfl
  have hcast0 : (((Finset.univ.filter fun e : E => Odd (N e) ∧ G.head e = v).card +
      (Finset.univ.filter fun e : E => Odd (N e) ∧ G.tail e = v).card : ℕ) : ZMod 2) = 0 := by
    rw [hcastadd]; exact hsum0
  exact ZMod.natCast_eq_zero_iff_even.mp hcast0

end OddDegree

end BlockFlow.Gen.BinaryRounding

namespace BlockFlow.Gen.BinaryRounding

open Finset

section OnePass

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- One binary rounding pass: if all net inflows are even, the flow can be adjusted along
odd-edge cycles to make all entries even, preserving the box bounds and the inflow and not
increasing linear cost. -/
theorem rounding_step (G : Network V E) (L H : E → ℤ) (N : E → ℤ) (c : E → ℤ)
    (hlo : ∀ e, 2 * L e ≤ N e) (hhi : ∀ e, N e ≤ 2 * H e)
    (hin : ∀ v, Even (netIn G N v)) :
    ∃ N' : E → ℤ,
      (∀ e, Even (N' e)) ∧
      (∀ e, 2 * L e ≤ N' e ∧ N' e ≤ 2 * H e) ∧
      netIn G N' = netIn G N ∧
      (∑ e, c e * N' e) ≤ ∑ e, c e * N e := by
  classical
  let Oof : (E → ℤ) → Finset E := fun M => Finset.univ.filter fun e => Odd (M e)
  suffices Hmain : ∀ m (M : E → ℤ),
      (∀ e, 2 * L e ≤ M e) → (∀ e, M e ≤ 2 * H e) →
      (∀ v, Even (netIn G M v)) → (Oof M).card = m →
      ∃ N' : E → ℤ,
        (∀ e, Even (N' e)) ∧
        (∀ e, 2 * L e ≤ N' e ∧ N' e ≤ 2 * H e) ∧
        netIn G N' = netIn G M ∧
        (∑ e, c e * N' e) ≤ ∑ e, c e * M e by
    exact Hmain (Oof N).card N hlo hhi hin rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro M hMlo hMhi hMin hcard
    by_cases hO : Oof M = ∅
    · refine ⟨M, fun e => ?_, fun e => ⟨hMlo e, hMhi e⟩, rfl, le_refl _⟩
      by_contra hno
      have hmem : e ∈ Oof M := by
        simp only [Oof, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Int.not_even_iff_odd.mp hno
      rw [hO] at hmem
      exact Finset.notMem_empty e hmem
    · let O := Oof M
      have hOne : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr hO
      have hevenO : ∀ v, Even ((O.filter fun e => G.head e = v).card +
          (O.filter fun e => G.tail e = v).card) := by
        intro v
        have h := even_odd_degree G M v (hMin v)
        simpa [O, Oof, Finset.filter_filter, Finset.filter_and] using h
      obtain ⟨C, dir, hCne, hCO, hCbal⟩ := exists_odd_cycle G O hOne hevenO
      have hOddC : ∀ e ∈ C, Odd (M e) := fun e he => by
        have hmem : e ∈ O := hCO he
        simpa [O, Oof] using hmem
      let deltaCost : ℤ := ∑ e ∈ C, (if dir e then c e else -c e)
      let flip : Bool := decide (0 < deltaCost)
      let N1 : E → ℤ := fun e =>
        if e ∈ C then (if xor (dir e) flip then M e + 1 else M e - 1) else M e
      have hN1cast : ∀ e, N1 e = M e +
          if e ∈ C then (if xor (dir e) flip then (1 : ℤ) else -1) else 0 := by
        intro e
        simp only [N1]
        split_ifs <;> ring
      have hN1bounds : ∀ e, 2 * L e ≤ N1 e ∧ N1 e ≤ 2 * H e := by
        intro e
        by_cases heC : e ∈ C
        · have hodd := hOddC e heC
          obtain ⟨k, hk⟩ := hodd
          have hlo_e := hMlo e
          have hhi_e := hMhi e
          have hxor : xor (dir e) flip = true ∨ xor (dir e) flip = false := by
            cases xor (dir e) flip <;> simp
          simp only [N1, heC, ↓reduceIte]
          rcases hxor with hx | hx
          · simp only [hx, ↓reduceIte]
            constructor <;> omega
          · simp only [hx, Bool.false_eq_true, ↓reduceIte]
            constructor <;> omega
        · simp only [N1, heC, ↓reduceIte]
          exact ⟨hMlo e, hMhi e⟩
      have hN1inflow : netIn G N1 = netIn G M := by
        funext v
        have hdiff : netIn G N1 v = netIn G M v +
            (if flip then -1 else 1) * ∑ e ∈ C, orientInc G e (dir e) v := by
          unfold netIn
          have hterm : ∀ e : E,
              ((if G.head e = v then N1 e else 0) -
               (if G.tail e = v then N1 e else 0)) =
              ((if G.head e = v then M e else 0) -
               (if G.tail e = v then M e else 0)) +
              if e ∈ C then (if flip then -1 else 1) * orientInc G e (dir e) v else 0 := by
            intro e; rw [hN1cast e]
            by_cases heC : e ∈ C
            · simp only [heC, ↓reduceIte, orientInc]
              cases dir e <;> cases flip <;> simp <;> split_ifs <;> ring
            · simp [heC]
          rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_add_distrib]
          congr 1
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.mul_sum]
        rw [hdiff, hCbal v]
        ring
      have hN1cost : (∑ e, c e * N1 e) ≤ ∑ e, c e * M e := by
        have hcast : ∀ e, c e * N1 e = c e * M e +
            if e ∈ C then (if flip then -1 else 1) * (if dir e then c e else -c e) else 0 := by
          intro e
          rw [hN1cast e]
          by_cases heC : e ∈ C
          · simp only [heC, ↓reduceIte]
            cases dir e <;> cases flip <;> simp <;> ring
          · simp [heC]
        rw [Finset.sum_congr rfl fun e _ => hcast e, Finset.sum_add_distrib]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.mul_sum]
        change ∑ e, c e * M e + (if flip then -1 else 1) * deltaCost ≤ ∑ e, c e * M e
        by_cases hpos : 0 < deltaCost
        · have hflip : flip = true := by simp [flip, hpos]
          simp [hflip]; linarith
        · have hflip : flip = false := by simp [flip, hpos]
          simp [hflip]; linarith
      have hO1 : Oof N1 = O \ C := by
        ext e
        by_cases heC : e ∈ C
        · have hodd := hOddC e heC
          obtain ⟨k, hk⟩ := hodd
          have hN1e : N1 e = M e + (if xor (dir e) flip then (1 : ℤ) else -1) := by
            simpa [heC] using hN1cast e
          have hEven : Even (N1 e) := by
            have hx : xor (dir e) flip = true ∨ xor (dir e) flip = false := by
              cases xor (dir e) flip <;> simp
            rcases hx with hx | hx
            · refine ⟨k + 1, ?_⟩; rw [hN1e, hx, hk]; simp; ring
            · refine ⟨k, ?_⟩; rw [hN1e, hx, hk]; simp; ring
          have hnotodd : ¬ Odd (N1 e) := Int.not_odd_iff_even.mpr hEven
          simp [Oof, O, heC, hnotodd]
        · have hN1e : N1 e = M e := by simp [N1, heC]
          simp [Oof, O, heC, hN1e]
      have hlt : (Oof N1).card < m := by
        rw [hO1, ← hcard, ← show O = Oof M from rfl, Finset.card_sdiff_of_subset hCO]
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        have hCle : C.card ≤ O.card := Finset.card_le_card hCO
        omega
      have hN1even_after : ∀ v, Even (netIn G N1 v) := by
        intro v; rw [hN1inflow]; exact hMin v
      obtain ⟨N', hN'even, hN'bounds, hN'inflow, hN'cost⟩ :=
        ih (Oof N1).card hlt N1 (fun e => (hN1bounds e).1) (fun e => (hN1bounds e).2)
          hN1even_after rfl
      refine ⟨N', hN'even, hN'bounds, ?_, ?_⟩
      · rw [hN'inflow, hN1inflow]
      · exact hN'cost.trans hN1cost

end OnePass

end BlockFlow.Gen.BinaryRounding
