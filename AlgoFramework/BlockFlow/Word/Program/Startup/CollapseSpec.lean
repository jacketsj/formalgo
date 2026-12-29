import BlockFlow.Word.Program.Startup.CollapseRegion
import BlockFlow.Block.Components.Graph

/-! # Correctness of `collapseRun` and `collapse_spec` (`Digraph.hubEquivOf`, D78) -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.Collapse

open Engine Engine.Library BlockFlow BlockFlow.Digraph

/-- The exact specification of `collapseGraph` from `Startup.lean`. -/
noncomputable def collapseSpecFn (g : GraphIn) : ℕ × List ℕ := by
  classical
  exact
    if h : 1 ≤ g.1 ∧ 1 ≤ g.2.1 then
      let n := g.1
      let m := g.2.1
      let G : Digraph n m :=
        ⟨fun e => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩,
         fun e => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩⟩
      let nonRoots := (List.finRange n).filter (fun u => decide (G.root u ≠ u))
      (nonRoots.length + 1,
        List.ofFn fun u : Fin n =>
          if G.root u = u then 0 else nonRoots.idxOf u + 1)
    else
      (g.1, List.range g.1)

/-! ### Helper lemmas for `Coordinates.read` and `List.set` -/

private theorem read_replicate_zero (len i : ℕ) :
    Coordinates.read (List.replicate len 0) i = 0 := by
  unfold Coordinates.read
  by_cases h : i < len <;> simp [h]

private theorem read_set_eq (xs : List ℕ) (i v : ℕ) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) i = v := by
  unfold Coordinates.read
  rw [List.getElem?_set_self hi]
  rfl

private theorem read_set_ne (xs : List ℕ) (i j v : ℕ) (hne : j ≠ i) :
    Coordinates.read (xs.set i v) j = Coordinates.read xs j := by
  unfold Coordinates.read
  rw [List.getElem?_set_ne hne.symm]

private theorem read_set (xs : List ℕ) (i j v : ℕ) (hi : i < xs.length) :
    Coordinates.read (xs.set i v) j = if j = i then v else Coordinates.read xs j := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, read_set_eq xs j v hi]
  · rw [if_neg h, read_set_ne xs i j v h]

private theorem read_getD (xs : List (ℕ × ℕ)) (i : ℕ) :
    Coordinates.read xs i = xs.getD i (0, 0) := by
  simp only [Coordinates.read, List.getD_eq_getElem?_getD]
  rfl

/-! ### Phase 1: adjacency list linked-chain invariant -/

def chainList (next : List ℕ) : ℕ → List ℕ
  | 0 => []
  | p + 1 =>
    let prev := Coordinates.read next p
    if prev < p + 1 then p :: chainList next prev else [p]
termination_by p => p

private theorem chainList_zero (next : List ℕ) : chainList next 0 = [] := by
  rw [chainList]

private theorem chainList_succ (next : List ℕ) (p : ℕ) (h : Coordinates.read next p ≤ p) :
    chainList next (p + 1) = p :: chainList next (Coordinates.read next p) := by
  rw [chainList]
  have hlt : Coordinates.read next p < p + 1 := Nat.lt_succ_of_le h
  simp [hlt]

private theorem chainList_congr {next₁ next₂ : List ℕ} :
    ∀ p : ℕ, (∀ i < p, Coordinates.read next₁ i = Coordinates.read next₂ i) →
      chainList next₁ p = chainList next₂ p
  | 0, _ => by simp [chainList_zero]
  | p + 1, h => by
    have hp : Coordinates.read next₁ p = Coordinates.read next₂ p := h p (Nat.lt_succ_self p)
    rw [chainList, chainList, hp]
    split_ifs with hlt
    · congr 1
      exact chainList_congr (Coordinates.read next₂ p) (fun i hi => h i (by omega))
    · rfl
termination_by p => p

private theorem chainList_set_ge (next : List ℕ) (k v p : ℕ) (hp : p ≤ k) :
    chainList (next.set k v) p = chainList next p :=
  chainList_congr p fun i hi => read_set_ne next k i v (by omega)

private theorem halfSrc_lt (g : GraphIn) (hn : 1 ≤ g.1) (i : ℕ) : halfSrc g i < g.1 := by
  unfold halfSrc uOf vOf
  split_ifs <;> omega

private theorem halfDst_lt (g : GraphIn) (hn : 1 ≤ g.1) (i : ℕ) : halfDst g i < g.1 := by
  unfold halfDst uOf vOf
  split_ifs <;> omega

private structure AdjInv (g : GraphIn) (k : ℕ) (s : AdjState) : Prop where
  hlen : s.1.length = g.1
  nlen : s.2.1.length = 2 * g.2.1
  dlen : s.2.2.length = 2 * g.2.1
  head_le : ∀ u < g.1, Coordinates.read s.1 u ≤ k
  next_le : ∀ i < k, Coordinates.read s.2.1 i ≤ i
  dest_eq : ∀ i < k, Coordinates.read s.2.2 i = halfDst g i
  mem_chain : ∀ u < g.1, ∀ i, i ∈ chainList s.2.1 (Coordinates.read s.1 u) ↔ i < k ∧ halfSrc g i = u
  sum_len : (∑ u ∈ Finset.range g.1, (chainList s.2.1 (Coordinates.read s.1 u)).length) = k

private theorem buildAdj_fold_inv (g : GraphIn) (hn : 1 ≤ g.1) :
    ∀ k ≤ 2 * g.2.1,
      AdjInv g k ((List.range k).foldl (linkStep g)
        (List.replicate g.1 0, List.replicate (2 * g.2.1) 0, List.replicate (2 * g.2.1) 0)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, by simp, by simp, fun u _ => by simp [read_replicate_zero],
      fun i hi => by omega, fun i hi => by omega, ?_, ?_⟩
    · intro u _ i
      simp [read_replicate_zero, chainList_zero]
    · simp [read_replicate_zero, chainList_zero]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set s := (List.range k).foldl (linkStep g)
      (List.replicate g.1 0, List.replicate (2 * g.2.1) 0, List.replicate (2 * g.2.1) 0)
    have hu : halfSrc g k < g.1 := halfSrc_lt g hn k
    have hk_lt : k < s.2.1.length := by rw [hprev.nlen]; omega
    have hu_lt : halfSrc g k < s.1.length := by rw [hprev.hlen]; exact hu
    have hold : Coordinates.read s.1 (halfSrc g k) ≤ k := hprev.head_le _ hu
    unfold linkStep
    dsimp only
    have hchain_eq : ∀ v < g.1,
        chainList (s.2.1.set k (Coordinates.read s.1 (halfSrc g k)))
          (Coordinates.read (s.1.set (halfSrc g k) (k + 1)) v) =
        if v = halfSrc g k then k :: chainList s.2.1 (Coordinates.read s.1 v)
        else chainList s.2.1 (Coordinates.read s.1 v) := by
      intro v hv
      rw [read_set s.1 (halfSrc g k) v (k + 1) hu_lt]
      split_ifs with heq
      · subst heq
        rw [chainList_succ _ k (by rw [read_set_eq _ _ _ hk_lt]; exact hold),
          read_set_eq _ _ _ hk_lt, chainList_set_ge _ _ _ _ hold]
      · exact chainList_set_ge _ _ _ _ (hprev.head_le v hv)
    refine ⟨by simp [hprev.hlen], by simp [hprev.nlen], by simp [hprev.dlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu'
      rw [read_set _ _ _ _ hu_lt]
      split_ifs
      · exact le_rfl
      · exact (hprev.head_le u hu').trans (Nat.le_succ k)
    · intro i hi
      rw [read_set _ _ _ _ hk_lt]
      split_ifs with h
      · subst h; exact hold
      · exact hprev.next_le i (by omega)
    · intro i hi
      rw [read_set _ _ _ _ (by rw [hprev.dlen]; omega)]
      split_ifs with h
      · subst h; rfl
      · exact hprev.dest_eq i (by omega)
    · intro u hu' i
      rw [hchain_eq u hu']
      split_ifs with heq
      · subst heq
        rw [List.mem_cons, hprev.mem_chain _ hu']
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self _, rfl⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hik : i = k
          · exact Or.inl hik
          · exact Or.inr ⟨by omega, h2⟩
      · rw [hprev.mem_chain u hu']
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          have hik : i ≠ k := fun h => heq (h ▸ h2.symm)
          exact ⟨by omega, h2⟩
    · have hsum_eq :
          (∑ u ∈ Finset.range g.1,
            (chainList (s.2.1.set k (Coordinates.read s.1 (halfSrc g k)))
              (Coordinates.read (s.1.set (halfSrc g k) (k + 1)) u)).length) =
          (∑ u ∈ Finset.range g.1,
            ((chainList s.2.1 (Coordinates.read s.1 u)).length +
              if u = halfSrc g k then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro u hu'
        rw [hchain_eq u (Finset.mem_range.mp hu')]
        split_ifs <;> simp
      rw [hsum_eq, Finset.sum_add_distrib, hprev.sum_len]
      have hmem : halfSrc g k ∈ Finset.range g.1 := Finset.mem_range.mpr hu
      simp [Finset.sum_ite_eq', hmem]

private theorem buildAdj_inv (g : GraphIn) (hn : 1 ≤ g.1) : AdjInv g (2 * g.2.1) (buildAdj g) :=
  buildAdj_fold_inv g hn (2 * g.2.1) le_rfl

/-! ### Phase 2: single-loop DFS invariant -/

private def graphOf (g : GraphIn) (hn : 1 ≤ g.1) : Digraph g.1 g.2.1 :=
  ⟨fun e => ⟨uOf g e.val, by unfold uOf; omega⟩,
   fun e => ⟨vOf g e.val, by unfold vOf; omega⟩⟩

private theorem halfEdge_adj (g : GraphIn) (hn : 1 ≤ g.1) (i : ℕ) (hi : i < 2 * g.2.1) :
    (graphOf g hn).Adj ⟨halfSrc g i, halfSrc_lt g hn i⟩ ⟨halfDst g i, halfDst_lt g hn i⟩ := by
  let e : Fin g.2.1 := ⟨i / 2, by omega⟩
  refine ⟨e, ?_⟩
  unfold halfSrc halfDst graphOf
  by_cases hpar : i % 2 = 0
  · left
    simp [hpar, e]
  · right
    simp [hpar, e]

private def seenSet (n : ℕ) (vis : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n => Coordinates.read vis u.val ≠ 0)

private def potential (n : ℕ) (head next : List ℕ) (vis stk : List ℕ) (top nextU : ℕ) : ℕ :=
  let seen := seenSet n vis
  (n - nextU) + (n - seen.card) + top +
    (∑ k ∈ Finset.range top, (chainList next (Coordinates.read stk k)).length) +
    (∑ u ∈ Finset.univ.filter (fun u : Fin n => u ∉ seen),
      (chainList next (Coordinates.read head u.val)).length)

private structure DfsInv (g : GraphIn) (hn : 1 ≤ g.1) (adj : AdjState) (t : ℕ)
    (vis root stk : List ℕ) (top nextU : ℕ) : Prop where
  vlen : vis.length = g.1
  rlen : root.length = g.1
  slen : stk.length = g.1 + 1
  nextU_le : nextU ≤ g.1
  top_le : top ≤ (seenSet g.1 vis).card
  stk_le : ∀ k < top, Coordinates.read stk k ≤ 2 * g.2.1
  prefix_seen : ∀ u : Fin g.1, u.val < nextU → u ∈ seenSet g.1 vis
  root_sound : ∀ u : Fin g.1, Coordinates.read root u.val ≠ 0 →
    u ∈ seenSet g.1 vis ∧ (graphOf g hn).root u = u
  nonroot_sound : ∀ u : Fin g.1, u ∈ seenSet g.1 vis →
    Coordinates.read root u.val = 0 → (graphOf g hn).root u ≠ u
  root_lt_nextU : ∀ u : Fin g.1, u ∈ seenSet g.1 vis →
    ((graphOf g hn).root u).val < nextU
  stk_src : ∀ k < top, ∀ i ∈ chainList adj.2.1 (Coordinates.read stk k),
    ∃ u : Fin g.1, u ∈ seenSet g.1 vis ∧ halfSrc g i = u.val
  closed : ∀ u : Fin g.1, u ∈ seenSet g.1 vis →
    ∀ i ∈ chainList adj.2.1 (Coordinates.read adj.1 u.val),
      (∃ w : Fin g.1, w ∈ seenSet g.1 vis ∧ halfDst g i = w.val) ∨
      ∃ k < top, i ∈ chainList adj.2.1 (Coordinates.read stk k)
  pot : potential g.1 adj.1 adj.2.1 vis stk top nextU = 2 * g.1 + 2 * g.2.1 - t

private theorem seenSet_set_new {n : ℕ} {vis : List ℕ} (hlen : vis.length = n)
    (w : Fin n) :
    seenSet n (vis.set w.val 1) = insert w (seenSet n vis) := by
  ext u
  simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [read_set vis w.val u.val 1 (by rw [hlen]; exact w.isLt)]
  by_cases h : u = w
  · subst h; simp
  · have hne : u.val ≠ w.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

private theorem sum_unseen_insert {n : ℕ} {seen : Finset (Fin n)} {w : Fin n} (hw : w ∉ seen)
    (f : Fin n → ℕ) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin n => u ∉ seen), f u) =
      f w + ∑ u ∈ Finset.univ.filter (fun u : Fin n => u ∉ insert w seen), f u := by
  have h1 : Finset.univ.filter (fun u : Fin n => u ∉ seen) =
      insert w (Finset.univ.filter (fun u : Fin n => u ∉ insert w seen)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : u = w
    · subst h; simp [hw]
    · simp [h]
  rw [h1, Finset.sum_insert]
  simp

private theorem root_eq_self_of_closed {n m : ℕ} (G : Digraph n m)
    {seen : Finset (Fin n)} (hclosed : ∀ u ∈ seen, ∀ v, G.Adj u v → v ∈ seen)
    (u : Fin n) (hu_not : u ∉ seen) (hpref : ∀ v : Fin n, v.val < u.val → v ∈ seen) :
    G.root u = u := by
  have hnot_comp : ∀ v, Relation.ReflTransGen G.Adj u v → v ∉ seen := by
    intro v hp hv
    have hp' := G.reversePath hp
    have hseen : ∀ x, Relation.ReflTransGen G.Adj v x → x ∈ seen := by
      intro x hpx
      induction hpx with
      | refl => exact hv
      | tail _ step ih => exact hclosed _ ih _ step
    exact hu_not (hseen u hp')
  apply le_antisymm
  · exact Finset.min'_le _ u (G.mem_component.mpr .refl)
  · have hrt_not : G.root u ∉ seen := hnot_comp (G.root u) (G.path_root u)
    by_contra hlt
    have hlt' : (G.root u).val < u.val := Nat.lt_of_not_ge hlt
    exact hrt_not (hpref (G.root u) hlt')

private theorem dfs_step_inv (g : GraphIn) (hn : 1 ≤ g.1) {adj : AdjState}
    (hadj : AdjInv g (2 * g.2.1) adj) {t : ℕ} (ht : t < 2 * g.1 + 2 * g.2.1)
    {vis root stk : List ℕ} {top nextU : ℕ}
    (hs : DfsInv g hn adj t vis root stk top nextU) :
    let s' := dfsStep (g, adj) (vis, root, stk, top, nextU) t
    DfsInv g hn adj (t + 1) s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 := by
  have hpot_pos : 0 < potential g.1 adj.1 adj.2.1 vis stk top nextU := by
    rw [hs.pot]; omega
  have hpot_eq : potential g.1 adj.1 adj.2.1 vis stk top nextU =
      2 * g.1 + 2 * g.2.1 - t := hs.pot
  dsimp only [dfsStep]
  by_cases htop : 0 < top
  · rw [if_pos htop]
    set p := Coordinates.read stk (top - 1)
    have htop1 : top - 1 < top := by omega
    have hstk_len : top - 1 < stk.length := by
      have hc : (seenSet g.1 vis).card ≤ g.1 := by
        simpa using Finset.card_le_univ (seenSet g.1 vis)
      have := hs.top_le
      rw [hs.slen]; omega
    by_cases hp0 : p = 0
    · rw [if_pos hp0]
      dsimp only
      have hch0 : chainList adj.2.1 p = [] := by rw [hp0, chainList_zero]
      have hsum_range :
          (∑ k ∈ Finset.range top, (chainList adj.2.1 (Coordinates.read stk k)).length) =
          (∑ k ∈ Finset.range (top - 1), (chainList adj.2.1 (Coordinates.read stk k)).length) := by
        have htop_eq : top = (top - 1) + 1 := by omega
        conv_lhs => rw [htop_eq, Finset.sum_range_succ]
        change _ + (chainList adj.2.1 p).length = _
        rw [hch0]; simp
      refine ⟨hs.vlen, hs.rlen, hs.slen, hs.nextU_le, by have := hs.top_le; omega,
        fun k hk => hs.stk_le k (by omega), hs.prefix_seen, hs.root_sound, hs.nonroot_sound,
        hs.root_lt_nextU, fun k hk => hs.stk_src k (by omega), ?_, ?_⟩
      · intro u hu i hi
        rcases hs.closed u hu i hi with h1 | ⟨k, hk, hmem⟩
        · exact Or.inl h1
        · by_cases hkl : k = top - 1
          · subst hkl
            change i ∈ chainList adj.2.1 p at hmem
            rw [hch0] at hmem; cases hmem
          · exact Or.inr ⟨k, by omega, hmem⟩
      · unfold potential at hpot_eq ⊢
        dsimp only at hpot_eq ⊢
        rw [hsum_range] at hpot_eq
        omega
    · rw [if_neg hp0]
      set i := p - 1
      have hp_eq : p = i + 1 := by omega
      have hp_le : p ≤ 2 * g.2.1 := hs.stk_le (top - 1) htop1
      have hi_lt : i < 2 * g.2.1 := by omega
      have hnext_le : Coordinates.read adj.2.1 i ≤ i := hadj.next_le i hi_lt
      have hch_p : chainList adj.2.1 p = i :: chainList adj.2.1 (Coordinates.read adj.2.1 i) := by
        rw [hp_eq, chainList_succ _ i hnext_le]
      have hi_in_p : i ∈ chainList adj.2.1 p := by rw [hch_p]; simp
      have hsrc_i : ∃ u : Fin g.1, u ∈ seenSet g.1 vis ∧ halfSrc g i = u.val :=
        hs.stk_src (top - 1) htop1 i hi_in_p
      set stk1 := stk.set (top - 1) (Coordinates.read adj.2.1 i)
      have hstk1_len : stk1.length = g.1 + 1 := by simp [stk1, hs.slen]
      have hw_eq : Coordinates.read adj.2.2 i = halfDst g i := hadj.dest_eq i hi_lt
      let w : Fin g.1 := ⟨halfDst g i, halfDst_lt g hn i⟩
      have hw_val : Coordinates.read adj.2.2 i = w.val := hw_eq
      have hsum_stk1 :
          (∑ k ∈ Finset.range top, (chainList adj.2.1 (Coordinates.read stk1 k)).length) + 1 =
          (∑ k ∈ Finset.range top, (chainList adj.2.1 (Coordinates.read stk k)).length) := by
        have htop_eq : top = (top - 1) + 1 := by omega
        conv_lhs => rw [htop_eq, Finset.sum_range_succ]
        conv_rhs => rw [htop_eq, Finset.sum_range_succ]
        have hcong : ∀ k ∈ Finset.range (top - 1),
            (chainList adj.2.1 (Coordinates.read stk1 k)).length =
            (chainList adj.2.1 (Coordinates.read stk k)).length := by
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [read_set_ne stk (top - 1) k _ (by omega)]
        rw [Finset.sum_congr rfl hcong, read_set_eq stk (top - 1) _ hstk_len]
        change _ + (chainList adj.2.1 (Coordinates.read adj.2.1 i)).length + 1 =
          _ + (chainList adj.2.1 p).length
        rw [hch_p, List.length_cons]
        omega
      by_cases hvisw : Coordinates.read vis (Coordinates.read adj.2.2 i) = 0
      · rw [if_pos hvisw]
        dsimp only
        have hvisw' : Coordinates.read vis w.val = 0 := by rwa [hw_val] at hvisw
        have hw_not_seen : w ∉ seenSet g.1 vis := by simp [seenSet, hvisw']
        have hseen_new : seenSet g.1 (vis.set w.val 1) = insert w (seenSet g.1 vis) :=
          seenSet_set_new hs.vlen w
        have hcard_lt : (seenSet g.1 vis).card < g.1 := by
          have hle : (insert w (seenSet g.1 vis)).card ≤ g.1 := by
            simpa using Finset.card_le_univ (insert w (seenSet g.1 vis))
          rw [Finset.card_insert_of_notMem hw_not_seen] at hle
          omega
        have htop_stk1 : top < stk1.length := by
          rw [hstk1_len]; have := hs.top_le; omega
        have hw_root_lt : ((graphOf g hn).root w).val < nextU := by
          obtain ⟨u, hu_seen, hu_src⟩ := hsrc_i
          have hadj_uw : (graphOf g hn).Adj u w := by
            have := halfEdge_adj g hn i hi_lt
            have hu_eq : (⟨halfSrc g i, halfSrc_lt g hn i⟩ : Fin g.1) = u := Fin.ext hu_src
            rw [hu_eq] at this
            exact this
          have hreq : (graphOf g hn).root u = (graphOf g hn).root w :=
            (graphOf g hn).root_eq (.single hadj_uw)
          rw [← hreq]
          exact hs.root_lt_nextU u hu_seen
        have hw_ge_nextU : nextU ≤ w.val := by
          by_contra hlt
          exact hw_not_seen (hs.prefix_seen w (by omega))
        have hw_nonroot : (graphOf g hn).root w ≠ w := by
          intro heq
          have : ((graphOf g hn).root w).val = w.val := congrArg Fin.val heq
          omega
        have hseen_eq_val : seenSet g.1 (vis.set (Coordinates.read adj.2.2 i) 1) =
            insert w (seenSet g.1 vis) := by
          rw [hw_val]; exact hseen_new
        refine ⟨by simp [hs.vlen], hs.rlen, by simp [hstk1_len], hs.nextU_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hseen_eq_val, Finset.card_insert_of_notMem hw_not_seen]
          have := hs.top_le; omega
        · intro k hk
          rw [read_set stk1 top k _ htop_stk1]
          split_ifs with hkt
          · exact hadj.head_le _ (by rw [hw_val]; exact w.isLt)
          · rw [read_set stk (top - 1) k _ hstk_len]
            split_ifs with hk1
            · exact hnext_le.trans hi_lt.le
            · exact hs.stk_le k (by omega)
        · intro u hu
          rw [hseen_eq_val]
          exact Finset.mem_insert_of_mem (hs.prefix_seen u hu)
        · intro u hu
          rw [hseen_eq_val]
          exact ⟨Finset.mem_insert_of_mem (hs.root_sound u hu).1, (hs.root_sound u hu).2⟩
        · intro u hu hru
          rw [hseen_eq_val] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hw_nonroot
          · exact hs.nonroot_sound u hu' hru
        · intro u hu
          rw [hseen_eq_val] at hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hw_root_lt
          · exact hs.root_lt_nextU u hu'
        · intro k hk j hj
          rw [hseen_eq_val]
          by_cases hkt : k = top
          · rw [hkt, read_set_eq stk1 top _ htop_stk1, hw_val] at hj
            exact ⟨w, Finset.mem_insert_self _ _, (hadj.mem_chain w.val w.isLt j).mp hj |>.2⟩
          · rw [read_set_ne stk1 top k _ hkt] at hj
            by_cases hk1 : k = top - 1
            · subst hk1
              rw [read_set_eq stk (top - 1) _ hstk_len] at hj
              have hj' : j ∈ chainList adj.2.1 p := by rw [hch_p]; exact List.mem_cons_of_mem i hj
              obtain ⟨u, hu, husrc⟩ := hs.stk_src (top - 1) htop1 j hj'
              exact ⟨u, Finset.mem_insert_of_mem hu, husrc⟩
            · rw [read_set_ne stk (top - 1) k _ hk1] at hj
              obtain ⟨u, hu, husrc⟩ := hs.stk_src k (by omega) j hj
              exact ⟨u, Finset.mem_insert_of_mem hu, husrc⟩
        · intro u hu j hj
          rw [hseen_eq_val] at hu ⊢
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · right
            refine ⟨top, Nat.lt_succ_self top, ?_⟩
            rw [read_set_eq stk1 top _ htop_stk1, hw_val]
            exact hj
          · rcases hs.closed u hu' j hj with ⟨z, hz, hzdst⟩ | ⟨k, hk, hmem⟩
            · exact Or.inl ⟨z, Finset.mem_insert_of_mem hz, hzdst⟩
            · by_cases hkl : k = top - 1
              · subst hkl
                change j ∈ chainList adj.2.1 p at hmem
                rw [hch_p, List.mem_cons] at hmem
                rcases hmem with rfl | hmem'
                · exact Or.inl ⟨w, Finset.mem_insert_self _ _, rfl⟩
                · right
                  refine ⟨top - 1, by omega, ?_⟩
                  rw [read_set_ne stk1 top (top - 1) _ (by omega),
                    read_set_eq stk (top - 1) _ hstk_len]
                  exact hmem'
              · right
                refine ⟨k, by omega, ?_⟩
                rw [read_set_ne stk1 top k _ (by omega),
                  read_set_ne stk (top - 1) k _ hkl]
                exact hmem
        · unfold potential at hpot_eq ⊢
          dsimp only at hpot_eq ⊢
          rw [hseen_eq_val, Finset.card_insert_of_notMem hw_not_seen]
          have hsum_top :
              (∑ k ∈ Finset.range (top + 1),
                (chainList adj.2.1 (Coordinates.read (stk1.set top (Coordinates.read adj.1 (Coordinates.read adj.2.2 i))) k)).length) =
              (∑ k ∈ Finset.range top, (chainList adj.2.1 (Coordinates.read stk1 k)).length) +
                (chainList adj.2.1 (Coordinates.read adj.1 w.val)).length := by
            rw [Finset.sum_range_succ, read_set_eq stk1 top _ htop_stk1, hw_val]
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [read_set_ne stk1 top k _ (by have := Finset.mem_range.mp hk; omega)]
          rw [hsum_top]
          have hunseen := sum_unseen_insert hw_not_seen
            (fun u : Fin g.1 => (chainList adj.2.1 (Coordinates.read adj.1 u.val)).length)
          rw [hunseen] at hpot_eq
          omega
      · rw [if_neg hvisw]
        dsimp only
        have hw_seen : w ∈ seenSet g.1 vis := by
          simp only [seenSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [← hw_val]
        refine ⟨hs.vlen, hs.rlen, hstk1_len, hs.nextU_le, hs.top_le, ?_, hs.prefix_seen,
          hs.root_sound, hs.nonroot_sound, hs.root_lt_nextU, ?_, ?_, ?_⟩
        · intro k hk
          rw [read_set stk (top - 1) k _ hstk_len]
          split_ifs
          · exact hnext_le.trans hi_lt.le
          · exact hs.stk_le k hk
        · intro k hk j hj
          by_cases hk1 : k = top - 1
          · subst hk1
            rw [read_set_eq stk (top - 1) _ hstk_len] at hj
            exact hs.stk_src (top - 1) htop1 j (by rw [hch_p]; exact List.mem_cons_of_mem i hj)
          · rw [read_set_ne stk (top - 1) k _ hk1] at hj
            exact hs.stk_src k hk j hj
        · intro u hu j hj
          rcases hs.closed u hu j hj with h1 | ⟨k, hk, hmem⟩
          · exact Or.inl h1
          · by_cases hkl : k = top - 1
            · subst hkl
              change j ∈ chainList adj.2.1 p at hmem
              rw [hch_p, List.mem_cons] at hmem
              rcases hmem with rfl | hmem'
              · exact Or.inl ⟨w, hw_seen, rfl⟩
              · right
                refine ⟨top - 1, htop1, ?_⟩
                rw [read_set_eq stk (top - 1) _ hstk_len]
                exact hmem'
            · right
              refine ⟨k, hk, ?_⟩
              rw [read_set_ne stk (top - 1) k _ hkl]
              exact hmem
        · unfold potential at hpot_eq ⊢
          dsimp only at hpot_eq ⊢
          omega
  · rw [if_neg htop]
    have htop0 : top = 0 := by omega
    subst htop0
    have hnext_lt : nextU < g.1 := by
      by_contra hge
      have hne : nextU = g.1 := by have := hs.nextU_le; omega
      have hall : seenSet g.1 vis = Finset.univ := by
        ext u
        simp only [Finset.mem_univ, iff_true]
        exact hs.prefix_seen u (by omega)
      have hpot0 : potential g.1 adj.1 adj.2.1 vis stk 0 nextU = 0 := by
        unfold potential
        dsimp only
        rw [hne, hall]
        simp
      omega
    rw [if_pos hnext_lt]
    let u : Fin g.1 := ⟨nextU, hnext_lt⟩
    by_cases hvisu : Coordinates.read vis nextU = 0
    · rw [if_pos hvisu]
      dsimp only
      have hu_not_seen : u ∉ seenSet g.1 vis := by simp [seenSet, u, hvisu]
      have hseen_new : seenSet g.1 (vis.set nextU 1) = insert u (seenSet g.1 vis) :=
        seenSet_set_new hs.vlen u
      have hcard_lt : (seenSet g.1 vis).card < g.1 := by
        have hle : (insert u (seenSet g.1 vis)).card ≤ g.1 := by
          simpa using Finset.card_le_univ (insert u (seenSet g.1 vis))
        rw [Finset.card_insert_of_notMem hu_not_seen] at hle
        omega
      have hseen_adj_closed : ∀ x ∈ seenSet g.1 vis, ∀ y, (graphOf g hn).Adj x y →
          y ∈ seenSet g.1 vis := by
        intro x hx y hadj_xy
        obtain ⟨e, he⟩ := hadj_xy
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · let i := 2 * e.val
          have hi_lt : i < 2 * g.2.1 := by omega
          have hsrc_i : halfSrc g i = x.val := by
            unfold halfSrc
            rw [if_pos (by omega : i % 2 = 0), show i / 2 = e.val by omega]
            exact congrArg Fin.val h1
          have hdst_i : halfDst g i = y.val := by
            unfold halfDst
            rw [if_pos (by omega : i % 2 = 0), show i / 2 = e.val by omega]
            exact congrArg Fin.val h2
          have hi_mem : i ∈ chainList adj.2.1 (Coordinates.read adj.1 x.val) :=
            (hadj.mem_chain x.val x.isLt i).mpr ⟨hi_lt, hsrc_i⟩
          rcases hs.closed x hx i hi_mem with ⟨w, hw, hwdst⟩ | ⟨k, hk, _⟩
          · have hwy : w = y := Fin.ext (hwdst.symm.trans hdst_i)
            rwa [← hwy]
          · omega
        · let i := 2 * e.val + 1
          have hi_lt : i < 2 * g.2.1 := by omega
          have hsrc_i : halfSrc g i = x.val := by
            unfold halfSrc
            rw [if_neg (by omega : i % 2 ≠ 0), show i / 2 = e.val by omega]
            exact congrArg Fin.val h2
          have hdst_i : halfDst g i = y.val := by
            unfold halfDst
            rw [if_neg (by omega : i % 2 ≠ 0), show i / 2 = e.val by omega]
            exact congrArg Fin.val h1
          have hi_mem : i ∈ chainList adj.2.1 (Coordinates.read adj.1 x.val) :=
            (hadj.mem_chain x.val x.isLt i).mpr ⟨hi_lt, hsrc_i⟩
          rcases hs.closed x hx i hi_mem with ⟨w, hw, hwdst⟩ | ⟨k, hk, _⟩
          · have hwy : w = y := Fin.ext (hwdst.symm.trans hdst_i)
            rwa [← hwy]
          · omega
      have hu_root : (graphOf g hn).root u = u :=
        root_eq_self_of_closed (graphOf g hn) hseen_adj_closed u hu_not_seen hs.prefix_seen
      have hstk0 : 0 < stk.length := by rw [hs.slen]; omega
      have hroot_len : nextU < root.length := by rw [hs.rlen]; exact hnext_lt
      refine ⟨by simp [hs.vlen], by simp [hs.rlen], by simp [hs.slen], by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hseen_new, Finset.card_insert_of_notMem hu_not_seen]; omega
      · intro k hk
        obtain rfl : k = 0 := by omega
        rw [read_set_eq stk 0 _ hstk0]
        exact hadj.head_le nextU hnext_lt
      · intro v hv
        rw [hseen_new]
        by_cases hvu : v = u
        · subst hvu; exact Finset.mem_insert_self _ _
        · have : v.val < nextU := by
            have hne : v.val ≠ nextU := fun h => hvu (Fin.ext h)
            omega
          exact Finset.mem_insert_of_mem (hs.prefix_seen v this)
      · intro v hv
        rw [hseen_new]
        rw [read_set root nextU v.val 1 hroot_len] at hv
        split_ifs at hv with hvu
        · have hv_eq : v = u := Fin.ext hvu
          subst hv_eq
          exact ⟨Finset.mem_insert_self _ _, hu_root⟩
        · exact ⟨Finset.mem_insert_of_mem (hs.root_sound v hv).1, (hs.root_sound v hv).2⟩
      · intro v hv hrv
        rw [hseen_new] at hv
        rw [read_set root nextU v.val 1 hroot_len] at hrv
        by_cases hvu : v.val = nextU
        · rw [if_pos hvu] at hrv; omega
        · rw [if_neg hvu] at hrv
          have hv' : v ∈ seenSet g.1 vis := by
            rcases Finset.mem_insert.mp hv with rfl | h
            · exact (hvu rfl).elim
            · exact h
          exact hs.nonroot_sound v hv' hrv
      · intro v hv
        rw [hseen_new] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [hu_root]; exact Nat.lt_succ_self _
        · exact Nat.lt_trans (hs.root_lt_nextU v hv') (Nat.lt_succ_self _)
      · intro k hk j hj
        obtain rfl : k = 0 := by omega
        rw [read_set_eq stk 0 _ hstk0] at hj
        rw [hseen_new]
        exact ⟨u, Finset.mem_insert_self _ _, (hadj.mem_chain nextU hnext_lt j).mp hj |>.2⟩
      · intro v hv j hj
        rw [hseen_new] at hv ⊢
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · right
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          rw [read_set_eq stk 0 _ hstk0]
          exact hj
        · rcases hs.closed v hv' j hj with ⟨w, hw, hwdst⟩ | ⟨k, hk, _⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem hw, hwdst⟩
          · omega
      · unfold potential at hpot_eq ⊢
        dsimp only at hpot_eq ⊢
        rw [hseen_new, Finset.card_insert_of_notMem hu_not_seen]
        have hsum_one :
            (∑ k ∈ Finset.range 1, (chainList adj.2.1 (Coordinates.read (stk.set 0 (Coordinates.read adj.1 nextU)) k)).length) =
            (chainList adj.2.1 (Coordinates.read adj.1 u.val)).length := by
          simp [read_set_eq stk 0 _ hstk0, u]
        rw [hsum_one]
        have hunseen := sum_unseen_insert hu_not_seen
          (fun v : Fin g.1 => (chainList adj.2.1 (Coordinates.read adj.1 v.val)).length)
        rw [hunseen] at hpot_eq
        simp only [Finset.range_zero, Finset.sum_empty] at hpot_eq
        omega
    · rw [if_neg hvisu]
      dsimp only
      have hu_seen : u ∈ seenSet g.1 vis := by simp [seenSet, u, hvisu]
      refine ⟨hs.vlen, hs.rlen, hs.slen, by omega, hs.top_le, hs.stk_le, ?_,
        hs.root_sound, hs.nonroot_sound, fun v hv => (hs.root_lt_nextU v hv).trans (Nat.lt_succ_self _),
        hs.stk_src, hs.closed, ?_⟩
      · intro v hv
        by_cases hvu : v = u
        · subst hvu; exact hu_seen
        · have : v.val < nextU := by
            have hne : v.val ≠ nextU := fun h => hvu (Fin.ext h)
            omega
          exact hs.prefix_seen v this
      · unfold potential at hpot_eq ⊢
        dsimp only at hpot_eq ⊢
        omega

private theorem runDfs_inv (g : GraphIn) (hn : 1 ≤ g.1) :
    let st := runDfs (g, buildAdj g)
    DfsInv g hn (buildAdj g) (2 * g.1 + 2 * g.2.1) st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 := by
  have hadj := buildAdj_inv g hn
  suffices h : ∀ t ≤ 2 * g.1 + 2 * g.2.1,
      let st := (List.range t).foldl (dfsStep (g, buildAdj g))
        (List.replicate g.1 0, List.replicate g.1 0, List.replicate (g.1 + 1) 0, 0, 0)
      DfsInv g hn (buildAdj g) t st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 from
    h _ le_rfl
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    have hseen0 : seenSet g.1 (List.replicate g.1 0) = ∅ := by
      ext u; simp [seenSet, read_replicate_zero]
    refine ⟨by simp, by simp, by simp, Nat.zero_le _, by simp, fun _ hk => by omega,
      fun _ hu => by omega, fun u hu => by simp [read_replicate_zero] at hu,
      fun u hu => by rw [hseen0] at hu; simp at hu,
      fun u hu => by rw [hseen0] at hu; simp at hu,
      fun _ hk => by omega, fun u hu => by rw [hseen0] at hu; simp at hu, ?_⟩
    unfold potential
    dsimp only
    rw [hseen0]
    simp only [Finset.card_empty, Finset.range_zero, Finset.sum_empty, Finset.notMem_empty,
      not_false_eq_true, Finset.filter_true, Nat.sub_zero, Nat.add_zero]
    have hsum_fin : (∑ u : Fin g.1,
        (chainList (buildAdj g).2.1 (Coordinates.read (buildAdj g).1 u.val)).length) =
        ∑ u ∈ Finset.range g.1,
          (chainList (buildAdj g).2.1 (Coordinates.read (buildAdj g).1 u)).length :=
      Fin.sum_univ_eq_sum_range
        (fun u => (chainList (buildAdj g).2.1 (Coordinates.read (buildAdj g).1 u)).length) g.1
    rw [hsum_fin, hadj.sum_len]
    omega
  | succ t ih =>
    intro ht
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact dfs_step_inv g hn hadj (by omega) (ih (by omega))

private theorem runDfs_root_iff (g : GraphIn) (hn : 1 ≤ g.1) (u : Fin g.1) :
    Coordinates.read (runDfs (g, buildAdj g)).2.1 u.val ≠ 0 ↔ (graphOf g hn).root u = u := by
  have hinv := runDfs_inv g hn
  have hpot0 : potential g.1 (buildAdj g).1 (buildAdj g).2.1
      (runDfs (g, buildAdj g)).1 (runDfs (g, buildAdj g)).2.2.1
      (runDfs (g, buildAdj g)).2.2.2.1 (runDfs (g, buildAdj g)).2.2.2.2 = 0 := by
    rw [hinv.pot]; omega
  have hnext : (runDfs (g, buildAdj g)).2.2.2.2 = g.1 := by
    dsimp only [potential] at hpot0
    have := hinv.nextU_le
    omega
  have hu_seen : u ∈ seenSet g.1 (runDfs (g, buildAdj g)).1 :=
    hinv.prefix_seen u (by rw [hnext]; exact u.isLt)
  constructor
  · intro hne
    exact (hinv.root_sound u hne).2
  · intro hrt h0
    exact hinv.nonroot_sound u hu_seen h0 hrt

/-! ### Phase 3: label assignment matches `collapseSpecFn` -/

private theorem runLabels_false (n m : ℕ) (root : List ℕ) (h : ¬ (1 ≤ n ∧ 1 ≤ m)) :
    runLabels (n, m, root) = (n, List.range n) := by
  unfold runLabels
  rw [if_neg h]
  suffices hk : ∀ k ≤ n,
      (List.range k).foldl (labelStep (n, m, root)) (n, List.replicate n 0) =
        (n, List.range k ++ List.replicate (n - k) 0) by
    simpa using hk n le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    unfold labelStep
    rw [if_neg h]
    dsimp only
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ, List.set_append_right _ _ (by simp), List.length_range,
      Nat.sub_self, List.set_cons_zero]
    simp [List.append_assoc]

private theorem finRange_take_succ (n k : ℕ) (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    have hle : k + 1 ≤ n := hk
    have hi' : i < k + 1 := by
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left hle] at hi
      exact hi
    by_cases hik : i < k
    · rw [List.getElem_take, List.getElem_finRange,
        List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_finRange]
    · have hik' : i = k := by omega
      subst hik'
      apply Fin.ext
      rw [List.getElem_take, List.getElem_finRange,
        List.getElem_append_right (by simp)]
      simp only [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt hk),
        Nat.sub_self, List.getElem_singleton, Fin.val_cast]

private theorem runLabels_true (g : GraphIn) (h : 1 ≤ g.1 ∧ 1 ≤ g.2.1) (root : List ℕ)
    (hroot : ∀ u : Fin g.1, Coordinates.read root u.val ≠ 0 ↔ (graphOf g h.1).root u = u) :
    let G := graphOf g h.1
    let nonRoots := (List.finRange g.1).filter (fun u => decide (G.root u ≠ u))
    runLabels (g.1, g.2.1, root) =
      (nonRoots.length + 1,
        List.ofFn fun u : Fin g.1 => if G.root u = u then 0 else nonRoots.idxOf u + 1) := by
  intro G nonRoots
  unfold runLabels
  rw [if_pos h]
  let nr (k : ℕ) : List (Fin g.1) :=
    ((List.finRange g.1).take k).filter (fun u => decide (G.root u ≠ u))
  have hstep : ∀ k ≤ g.1,
      let st := (List.range k).foldl (labelStep (g.1, g.2.1, root)) (1, List.replicate g.1 0)
      st.1 = (nr k).length + 1 ∧
      st.2.length = g.1 ∧
      (∀ u : Fin g.1,
        Coordinates.read st.2 u.val =
          if u.val < k then (if G.root u = u then 0 else (nr k).idxOf u + 1) else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [nr], by simp, fun u => by simp [read_replicate_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (labelStep (g.1, g.2.1, root)) (1, List.replicate g.1 0)
      let uk : Fin g.1 := ⟨k, hk⟩
      have htake : (List.finRange g.1).take (k + 1) = (List.finRange g.1).take k ++ [uk] :=
        finRange_take_succ g.1 k hk
      have hnr_succ : nr (k + 1) =
          if G.root uk = uk then nr k else nr k ++ [uk] := by
        unfold nr
        rw [htake, List.filter_append]
        by_cases hrt : G.root uk = uk
        · rw [if_pos hrt]; simp [hrt]
        · rw [if_neg hrt]; simp [hrt]
      have huk_not_mem : uk ∉ nr k := by
        intro hm
        have hmem := (List.mem_filter.mp hm).1
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj, hget⟩ := hmem
        simp only [List.length_take, List.length_finRange] at hj
        simp only [List.getElem_take, List.getElem_finRange] at hget
        have : j = k := congrArg Fin.val hget
        omega
      unfold labelStep
      rw [if_pos h]
      dsimp only
      by_cases hr0 : Coordinates.read root k = 0
      · rw [if_pos hr0]
        have hnot_rt : G.root uk ≠ uk := fun heq => ((hroot uk).mpr heq) hr0
        rw [if_neg hnot_rt] at hnr_succ
        refine ⟨by rw [hnr_succ]; simp [h1], by simp [h2], fun u => ?_⟩
        rw [read_set st.2 k u.val st.1 (by rw [h2]; exact hk), hnr_succ]
        by_cases hu_eq : u.val = k
        · have hu' : u = uk := Fin.ext hu_eq
          subst hu'
          rw [if_pos rfl, if_pos (Nat.lt_succ_self _), if_neg hnot_rt, h1,
            List.idxOf_append_of_notMem huk_not_mem, List.idxOf_cons_self]
        · rw [if_neg hu_eq, h3 u]
          by_cases huk : u.val < k
          · have huk1 : u.val < k + 1 := by omega
            rw [if_pos huk, if_pos huk1]
            by_cases hrt : G.root u = u
            · rw [if_pos hrt, if_pos hrt]
            · rw [if_neg hrt, if_neg hrt]
              have humem : u ∈ nr k := by
                refine List.mem_filter.mpr ⟨?_, by simp [hrt]⟩
                rw [List.mem_iff_getElem]
                refine ⟨u.val, by simp; omega, ?_⟩
                simp
              rw [List.idxOf_append_of_mem humem]
          · have huk1 : ¬ u.val < k + 1 := by omega
            rw [if_neg huk, if_neg huk1]
      · rw [if_neg hr0]
        have hrt_uk : G.root uk = uk := (hroot uk).mp hr0
        rw [if_pos hrt_uk] at hnr_succ
        refine ⟨by rw [hnr_succ]; exact h1, h2, fun u => ?_⟩
        rw [hnr_succ, h3 u]
        by_cases hu_eq : u.val = k
        · have hu' : u = uk := Fin.ext hu_eq
          subst hu'
          rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), if_pos hrt_uk]
        · by_cases huk : u.val < k
          · have huk1 : u.val < k + 1 := by omega
            rw [if_pos huk, if_pos huk1]
          · have huk1 : ¬ u.val < k + 1 := by omega
            rw [if_neg huk, if_neg huk1]
  obtain ⟨h1, h2, h3⟩ := hstep g.1 le_rfl
  have hnr_all : nr g.1 = nonRoots := by
    unfold nr nonRoots
    rw [List.take_of_length_le (by simp)]
  rw [hnr_all] at h1 h3
  refine Prod.ext h1 ?_
  apply List.ext_getElem
  · simp [h2]
  · intro i hi hj
    have hi' : i < g.1 := by simpa [h2] using hi
    have hread := h3 ⟨i, hi'⟩
    simp only [hi', ↓reduceIte, Coordinates.read, List.getElem?_eq_getElem hi, Option.getD_some] at hread
    simpa using hread

theorem collapseRun_eq (g : GraphIn) : collapseRun g = collapseSpecFn g := by
  unfold collapseRun collapseSpecFn
  by_cases h : 1 ≤ g.1 ∧ 1 ≤ g.2.1
  · rw [dif_pos h]
    have hres := runLabels_true g h (runDfs (g, buildAdj g)).2.1 (runDfs_root_iff g h.1)
    have hG : graphOf g h.1 =
        (⟨fun e => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩,
          fun e => ⟨min (g.1 - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩⟩ : Digraph g.1 g.2.1) := by
      unfold graphOf
      congr 1
    dsimp only at hres ⊢
    rw [hres]
    simp only [hG]
  · rw [dif_neg h]
    exact runLabels_false g.1 g.2.1 _ h

/-! ### `collapse_spec` via `Digraph.hubEquivOf` -/

theorem collapse_spec_aux {n m : ℕ} (G : Digraph n m) (hm : 1 ≤ m) :
    let g : GraphIn := (n, m, List.ofFn fun e : Fin m => ((G.tail e).val, (G.head e).val))
    let res := collapseSpecFn g
    ∃ (hk : 1 ≤ res.1) (_ : res.1 ≤ n) (num : G.Hub ≃ Fin res.1),
      res.2.length = n ∧
      (∀ u : Fin n, res.2.getD u.val 0 = (G.collapseWith num u).val) ∧
      num none = ⟨0, hk⟩ := by
  intro g res
  have hn : 1 ≤ n := Fin.pos (G.tail ⟨0, hm⟩)
  have hcond : 1 ≤ g.1 ∧ 1 ≤ g.2.1 := ⟨hn, hm⟩
  let G0 : Digraph n m :=
    ⟨fun e : Fin m => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).1, by omega⟩,
     fun e : Fin m => ⟨min (n - 1) (g.2.2.getD e.val (0, 0)).2, by omega⟩⟩
  have hGeq : G0 = G := by
    rcases G with ⟨tl, hd⟩
    dsimp only [G0, g]
    congr 1
    · funext e; apply Fin.ext
      have hlt := (tl e).isLt
      simp [List.getD_eq_getElem?_getD, e.isLt]; omega
    · funext e; apply Fin.ext
      have hlt := (hd e).isLt
      simp [List.getD_eq_getElem?_getD, e.isLt]; omega
  let nonRoots : List (Fin n) := (List.finRange n).filter (fun u => decide (G.root u ≠ u))
  have hres_eq : res =
      (nonRoots.length + 1,
        List.ofFn fun u : Fin n => if G.root u = u then 0 else nonRoots.idxOf u + 1) := by
    change collapseSpecFn g = _
    unfold collapseSpecFn
    rw [dif_pos hcond]
    change ((List.filter (fun u => decide (G0.root u ≠ u)) (List.finRange n)).length + 1,
      List.ofFn fun u : Fin n => if G0.root u = u then 0 else
        (List.filter (fun u => decide (G0.root u ≠ u)) (List.finRange n)).idxOf u + 1) = _
    rw [hGeq]
  have hres1 : res.1 = nonRoots.length + 1 := congrArg Prod.fst hres_eq
  have hres2 : res.2 =
      List.ofFn fun u : Fin n => if G.root u = u then 0 else nonRoots.idxOf u + 1 :=
    congrArg Prod.snd hres_eq
  have hk : 1 ≤ res.1 := by rw [hres1]; omega
  have hzero_root : G.root ⟨0, hn⟩ = ⟨0, hn⟩ := by
    apply le_antisymm
    · exact Finset.min'_le _ ⟨0, hn⟩ (G.mem_component.mpr .refl)
    · exact Nat.zero_le _
  have hzero_not_mem : (⟨0, hn⟩ : Fin n) ∉ nonRoots := by
    simp [nonRoots, hzero_root]
  have hnodup : nonRoots.Nodup := (List.nodup_finRange n).filter _
  have hnr_lt : nonRoots.length < n := by
    have hsub : nonRoots.toFinset ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hzero_not_mem ?_⟩
      have : (⟨0, hn⟩ : Fin n) ∈ nonRoots.toFinset := by rw [heq]; exact Finset.mem_univ _
      exact List.mem_toFinset.mp this
    have hcard := Finset.card_lt_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hkn : res.1 ≤ n := by rw [hres1]; omega
  let c : Fin n → Fin res.1 := fun u =>
    if h : G.root u = u then ⟨0, hk⟩
    else
      have hmem : u ∈ nonRoots := List.mem_filter.mpr ⟨List.mem_finRange u, by simp [h]⟩
      ⟨nonRoots.idxOf u + 1, by
        have hlt := List.idxOf_lt_length_of_mem hmem
        omega⟩
  have hc_root : ∀ u, G.root u = u → c u = ⟨0, hk⟩ := fun u h => by
    simp [c, h]
  have hc_nonroot : ∀ u, G.root u ≠ u → c u ≠ ⟨0, hk⟩ := fun u h heq => by
    simp only [c, dif_neg h, Fin.mk.injEq] at heq
    omega
  have hc_inj : ∀ u v, G.root u ≠ u → G.root v ≠ v → c u = c v → u = v := by
    intro u v hu hv heq
    simp only [c, dif_neg hu, dif_neg hv, Fin.mk.injEq] at heq
    have hidx : nonRoots.idxOf u = nonRoots.idxOf v := by omega
    have hum : u ∈ nonRoots := List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hu]⟩
    have hvm : v ∈ nonRoots := List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hv]⟩
    have hlu := List.idxOf_lt_length_of_mem hum
    have hlv := List.idxOf_lt_length_of_mem hvm
    calc u = nonRoots[nonRoots.idxOf u]'hlu := (List.getElem_idxOf hlu).symm
      _ = nonRoots[nonRoots.idxOf v]'hlv := by simp [hidx]
      _ = v := List.getElem_idxOf hlv
  have hc_surj : ∀ w : Fin res.1, w ≠ ⟨0, hk⟩ → ∃ u, G.root u ≠ u ∧ c u = w := by
    intro w hw
    have hwpos : 1 ≤ w.val := by
      by_contra h0
      exact hw (Fin.ext (show w.val = 0 by omega))
    have hi : w.val - 1 < nonRoots.length := by
      have hwlt : w.val < nonRoots.length + 1 := hres1 ▸ w.isLt
      omega
    let u := nonRoots[w.val - 1]'hi
    have hum : u ∈ nonRoots := List.getElem_mem hi
    have hurt : G.root u ≠ u := by
      have := (List.mem_filter.mp hum).2
      simpa using this
    refine ⟨u, hurt, ?_⟩
    apply Fin.ext
    simp only [c, dif_neg hurt]
    have hidx : nonRoots.idxOf u = w.val - 1 := List.Nodup.idxOf_getElem hnodup (w.val - 1) hi
    omega
  let num : G.Hub ≃ Fin res.1 := G.hubEquivOf ⟨0, hk⟩ c hc_nonroot hc_inj hc_surj
  refine ⟨hk, hkn, num, ?_, ?_, rfl⟩
  · rw [hres2]; simp
  · intro u
    rw [G.collapseWith_hubEquivOf ⟨0, hk⟩ c hc_root hc_nonroot hc_inj hc_surj u, hres2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos u.isLt, Option.getD_some, c]
    split_ifs <;> rfl

end BlockFlow.Word.Program.StartupImpl.Collapse
