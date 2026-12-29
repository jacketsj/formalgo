import BlockFlow.Word.Setup.Blocks
import BlockFlow.Word.Setup.EvalF0Proof
import BlockFlow.Word.BlockStep.Sizes

/-!
# Mathematical correctness of Setup Stages A & B (`Blocks`) and numbering/fiber lemmas

Proves:
1. Explicit `.val` formulas for `coordIx`, `blockIx`, `priceIx` (`numC`, `numB`, `numP`).
2. `ascSize` and `ascOrder` closed forms on flow, slack, and cost blocks, matching
   `Bucket.bucketIndices` on `I.block`.
3. `Blocks.buildBlocks` correctness (`groupSize`, `groupEdges`, `blockSize`, `blockLoads`,
   `loadSlot`, `memberEnds`, `memberFlat`).
4. `CtxRows` and `WordsSmall` for the built context `Ctx S`.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.BlocksProof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Saddle BlockFlow.Word.Eval BlockFlow.Word.BlockStep
open BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket BlockFlow.Word.Setup.Blocks
open SaddleSystem BlockSolver Finset

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

noncomputable section

/-! ## Numbering and fiber helpers -/

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)

theorem card_N : I.m + (I.m + I.J) = c.saddle.N := by
  change _ = Fintype.card I.Coord
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_p : c.cuts.length + I.J = c.saddle.p := by
  change _ = Fintype.card (Fin c.cuts.length ⊕ Fin I.J)
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_q : I.m + (I.m + I.K) = c.saddle.q := by
  change _ = Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)
  simp only [Fintype.card_sum, Fintype.card_fin]

def coordIx (a : I.Coord) : Fin c.saddle.N := finCongr (card_N c) (numC I a)

def priceIx (a : Fin c.cuts.length ⊕ Fin I.J) : Fin c.saddle.p :=
  finCongr (card_p c) (numP I c.cuts.length a)

def blockIx (a : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) : Fin c.saddle.q :=
  finCongr (card_q c) (numB I a)

def ascSize (i : Fin c.saddle.q) : ℕ := Fintype.card (Fiber c.saddle i)

noncomputable def ascOrder (i : Fin c.saddle.q) : Fiber c.saddle i ≃ Fin (ascSize c i) :=
  (Fintype.orderIsoFinOfCardEq (Fiber c.saddle i) rfl).symm.toEquiv

theorem coordIx_flow_val (e : Fin I.m) : (coordIx c (.inl e)).val = e.val := by
  simp [coordIx, numC, finSumFinEquiv]

theorem coordIx_slack_val (e : Fin I.m) : (coordIx c (.inr (.inl e))).val = I.m + e.val := by
  simp [coordIx, numC, finSumFinEquiv]

theorem coordIx_load_val (j : Fin I.J) :
    (coordIx c (.inr (.inr j))).val = I.m + I.m + j.val := by
  simp [coordIx, numC, finSumFinEquiv]; omega

theorem blockIx_flow_val (e : Fin I.m) : (blockIx c (.inl e)).val = e.val := by
  simp [blockIx, numB, finSumFinEquiv]

theorem blockIx_slack_val (e : Fin I.m) : (blockIx c (.inr (.inl e))).val = I.m + e.val := by
  simp [blockIx, numB, finSumFinEquiv]

theorem blockIx_cost_val (B : Fin I.K) :
    (blockIx c (.inr (.inr B))).val = I.m + I.m + B.val := by
  simp [blockIx, numB, finSumFinEquiv]; omega

theorem priceIx_cut_val (kk : Fin c.cuts.length) : (priceIx c (.inl kk)).val = kk.val := by
  simp [priceIx, numP, finSumFinEquiv]

theorem priceIx_load_val (j : Fin I.J) :
    (priceIx c (.inr j)).val = c.cuts.length + j.val := by
  simp [priceIx, numP, finSumFinEquiv]

theorem coordIx_bijective : Function.Bijective (coordIx c) :=
  (finCongr (card_N c)).bijective.comp (numC I).bijective

theorem blockIx_bijective : Function.Bijective (blockIx c) :=
  (finCongr (card_q c)).bijective.comp (numB I).bijective

theorem priceIx_bijective : Function.Bijective (priceIx c) :=
  (finCongr (card_p c)).bijective.comp (numP I c.cuts.length).bijective

theorem exists_coordIx (a : Fin c.saddle.N) : ∃ x : I.Coord, coordIx c x = a :=
  (coordIx_bijective c).2 a

theorem exists_blockIx (i : Fin c.saddle.q) :
    ∃ b : Fin I.m ⊕ Fin I.m ⊕ Fin I.K, blockIx c b = i :=
  (blockIx_bijective c).2 i

theorem exists_priceIx (j : Fin c.saddle.p) :
    ∃ x : Fin c.cuts.length ⊕ Fin I.J, priceIx c x = j :=
  (priceIx_bijective c).2 j

/-- Decomposition of any `i : Fin c.saddle.q` by its `val`. -/
theorem blockIx_cases (i : Fin c.saddle.q) :
    (∃ (e : Fin I.m), i = blockIx c (.inl e) ∧ e.val = i.val) ∨
    (∃ (e : Fin I.m), i = blockIx c (.inr (.inl e)) ∧ I.m + e.val = i.val) ∨
    (∃ (B : Fin I.K), i = blockIx c (.inr (.inr B)) ∧ I.m + I.m + B.val = i.val) := by
  obtain ⟨b, rfl⟩ := exists_blockIx c i
  rcases b with e | e | B
  · exact Or.inl ⟨e, rfl, (blockIx_flow_val c e).symm⟩
  · exact Or.inr (Or.inl ⟨e, rfl, (blockIx_slack_val c e).symm⟩)
  · exact Or.inr (Or.inr ⟨B, rfl, (blockIx_cost_val c B).symm⟩)

/-- Decomposition of any `a : Fin c.saddle.N` by its `val`. -/
theorem coordIx_cases (a : Fin c.saddle.N) :
    (∃ (e : Fin I.m), a = coordIx c (.inl e) ∧ e.val = a.val) ∨
    (∃ (e : Fin I.m), a = coordIx c (.inr (.inl e)) ∧ I.m + e.val = a.val) ∨
    (∃ (j : Fin I.J), a = coordIx c (.inr (.inr j)) ∧ I.m + I.m + j.val = a.val) := by
  obtain ⟨x, rfl⟩ := exists_coordIx c a
  rcases x with e | e | j
  · exact Or.inl ⟨e, rfl, (coordIx_flow_val c e).symm⟩
  · exact Or.inr (Or.inl ⟨e, rfl, (coordIx_slack_val c e).symm⟩)
  · exact Or.inr (Or.inr ⟨j, rfl, (coordIx_load_val c j).symm⟩)

/-- Under `blk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a)`, flow block `e`
has unique fiber member `coordIx c (.inl e)`. -/
theorem fiber_flow (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (e : Fin I.m) :
    ascSize c (blockIx c (.inl e)) = 1 ∧
    ∀ r : Fin (ascSize c (blockIx c (.inl e))),
      ((ascOrder c (blockIx c (.inl e))).symm r).val = coordIx c (.inl e) := by
  have hmem : ∀ a : Fin c.saddle.N,
      c.saddle.blk a = blockIx c (.inl e) ↔ a = coordIx c (.inl e) := by
    intro a
    obtain ⟨x, rfl⟩ := exists_coordIx c a
    rw [hblk x, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
    rcases x with e' | e' | j <;> simp [blkOf]
  have hcard : ascSize c (blockIx c (.inl e)) = 1 := by
    unfold ascSize Fiber
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨coordIx c (.inl e), (hmem _).2 rfl⟩, fun ⟨a, ha⟩ => Subtype.ext ((hmem a).1 ha)⟩
  refine ⟨hcard, fun r => ?_⟩
  exact (hmem _).1 ((ascOrder c (blockIx c (.inl e))).symm r).property

/-- Slack block `e` has unique fiber member `coordIx c (.inr (.inl e))`. -/
theorem fiber_slack (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (e : Fin I.m) :
    ascSize c (blockIx c (.inr (.inl e))) = 1 ∧
    ∀ r : Fin (ascSize c (blockIx c (.inr (.inl e)))),
      ((ascOrder c (blockIx c (.inr (.inl e)))).symm r).val = coordIx c (.inr (.inl e)) := by
  have hmem : ∀ a : Fin c.saddle.N,
      c.saddle.blk a = blockIx c (.inr (.inl e)) ↔ a = coordIx c (.inr (.inl e)) := by
    intro a
    obtain ⟨x, rfl⟩ := exists_coordIx c a
    rw [hblk x, (blockIx_bijective c).1.eq_iff, (coordIx_bijective c).1.eq_iff]
    rcases x with e' | e' | j <;> simp [blkOf]
  have hcard : ascSize c (blockIx c (.inr (.inl e))) = 1 := by
    unfold ascSize Fiber
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨coordIx c (.inr (.inl e)), (hmem _).2 rfl⟩,
      fun ⟨a, ha⟩ => Subtype.ext ((hmem a).1 ha)⟩
  refine ⟨hcard, fun r => ?_⟩
  exact (hmem _).1 ((ascOrder c (blockIx c (.inr (.inl e)))).symm r).property

/-- Uniqueness of order isomorphisms from `Fin n` to a linear order. -/
private theorem orderIso_fin_unique {α : Type*} [LinearOrder α] {n : ℕ}
    (g₁ g₂ : Fin n ≃o α) : g₁ = g₂ := by
  have hle : ∀ (f₁ f₂ : Fin n ≃o α) (k : ℕ) (hk : k < n), f₁ ⟨k, hk⟩ ≤ f₂ ⟨k, hk⟩ := by
    intro f₁ f₂ k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_contra hgt
      push Not at hgt
      set j := f₁.symm (f₂ ⟨k, hk⟩)
      have hj_eq : f₁ j = f₂ ⟨k, hk⟩ := f₁.apply_symm_apply _
      have hj_lt : j.val < k := by
        have : j < ⟨k, hk⟩ := f₁.lt_iff_lt.mp (hj_eq.symm ▸ hgt)
        exact this
      have h1 : f₁ j ≤ f₂ j := ih j.val hj_lt j.isLt
      have h2 : f₂ j < f₂ ⟨k, hk⟩ := f₂.strictMono hj_lt
      exact (lt_of_le_of_lt h1 h2).ne hj_eq
  exact RelIso.ext fun i => le_antisymm (hle g₁ g₂ i.val i.isLt) (hle g₂ g₁ i.val i.isLt)

/-- Generic list-filter correspondence for `Fintype.orderIsoFinOfCardEq` on a subtype of `Fin M`. -/
private theorem orderIsoFin_filter_getElem {M : ℕ} (P : Fin M → Prop) [DecidablePred P]
    (l : List ℕ) (hl : l = (List.range M).filter fun i => if h : i < M then decide (P ⟨i, h⟩) else false) :
    l.length = Fintype.card {x : Fin M // P x} ∧
    ∀ (r : Fin (Fintype.card {x : Fin M // P x})),
      (Fintype.orderIsoFinOfCardEq {x : Fin M // P x} rfl r).val.val =
        l.getD r.val 0 := by
  set S : Finset (Fin M) := univ.filter P
  have hcard_eq : Fintype.card {x : Fin M // P x} = S.card := by
    rw [Fintype.card_subtype]
  have hrange_eq : (List.finRange M).map Fin.val = List.range M := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  have hl_map : l = ((List.finRange M).filter fun x => decide (P x)).map Fin.val := by
    rw [hl, ← hrange_eq, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  have hsub_len : ((List.finRange M).filter fun x => decide (P x)).length = S.card := by
    have hto : ((List.finRange M).filter fun x => decide (P x)).toFinset = S := by
      ext x; simp [S]
    rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
  have hlen : l.length = Fintype.card {x : Fin M // P x} := by
    rw [hl_map, List.length_map, hsub_len, hcard_eq]
  refine ⟨hlen, ?_⟩
  set fl := (List.finRange M).filter fun x => decide (P x)
  have hfl_len : fl.length = Fintype.card {x : Fin M // P x} := by rw [hsub_len, hcard_eq]
  have hfl_sorted : fl.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange M).filter _
  have hfl_mem : ∀ r : Fin (Fintype.card {x : Fin M // P x}), P (fl[r.val]'(hfl_len.symm ▸ r.isLt)) := by
    intro r
    have hm := List.getElem_mem (hfl_len.symm ▸ r.isLt : r.val < fl.length)
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  let f : Fin (Fintype.card {x : Fin M // P x}) → {x : Fin M // P x} :=
    fun r => ⟨fl[r.val]'(hfl_len.symm ▸ r.isLt), hfl_mem r⟩
  have hf_strict : StrictMono f := by
    intro r₁ r₂ hr
    exact List.pairwise_iff_getElem.mp hfl_sorted r₁.val r₂.val
      (hfl_len.symm ▸ r₁.isLt) (hfl_len.symm ▸ r₂.isLt) hr
  have hf_surj : Function.Surjective f := by
    intro ⟨x, hx⟩
    have hx_mem : x ∈ fl := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx_mem
    refine ⟨⟨idx, hfl_len ▸ hidx⟩, Subtype.ext hget⟩
  let e : Fin (Fintype.card {x : Fin M // P x}) ≃o {x : Fin M // P x} :=
    StrictMono.orderIsoOfSurjective f hf_strict hf_surj
  have heq : Fintype.orderIsoFinOfCardEq {x : Fin M // P x} rfl = e :=
    orderIso_fin_unique _ e
  intro r
  have hr_eq := congrArg (fun iso => (iso r).val.val) heq
  rw [hr_eq]
  change (fl[r.val]'(hfl_len.symm ▸ r.isLt)).val = l.getD r.val 0
  have hr_l : r.val < l.length := hlen.symm ▸ r.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_l, Option.getD_some]
  simp only [hl_map, List.getElem_map]

/-- Cost block `B`: `ascSize` and `ascOrder` match the ascending filtered list of loads `j`
with `I.block j = B`. -/
theorem fiber_cost (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (B : Fin I.K) :
    let loadsB := (List.range I.J).filter fun j =>
      if h : j < I.J then decide (I.block ⟨j, h⟩ = B) else false
    ascSize c (blockIx c (.inr (.inr B))) = loadsB.length ∧
    ∀ r : Fin (ascSize c (blockIx c (.inr (.inr B)))),
      ∃ j : Fin I.J, j.val = loadsB.getD r.val 0 ∧ I.block j = B ∧
        ((ascOrder c (blockIx c (.inr (.inr B)))).symm r).val = coordIx c (.inr (.inr j)) := by
  intro loadsB
  set i := blockIx c (.inr (.inr B))
  -- Every member of `Fiber c.saddle i` is `coordIx c (.inr (.inr j))` for `I.block j = B`
  have hmem : ∀ a : Fin c.saddle.N,
      c.saddle.blk a = i ↔ ∃ j : Fin I.J, a = coordIx c (.inr (.inr j)) ∧ I.block j = B := by
    intro a
    obtain ⟨x, rfl⟩ := exists_coordIx c a
    rw [hblk x, (blockIx_bijective c).1.eq_iff]
    rcases x with e | e | j
    · simp only [blkOf, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' hj'
      have := (coordIx_bijective c).1 hj'
      simp at this
    · simp only [blkOf, Sum.inr.injEq, reduceCtorEq, false_iff, not_exists, not_and]
      intro j' hj'
      have := (coordIx_bijective c).1 hj'
      simp at this
    · simp only [blkOf, Sum.inr.injEq]
      constructor
      · intro hB; exact ⟨j, rfl, hB⟩
      · rintro ⟨j', hj', hB⟩
        have hjj := (coordIx_bijective c).1 hj'
        simp only [Sum.inr.injEq] at hjj
        rwa [hjj]
  -- Order-preserving equivalence between `{j : Fin I.J // I.block j = B}` and `Fiber c.saddle i`
  let emb : {j : Fin I.J // I.block j = B} → Fiber c.saddle i :=
    fun j => ⟨coordIx c (.inr (.inr j.val)), (hmem _).2 ⟨j.val, rfl, j.property⟩⟩
  have hemb_strict : StrictMono emb := by
    intro j₁ j₂ hj
    show (coordIx c (.inr (.inr j₁.val))).val < (coordIx c (.inr (.inr j₂.val))).val
    rw [coordIx_load_val, coordIx_load_val]
    exact Nat.add_lt_add_left hj _
  have hemb_surj : Function.Surjective emb := by
    intro ⟨a, ha⟩
    obtain ⟨j, rfl, hB⟩ := (hmem a).1 ha
    exact ⟨⟨j, hB⟩, rfl⟩
  let iso : {j : Fin I.J // I.block j = B} ≃o Fiber c.saddle i :=
    StrictMono.orderIsoOfSurjective emb hemb_strict hemb_surj
  have hcard : ascSize c i = Fintype.card {j : Fin I.J // I.block j = B} :=
    (Fintype.card_congr iso.toEquiv).symm
  obtain ⟨hlen, hget⟩ := orderIsoFin_filter_getElem (M := I.J) (fun j => I.block j = B) loadsB rfl
  refine ⟨by omega, fun r => ?_⟩
  let r' : Fin (Fintype.card {j : Fin I.J // I.block j = B}) := Fin.castOrderIso hcard r
  -- Uniqueness of order iso from `Fin (ascSize c i)` to `Fiber c.saddle i`
  let iso1 : Fin (ascSize c i) ≃o Fiber c.saddle i :=
    Fintype.orderIsoFinOfCardEq (Fiber c.saddle i) rfl
  let iso2 : Fin (ascSize c i) ≃o Fiber c.saddle i :=
    (Fin.castOrderIso hcard).trans
      ((Fintype.orderIsoFinOfCardEq {j : Fin I.J // I.block j = B} rfl).trans iso)
  have hiso_eq : iso1 = iso2 := orderIso_fin_unique iso1 iso2
  have hval := congrArg (fun e => (e r).val) hiso_eq
  set jsub := Fintype.orderIsoFinOfCardEq {j : Fin I.J // I.block j = B} rfl r'
  refine ⟨jsub.val, ?_, jsub.property, ?_⟩
  · exact hget r'
  · exact hval

/-- The rank of load `j` in its cost block under `ascOrder` equals the number of smaller loads
in the same cost block (matching `Bucket.bucketIndices`). -/
theorem ascOrder_load_rank (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (j : Fin I.J) :
    let i := blockIx c (.inr (.inr (I.block j)))
    have hmem : c.saddle.blk (coordIx c (.inr (.inr j))) = i := by rw [hblk]; rfl
    (ascOrder c i ⟨coordIx c (.inr (.inr j)), hmem⟩).val =
      ((List.range j.val).filter fun j' =>
        if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j) else false).length := by
  intro i hmem
  obtain ⟨hsz, hfib⟩ := fiber_cost c hblk (I.block j)
  set loadsB := (List.range I.J).filter fun j' =>
    if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j) else false
  set r := ascOrder c i ⟨coordIx c (.inr (.inr j)), hmem⟩
  obtain ⟨j₀, hj₀_val, hj₀_blk, hj₀_eq⟩ := hfib r
  have hsymm : ((ascOrder c i).symm r).val = coordIx c (.inr (.inr j)) := by
    dsimp only [r]; rw [Equiv.symm_apply_apply]
  have hjj : j₀ = j := by
    have h1 := (coordIx_bijective c).1 (hj₀_eq.symm.trans hsymm)
    simpa using h1
  subst hjj
  have hr_lt : r.val < loadsB.length := hsz ▸ r.isLt
  have hget : loadsB[r.val]'hr_lt = j₀.val := by
    rw [hj₀_val, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
  have hsorted : loadsB.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hsplit : loadsB =
      ((List.range j₀.val).filter fun j' =>
        if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j₀) else false) ++
      ((List.range' j₀.val (I.J - j₀.val)).filter fun j' =>
        if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j₀) else false) := by
    have hrange : List.range I.J = List.range j₀.val ++ List.range' j₀.val (I.J - j₀.val) := by
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le j₀.isLt.le]
      · intro idx h1 h2
        simp only [List.getElem_range]
        by_cases hlt : idx < j₀.val
        · rw [List.getElem_append_left (by simp [hlt])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range, List.getElem_range', mul_one]
          omega
    dsimp only [loadsB]
    rw [hrange, List.filter_append]
  set pref := (List.range j₀.val).filter fun j' =>
    if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j₀) else false
  set suff := (List.range' j₀.val (I.J - j₀.val)).filter fun j' =>
    if h : j' < I.J then decide (I.block ⟨j', h⟩ = I.block j₀) else false
  have hsuff_head : ∃ t, suff = j₀.val :: t := by
    have hpos : 0 < I.J - j₀.val := Nat.sub_pos_of_lt j₀.isLt
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    dsimp only [suff]
    rw [hk, List.range'_succ, List.filter_cons, dif_pos j₀.isLt, decide_eq_true rfl, if_pos rfl]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := hsuff_head
  have hget2 : loadsB[pref.length]'(by rw [hsplit, ht]; simp) = j₀.val := by
    simp [hsplit, ht]
  have hnodup : loadsB.Nodup := hsorted.imp ne_of_lt
  exact ((List.Nodup.getElem_inj_iff hnodup).mp (hget.trans hget2.symm))

/-! ## `Blocks.buildBlocks` correctness -/

theorem buildBlocks_group_spec (x : Blocks.Input)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val)) :
    let b := Blocks.buildBlocks x
    b.1.1.length = I.J ∧ b.1.2.1.length = I.J ∧ b.1.2.2.length = I.m ∧
    (∀ l : Fin I.J, Coordinates.read b.1.1 l.val = I.groupSize l) ∧
    (∀ l : Fin I.J, Segments.slice b.1.2 l.val =
      (List.range I.m).filter fun e =>
        if h : e < I.m then decide (I.group ⟨e, h⟩ = l) else false) := by
  intro b
  have hm : x.1.1.2.1 = I.m := by rw [hdims]
  have hJ : x.1.1.2.2.1 = I.J := by rw [hdims]
  have helen : (edgeGroups x.1.2.1).length = I.m := by
    simp [edgeGroups, hends]
  have heread : ∀ (e : ℕ) (he : e < I.m), Coordinates.read (edgeGroups x.1.2.1) e =
      (I.group ⟨e, he⟩).val := by
    intro e he
    simp [edgeGroups, Coordinates.read, hends, he]
  have hB : ∀ i < (edgeGroups x.1.2.1).length, Coordinates.read (edgeGroups x.1.2.1) i < I.J := by
    intro i hi
    rw [helen] at hi
    rw [heread i hi]
    exact (I.group ⟨i, hi⟩).isLt
  have hspec := Bucket.bucketIndices_spec I.J (edgeGroups x.1.2.1) hB
  have hb1 : b.1.1 = (Bucket.bucketIndices I.J (edgeGroups x.1.2.1)).1 := by
    unfold b Blocks.buildBlocks; rw [hJ]
  have hb21 : b.1.2.1 = (Bucket.bucketIndices I.J (edgeGroups x.1.2.1)).2.1 := by
    unfold b Blocks.buildBlocks; rw [hJ]
  have hb22 : b.1.2.2 = (Bucket.bucketIndices I.J (edgeGroups x.1.2.1)).2.2.1 := by
    unfold b Blocks.buildBlocks; rw [hJ]
  have hfilt : ∀ l : Fin I.J,
      ((List.range (edgeGroups x.1.2.1).length).filter fun i =>
        decide (Coordinates.read (edgeGroups x.1.2.1) i = l.val)) =
      (List.range I.m).filter fun e =>
        if h : e < I.m then decide (I.group ⟨e, h⟩ = l) else false := by
    intro l
    rw [helen]
    apply List.filter_congr
    intro e he
    have he' : e < I.m := List.mem_range.mp he
    rw [dif_pos he', heread e he']
    simp [Fin.ext_iff]
  refine ⟨hb1 ▸ hspec.1, hb21 ▸ hspec.2.1, hb22 ▸ (hspec.2.2.1.trans helen), ?_, ?_⟩
  · intro l
    rw [hb1, hspec.2.2.2.2.1 l.val l.isLt, hfilt l]
    have hcard := (orderIsoFin_filter_getElem (M := I.m) (fun e => I.group e = l) _ rfl).1
    rw [hcard, Fintype.card_subtype]
    rfl
  · intro l
    change Segments.slice (b.1.2.1, b.1.2.2) l.val = _
    rw [hb21, hb22, hspec.2.2.2.2.2.1 l.val l.isLt, hfilt l]

theorem buildBlocks_block_spec (x : Blocks.Input)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hblocks : x.1.2.2.1 = List.ofFn fun j => (I.block j).val)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a)) :
    let b := Blocks.buildBlocks x
    b.2.1.1.length = I.K ∧ b.2.1.2.1.1.length = I.K ∧ b.2.1.2.1.2.length = I.J ∧
    b.2.1.2.2.length = I.J ∧
    (∀ B : Fin I.K, Coordinates.read b.2.1.1 B.val = ascSize c (blockIx c (.inr (.inr B)))) ∧
    (∀ B : Fin I.K, Segments.slice b.2.1.2.1 B.val =
      (List.range I.J).filter fun j =>
        if h : j < I.J then decide (I.block ⟨j, h⟩ = B) else false) ∧
    (∀ j : Fin I.J,
      let i := blockIx c (.inr (.inr (I.block j)))
      have hmem : c.saddle.blk (coordIx c (.inr (.inr j))) = i := by rw [hblk]; rfl
      Coordinates.read b.2.1.2.2 j.val =
        (ascOrder c i ⟨coordIx c (.inr (.inr j)), hmem⟩).val) := by
  intro b
  have hK : x.1.1.2.2.2 = I.K := by rw [hdims]
  have hblen : x.1.2.2.1.length = I.J := by simp [hblocks]
  have hbread : ∀ (j : ℕ) (hj : j < I.J), Coordinates.read x.1.2.2.1 j = (I.block ⟨j, hj⟩).val := by
    intro j hj
    simp [Coordinates.read, hblocks, hj]
  have hB : ∀ j < x.1.2.2.1.length, Coordinates.read x.1.2.2.1 j < I.K := by
    intro j hj
    rw [hblen] at hj
    rw [hbread j hj]
    exact (I.block ⟨j, hj⟩).isLt
  have hspec := Bucket.bucketIndices_spec I.K x.1.2.2.1 hB
  have hb1 : b.2.1.1 = (Bucket.bucketIndices I.K x.1.2.2.1).1 := by
    unfold b Blocks.buildBlocks; rw [hK]
  have hb21 : b.2.1.2.1.1 = (Bucket.bucketIndices I.K x.1.2.2.1).2.1 := by
    unfold b Blocks.buildBlocks; rw [hK]
  have hb22 : b.2.1.2.1.2 = (Bucket.bucketIndices I.K x.1.2.2.1).2.2.1 := by
    unfold b Blocks.buildBlocks; rw [hK]
  have hb3 : b.2.1.2.2 = (Bucket.bucketIndices I.K x.1.2.2.1).2.2.2 := by
    unfold b Blocks.buildBlocks; rw [hK]
  have hfilt : ∀ B : Fin I.K,
      ((List.range x.1.2.2.1.length).filter fun j =>
        decide (Coordinates.read x.1.2.2.1 j = B.val)) =
      (List.range I.J).filter fun j =>
        if h : j < I.J then decide (I.block ⟨j, h⟩ = B) else false := by
    intro B
    rw [hblen]
    apply List.filter_congr
    intro j hj
    have hj' : j < I.J := List.mem_range.mp hj
    rw [dif_pos hj', hbread j hj']
    simp [Fin.ext_iff]
  refine ⟨hb1 ▸ hspec.1, hb21 ▸ hspec.2.1, hb22 ▸ (hspec.2.2.1.trans hblen),
    hb3 ▸ (hspec.2.2.2.1.trans hblen), ?_, ?_, ?_⟩
  · intro B
    rw [hb1, hspec.2.2.2.2.1 B.val B.isLt, hfilt B, (fiber_cost c hblk B).1]
  · intro B
    change Segments.slice (b.2.1.2.1.1, b.2.1.2.1.2) B.val = _
    rw [hb21, hb22, hspec.2.2.2.2.2.1 B.val B.isLt, hfilt B]
  · intro j
    intro i hmem
    rw [hb3, hspec.2.2.2.2.2.2 j.val (hblen.symm ▸ j.isLt), ascOrder_load_rank c hblk j]
    congr 1
    apply List.filter_congr
    intro j' hj'
    have hj1 : j' < j.val := List.mem_range.mp hj'
    have hj2 : j' < I.J := hj1.trans j.isLt
    rw [dif_pos hj2, hbread j' hj2, hbread j.val j.isLt]
    simp [Fin.ext_iff]

/-- Helper: `decode ((a, 0), b) = (a : ℝ) / b`. -/
private theorem decode_pos_ratio (a b : ℕ) :
    (decode (((a, 0), b) : Ratio) : ℝ) = (a : ℝ) / (b : ℝ) := by
  unfold RationalWords.decode
  rw [Rat.mkRat_eq_div]
  have h : MachineKit.Signed.domain.decode (a, 0) = (a : ℤ) := by
    simp [MachineKit.Signed.domain]
  rw [h]
  push_cast
  rfl

/-- Helper: `decode (normRatio p b) = FixedGrid.value b p`. -/
private theorem decode_normRatio_value (p : Parts) (b : ℕ) :
    (decode (normRatio p b) : ℝ) = FixedGrid.value b p := by
  rw [decode_normRatio]
  unfold FixedGrid.value raw
  rfl

/-- `CtxRows` holds for the built context `ctx = (s, (ctxScalars, blockHeads, buildBlocks.2.2))`! -/
theorem ctxRows_of_buildBlocks {S : Type} [Layout S] [Formalgo.Code S ℕ]
    (F : Family) (s : S) (ctxScalars : CtxScalars) (blockHeads : List BlockHead)
    (x : Blocks.Input)
    (hdims : x.1.1 = (I.n, I.m, I.J, I.K))
    (hends : x.1.2.1 = List.ofFn fun e => ((I.G.tail e).val, (I.G.head e).val, (I.group e).val))
    (hblocks : x.1.2.2.1 = List.ofFn fun j => (I.block j).val)
    (hDpos : 0 < x.1.2.2.2.2.1)
    (hcoeff : x.1.2.2.2.2.2.1.length = I.m ∧
      ∀ e : Fin I.m, FixedGrid.value x.1.2.2.2.2.1 (x.1.2.2.2.2.2.1.getD e.val default) = I.coeff e)
    (hSpos : 0 < x.2.1.1)
    (hflow : ∀ e : Fin I.m, c.t.X (.inl e) = (x.2.1.2.1.1.getD e.val 0 : ℝ) / x.2.1.1)
    (hslack : ∀ e : Fin I.m, c.t.X (.inr (.inl e)) = (x.2.1.2.1.2.1.getD e.val 0 : ℝ) / x.2.1.1)
    (hload : ∀ j : Fin I.J, c.t.X (.inr (.inr j)) = (x.2.1.2.1.2.2.getD j.val 0 : ℝ) / x.2.1.1)
    (hyBal : ∀ v : Fin I.n, c.s.y (.inl v) = FixedGrid.value x.2.1.1 (x.2.1.2.2.1.getD v.val default))
    (hyCap : ∀ e : Fin I.m, c.s.y (.inr (.inl e)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1.getD e.val default))
    (hyLoad : ∀ j : Fin I.J, c.s.y (.inr (.inr j)) = FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2.getD j.val default))
    (hlin : ∀ a, 0 < (x.2.2.2.getD (numC I a).val (0, 0)).2 ∧
      c.s.st.c a = ((x.2.2.2.getD (numC I a).val (0, 0)).1 : ℝ) / (x.2.2.2.getD (numC I a).val (0, 0)).2)
    (hcoord : ∀ a, Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (coordIx c a) = a)
    (hblock : ∀ b, Oracle.blockAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le (blockIx c b) = b)
    (hblk : ∀ a, c.saddle.blk (coordIx c a) = blockIx c (blkOf I a))
    (hcost : F.K = I.K ∧ ∀ i : Fin c.saddle.q, (src c i (ascOrder c i)).loads = true → 0 < ascSize c i →
      ∃ (B : Fin F.K) (hw : F.width B = ascSize c i), I.m + I.m + B.val = i.val ∧
        localC c i ((ascOrder c i).trans (finCongr hw.symm)) = F.cost B ∧
        ∃ L₀, CurvatureBound L₀ (localC c i ((ascOrder c i).trans (finCongr hw.symm))))
    (hh_sc : (decode ctxScalars.2.2.2.1.1 : ℝ) = c.params.h)
    (hα_sc : (decode ctxScalars.2.2.2.1.2.1 : ℝ) = c.params.alpha)
    (hτ_sc : (decode ctxScalars.2.2.2.1.2.2 : ℝ) = c.s.st.tau)
    (hbh_len : blockHeads.length = I.m + I.m + I.K)
    (hbh_id : ∀ i < I.m + I.m + I.K,
      (blockHeads.getD i default).1 = if i < I.m + I.m then 0 else i - (I.m + I.m))
    (hbh_ld : ∀ i < I.m + I.m + I.K,
      (blockHeads.getD i default).2.1 = if i < I.m + I.m then 0 else 1) :
    CtxRows c F (ascSize c) (ascOrder c) (s, (ctxScalars, blockHeads, (Blocks.buildBlocks x).2.2)) := by
  have hm : x.1.1.2.1 = I.m := by rw [hdims]
  have hK : x.1.1.2.2.2 = I.K := by rw [hdims]
  have hq : I.m + I.m + I.K = c.saddle.q := by rw [← card_q c]; omega
  obtain ⟨hg_len, _, _, hg_sz, _⟩ := buildBlocks_group_spec x hdims hends
  obtain ⟨hb_len, hbe_len, hbl_len, _, hb_sz, hb_sl, _⟩ :=
    buildBlocks_block_spec c x hdims hblocks hblk
  set b := Blocks.buildBlocks x
  set r := Blocks.toRowInput x b.1.1 b.2.1.2.1.2
  have hmem_eq : b.2.2 = (Blocks.memberEnds x.1.1.2.1 b.2.1.2.1.1, Blocks.memberRows r) := rfl
  have hr_m : r.1.1 = I.m := hm
  have hread_eq : ∀ {α : Type} [Inhabited α] (l : List α) (k : ℕ),
      Coordinates.read l k = l.getD k default := fun _ _ => rfl
  -- Monotonicity and upper bound of `blockEnds = (bucketIndices I.K blocks).2.1`
  have hbl_mono : ∀ i j, i ≤ j → j < b.2.1.2.1.1.length →
      Coordinates.read b.2.1.2.1.1 i ≤ Coordinates.read b.2.1.2.1.1 j := by
    have hK' : x.1.1.2.2.2 = I.K := hK
    have hbe : b.2.1.2.1.1 = (Bucket.prefixStartsEnds (Bucket.countKeys I.K x.1.2.2.1)).2 := by
      unfold b Blocks.buildBlocks Bucket.bucketIndices; rw [hK']
    have hpref := Bucket.prefixStartsEnds_spec (Bucket.countKeys I.K x.1.2.2.1)
    intro i j hij hj
    rw [hbe] at hj ⊢
    have hi : i < (Bucket.countKeys I.K x.1.2.2.1).length := by omega
    have hj' : j < (Bucket.countKeys I.K x.1.2.2.1).length := by omega
    rw [hpref.2.2.2.1 i hi, hpref.2.2.2.1 j hj']
    have hpre : (Bucket.countKeys I.K x.1.2.2.1).take (i + 1) <+:
        (Bucket.countKeys I.K x.1.2.2.1).take (j + 1) := by
      have ht := List.take_prefix (i + 1) ((Bucket.countKeys I.K x.1.2.2.1).take (j + 1))
      rwa [List.take_take, Nat.min_eq_left (by omega)] at ht
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.sum_append]
    omega
  have hbl_stop : ∀ B < b.2.1.2.1.1.length,
      Segments.stop (A := ℕ) b.2.1.2.1 B ≤ b.2.1.2.1.2.length := by
    have hbe : b.2.1.2.1.1 = (Bucket.prefixStartsEnds (Bucket.countKeys I.K x.1.2.2.1)).2 := by
      unfold b Blocks.buildBlocks Bucket.bucketIndices; rw [hK]
    have hpref := Bucket.prefixStartsEnds_spec (Bucket.countKeys I.K x.1.2.2.1)
    have hblen : x.1.2.2.1.length = I.J := by simp [hblocks]
    have hB : ∀ j < x.1.2.2.1.length, Coordinates.read x.1.2.2.1 j < I.K := by
      intro j hj; rw [hblen] at hj; simp [Coordinates.read, hblocks, hj]
    have hcs := Bucket.countKeys_spec I.K x.1.2.2.1 hB
    intro B hB_lt
    change Coordinates.read b.2.1.2.1.1 B ≤ _
    rw [hbe] at hB_lt ⊢
    have hB' : B < (Bucket.countKeys I.K x.1.2.2.1).length := by omega
    rw [hpref.2.2.2.1 B hB', hbl_len, ← hblen, ← hcs.2.2]
    obtain ⟨t, ht⟩ := List.take_prefix (B + 1) (Bucket.countKeys I.K x.1.2.2.1)
    have : (Bucket.countKeys I.K x.1.2.2.1).sum =
        ((Bucket.countKeys I.K x.1.2.2.1).take (B + 1)).sum + t.sum := by
      conv_lhs => rw [← ht]; rw [List.sum_append]
    omega
  -- Helper: slice of `b.2.2` at each block type
  have hslice_flow : ∀ e : Fin I.m,
      Segments.slice b.2.2 (blockIx c (.inl e)).val = [Blocks.flowMemberR r e.val] := by
    intro e
    rw [blockIx_flow_val, hmem_eq, hm]
    have := Blocks.memberRows_slice_flow r b.2.1.2.1.1 e.val (hr_m.symm ▸ e.isLt)
    rwa [hr_m] at this
  have hslice_slack : ∀ e : Fin I.m,
      Segments.slice b.2.2 (blockIx c (.inr (.inl e))).val = [Blocks.slackMemberR r e.val] := by
    intro e
    rw [blockIx_slack_val, hmem_eq, hm]
    have := Blocks.memberRows_slice_slack r b.2.1.2.1.1 e.val (hr_m.symm ▸ e.isLt)
    rwa [hr_m] at this
  have hslice_cost : ∀ B : Fin I.K,
      Segments.slice b.2.2 (blockIx c (.inr (.inr B))).val =
        (Segments.slice b.2.1.2.1 B.val).map (Blocks.loadMemberR r) := by
    intro B
    rw [blockIx_cost_val, hmem_eq, hm]
    have := Blocks.memberRows_slice_cost r b.2.1.2.1.1 B.val (hbe_len.symm ▸ B.isLt)
      (hbl_stop B.val (hbe_len.symm ▸ B.isLt))
      (fun b' _ hlt => hbl_mono b' B.val hlt.le (hbe_len.symm ▸ B.isLt))
    rwa [hr_m] at this
  refine ⟨by rw [hbh_len, hq], ?_, ?_, ?_, ?_, ?_⟩
  · -- `count`
    intro i
    rcases blockIx_cases c i with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨B, rfl, _⟩
    · rw [hslice_flow e, (fiber_flow c hblk e).1]; rfl
    · rw [hslice_slack e, (fiber_slack c hblk e).1]; rfl
    · rw [hslice_cost B, List.length_map, hb_sl B, (fiber_cost c hblk B).1]
  · -- `member`
    intro i j
    rcases blockIx_cases c i with ⟨e, rfl, _⟩ | ⟨e, rfl, _⟩ | ⟨B, rfl, _⟩
    · -- Flow block `e`
      have hcard := (fiber_flow c hblk e).1
      have hj0 : j.val = 0 := by omega
      have hsymm := (fiber_flow c hblk e).2 j
      have hcoord_eq : Oracle.coordAt (y := c.s.y) c.hyp c.active.ipm.1.tau_pos.le
          ((ascOrder c (blockIx c (.inl e))).symm j).val = .inl e := by
        rw [hsymm, hcoord]
      rw [hslice_flow e, hj0]
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hprice := Blocks.decode_flowMemberR_price r e.val hSpos hDpos
      have hed : Coordinates.read r.2.1 e.val =
          ((I.G.tail e).val, (I.G.head e).val, (I.group e).val) := by
        simp [r, Blocks.toRowInput, Coordinates.read, hends, e.isLt]
      have hlin_e := hlin (.inl e)
      have hnumC_e : (numC I (.inl e)).val = e.val := by simp [numC, finSumFinEquiv]
      rw [hnumC_e] at hlin_e
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsymm, coordIx_flow_val]; rfl
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hflow e]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hlin_e.2]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hprice]
        dsimp only [r, Blocks.toRowInput] at hed ⊢
        rw [hed]
        change (FixedGrid.value x.2.1.1 (x.2.1.2.2.1.getD (I.G.head e).val default) -
            FixedGrid.value x.2.1.1 (x.2.1.2.2.1.getD (I.G.tail e).val default)) +
            FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1.getD e.val default) -
            FixedGrid.value x.1.2.2.2.2.1 (x.1.2.2.2.2.2.1.getD e.val default) *
              FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2.getD (I.group e).val default) = _
        rw [← hyBal (I.G.head e), ← hyBal (I.G.tail e), ← hyCap e, hcoeff.2 e,
          ← hyLoad (I.group e)]
        rfl
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]
        change (decode (((1, 0), 1) : Ratio) : ℝ) = _
        rw [decode_pos_ratio]
        simp [BlockInstance.mult]
    · -- Slack block `e`
      have hcard := (fiber_slack c hblk e).1
      have hj0 : j.val = 0 := by omega
      have hsymm := (fiber_slack c hblk e).2 j
      rw [hslice_slack e, hj0]
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hlin_e := hlin (.inr (.inl e))
      have hnumC_e : (numC I (.inr (.inl e))).val = I.m + e.val := by simp [numC, finSumFinEquiv]
      rw [hnumC_e] at hlin_e
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsymm, coordIx_slack_val]; exact congrArg (· + e.val) hr_m
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hslack e]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hlin_e.2]
        change (decode (((Coordinates.read x.2.2.2 (r.1.1 + e.val)).1, 0),
          (Coordinates.read x.2.2.2 (r.1.1 + e.val)).2) : ℝ) = _
        rw [hr_m]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]
        change (decode (normRatio (Coordinates.read x.2.1.2.2.2.1 e.val) x.2.1.1) : ℝ) = _
        rw [decode_normRatio_value]
        change FixedGrid.value x.2.1.1 (x.2.1.2.2.2.1.getD e.val default) = _
        rw [← hyCap e]; rfl
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]
        change (decode (((1, 0), 1) : Ratio) : ℝ) = _
        rw [decode_pos_ratio]
        simp [BlockInstance.mult]
    · -- Cost block `B`
      obtain ⟨hsz, hfib⟩ := fiber_cost c hblk B
      obtain ⟨l, hl_val, hl_blk, hsymm⟩ := hfib j
      have hj_lt : j.val < (Segments.slice b.2.1.2.1 B.val).length := by
        rw [hb_sl B]; omega
      have hm_eq : (Segments.slice b.2.2 (blockIx c (.inr (.inr B))).val).getD j.val default =
          Blocks.loadMemberR r l.val := by
        rw [hslice_cost B, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hj_lt, Option.map_some, Option.getD_some]
        congr 1
        rw [hl_val, ← hb_sl B, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt,
          Option.getD_some]
      rw [hm_eq]
      have hlin_l := hlin (.inr (.inr l))
      have hnumC_l : (numC I (.inr (.inr l))).val = I.m + I.m + l.val := by
        simp [numC, finSumFinEquiv]; omega
      rw [hnumC_l] at hlin_l
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hsymm, coordIx_load_val]; change r.1.1 + r.1.1 + l.val = _; rw [hr_m]
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hload l]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]; rw [hlin_l.2]
        change (decode (((Coordinates.read x.2.2.2 (r.1.1 + r.1.1 + l.val)).1, 0),
          (Coordinates.read x.2.2.2 (r.1.1 + r.1.1 + l.val)).2) : ℝ) = _
        rw [hr_m]
        exact decode_pos_ratio _ _
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]
        change (decode (normRatio (Coordinates.read x.2.1.2.2.2.2 l.val) x.2.1.1) : ℝ) = _
        rw [decode_normRatio_value]
        change FixedGrid.value x.2.1.1 (x.2.1.2.2.2.2.getD l.val default) = _
        rw [← hyLoad l]; rfl
      · unfold src Oracle.sourceData; dsimp only
        erw [hsymm, hcoord]
        change (decode (((Coordinates.read b.1.1 l.val, 0), 1) : Ratio) : ℝ) = _
        rw [decode_pos_ratio, hg_sz l]
        simp [BlockInstance.mult]
  · -- `scalar`
    intro i
    exact ⟨hh_sc, hα_sc, hτ_sc⟩
  · -- `loads`
    intro i
    have hi : i.val < I.m + I.m + I.K := hq.symm ▸ i.isLt
    change decide ((blockHeads.getD i.val default).2.1 ≠ 0) =
      Oracle.isLoadKey I (Oracle.blockAt _ _ i)
    rw [hbh_ld i.val hi]
    rcases blockIx_cases c i with ⟨e, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨B, rfl, hB⟩
    · rw [hblock, if_pos (by omega)]; rfl
    · rw [hblock, if_pos (by omega)]; rfl
    · rw [hblock, if_neg (by omega)]; rfl
  · -- `cost`
    intro i hld hsz
    obtain ⟨B, hw, hBi, hloc, _⟩ := hcost.2 i hld hsz
    refine ⟨B, hw, ?_, hloc⟩
    have hi : i.val < I.m + I.m + I.K := hq.symm ▸ i.isLt
    change (blockHeads.getD i.val default).1 = B.val
    rw [hbh_id i.val hi, if_neg (by omega)]
    omega

end

end BlockFlow.Word.Setup.BlocksProof
