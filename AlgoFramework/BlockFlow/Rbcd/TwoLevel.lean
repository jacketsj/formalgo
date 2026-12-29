import BlockFlow.Rbcd.Drift

/-!
# The paper's two-level sampler (task G14; paper §5.2 "Sampling", the leaf table)

Block rates `R_i` are never maintained. Leaves:
* price `j`, weight `P_j`;
* block `i`, weight `200 (b_i + ‖F_i(0)‖₁)`;
* column `j`, weight `200 a_j Σ_i m_ij`; when drawn, a second draw picks block `i` with
  probability proportional to `m_ij` (fixed prefix sums of column `j`).

With two uniform draws `(x₁, x₂) ∈ Fin D × Fin D` and threshold selection at each level, every
option `k` (price `j` or block `i`) is selected by `D² w_k / B' ± (D+1)(L+2)` draws, where `w`
is `optWeight` (so block `i` has weight `R_i`) and `L` bounds the number of columns touching a
block. The general drift lemma (R5g) turns this into the same contraction with error
`((D+1)(L+2)/D²) Σ_k (E_k + E)`.

Frozen (manager-written, PLAN D11).
-/

namespace BlockFlow.Rbcd.SaddleSystem

open BlockFlow Finset

variable (S : SaddleSystem)

/-- Column total `T_j = Σ_i m_ij`. -/
def colTotal (j : Fin S.p) : ℝ := ∑ i, S.mBlock i j

/-- Leaf weights: prices, then block leaves, then column leaves. -/
def leafWeight (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Fin (S.p + S.q + S.p) → ℝ :=
  Fin.addCases
    (Fin.addCases (S.priceRate r v)
      (fun i => 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)))
    (fun j => 200 * S.aCoef v j * S.colTotal j)

/-- The option selected by two draws (`none` = idle). -/
noncomputable def sel2 (B' : ℝ) (D : ℕ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (x : Fin D × Fin D) : Option (Fin (S.p + S.q)) :=
  match Gen.Selection.select D B' (S.leafWeight r v) x.1 with
  | none => none
  | some l =>
      Fin.addCases
        (Fin.addCases (fun j => some (Fin.castAdd S.q j)) (fun i => some (Fin.natAdd S.p i)))
        (fun j => if 0 < S.colTotal j then
            (Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x.2).map
              (Fin.natAdd S.p)
          else none) l

private lemma g14_sum_lt_succ {K : ℕ} (w : Fin K → ℝ) (k : Fin K) :
    (∑ i : Fin K with i.val < k.val + 1, w i)
      = (∑ i : Fin K with i.val < k.val, w i) + w k := by
  have hm : k ∉ Finset.univ.filter (fun i : Fin K => i.val < k.val) := by simp
  have hs : Finset.univ.filter (fun i : Fin K => i.val < k.val + 1) =
      insert k (Finset.univ.filter (fun i : Fin K => i.val < k.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases lt_or_eq_of_le (by omega : i.val ≤ k.val) with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · intro hi
      rcases hi with rfl | hi
      · omega
      · omega
  rw [hs, Finset.sum_insert hm, add_comm]

-- Sketch: zero weight is never selected (equal thresholds give an empty interval); this
-- strengthens `card_select` (which only gives ≤ 1) where needed.
/-- A zero-weight option is never selected. -/
theorem select_zero {K D : ℕ} {B : ℝ} {w : Fin K → ℝ} {k : Fin K} (hk : w k = 0) (x : Fin D) :
    Gen.Selection.select D B w x ≠ some k := by
  intro hsel
  have hmem : k ∈ univ.filter (fun l : Fin K =>
      Gen.Selection.threshold D B w l ≤ x.val ∧
        x.val < Gen.Selection.threshold D B w (l + 1)) := by
    have hmin : (univ.filter (fun l : Fin K =>
        Gen.Selection.threshold D B w l ≤ x.val ∧
          x.val < Gen.Selection.threshold D B w (l + 1))).min = (k : WithTop (Fin K)) := by
      unfold Gen.Selection.select at hsel
      exact hsel
    exact Finset.mem_of_min hmin
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hk1, hk2⟩ := hmem
  have hsum := g14_sum_lt_succ w k
  have hth : Gen.Selection.threshold D B w (k + 1) =
      Gen.Selection.threshold D B w k := by
    unfold Gen.Selection.threshold
    rw [hsum, hk, add_zero]
  omega

private lemma g14_mBlock_nonneg (i : Fin S.q) (j : Fin S.p) : 0 ≤ S.mBlock i j := by
  unfold mBlock
  exact Finset.sum_nonneg fun c _ => abs_nonneg _

private lemma g14_bCoef_nonneg (r : Fin S.N → ℝ) (i : Fin S.q) : 0 ≤ S.bCoef r i := by
  unfold bCoef
  have h1 : (0 : ℝ) ≤ ((univ.filter fun c => S.blk c = i).card : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c with S.blk c = i, |r c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  linarith

private lemma g14_aCoef_nonneg (v : Fin S.p → ℝ) (j : Fin S.p) : 0 ≤ S.aCoef v j := by
  unfold aCoef
  linarith [abs_nonneg (v j)]

private lemma g14_priceRate_nonneg (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ S.priceRate r v j := by
  unfold priceRate
  have ha := g14_aCoef_nonneg S v j
  have hg : 0 ≤ |S.g j| := abs_nonneg _
  have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (g14_mBlock_nonneg S i j) (g14_bCoef_nonneg S r i)
  positivity

private lemma g14_blockRate_nonneg (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    0 ≤ S.blockRate r v i := by
  unfold blockRate
  have hb := g14_bCoef_nonneg S r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  have hs : 0 ≤ ∑ j, S.mBlock i j * S.aCoef v j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (g14_mBlock_nonneg S i j) (g14_aCoef_nonneg S v j)
  positivity

private lemma g14_colTotal_nonneg (j : Fin S.p) : 0 ≤ S.colTotal j := by
  unfold colTotal
  exact Finset.sum_nonneg fun i _ => g14_mBlock_nonneg S i j

private lemma g14_blockLeaf_nonneg (r : Fin S.N → ℝ) (i : Fin S.q) :
    0 ≤ 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|) := by
  have hb := g14_bCoef_nonneg S r i
  have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  positivity

private lemma g14_colLeaf_nonneg (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ 200 * S.aCoef v j * S.colTotal j := by
  have ha := g14_aCoef_nonneg S v j
  have ht := g14_colTotal_nonneg S j
  positivity

private lemma g14_leafWeight_nonneg (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∀ k, 0 ≤ S.leafWeight r v k := by
  intro k
  refine Fin.addCases (motive := fun k => 0 ≤ S.leafWeight r v k) ?_ ?_ k
  · intro l
    refine Fin.addCases (motive := fun l => 0 ≤ S.leafWeight r v (Fin.castAdd S.p l)) ?_ ?_ l
    · intro j
      simp only [leafWeight, Fin.addCases_left]
      exact g14_priceRate_nonneg S r v j
    · intro i
      simp only [leafWeight, Fin.addCases_left, Fin.addCases_right]
      exact g14_blockLeaf_nonneg S r i
  · intro j
    simp only [leafWeight, Fin.addCases_right]
    exact g14_colLeaf_nonneg S v j

private lemma g14_sum_colLeaf (v : Fin S.p → ℝ) :
    (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j)
      = ∑ i : Fin S.q, 200 * (∑ j, S.mBlock i j * S.aCoef v j) := by
  have h1 : ∀ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j
      = ∑ i : Fin S.q, 200 * (S.mBlock i j * S.aCoef v j) := by
    intro j
    unfold colTotal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j)
        = ∑ j : Fin S.p, ∑ i : Fin S.q, 200 * (S.mBlock i j * S.aCoef v j) := by
          apply Finset.sum_congr rfl
          intro j _
          exact h1 j
    _ = ∑ i : Fin S.q, ∑ j : Fin S.p, 200 * (S.mBlock i j * S.aCoef v j) := by
          rw [Finset.sum_comm]
    _ = ∑ i : Fin S.q, 200 * (∑ j, S.mBlock i j * S.aCoef v j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]

private lemma g14_blockRate_eq (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    S.blockRate r v i =
      200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)
        + 200 * (∑ j, S.mBlock i j * S.aCoef v j) := by
  unfold blockRate
  ring

private lemma g14_sum_leafWeight (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∑ k, S.leafWeight r v k = S.totalRate r v := by
  unfold leafWeight totalRate
  rw [Fin.sum_univ_add]
  have hleft : (∑ l : Fin (S.p + S.q),
      Fin.addCases (Fin.addCases (S.priceRate r v)
        (fun i => 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)))
        (fun j => 200 * S.aCoef v j * S.colTotal j) (Fin.castAdd S.p l))
      = (∑ j : Fin S.p, S.priceRate r v j)
        + (∑ i : Fin S.q, 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) := by
    simp only [Fin.addCases_left]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
  have hright : (∑ j : Fin S.p,
      Fin.addCases (Fin.addCases (S.priceRate r v)
        (fun i => 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)))
        (fun j => 200 * S.aCoef v j * S.colTotal j) (Fin.natAdd (S.p + S.q) j))
      = ∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.addCases_right]
  rw [hleft, hright]
  have hblock : (∑ i : Fin S.q, S.blockRate r v i)
      = (∑ i : Fin S.q, 200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|))
        + ∑ i : Fin S.q, 200 * (∑ j, S.mBlock i j * S.aCoef v j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact g14_blockRate_eq S r v i
  rw [hblock, ← g14_sum_colLeaf S v]
  ring

private noncomputable def g14_second (B' : ℝ) (D : ℕ) (r : Fin S.N → ℝ)
    (v : Fin S.p → ℝ) (l : Fin (S.p + S.q + S.p)) (x2 : Fin D) : Option (Fin (S.p + S.q)) :=
  Fin.addCases
    (Fin.addCases
      (fun j (_ : Fin D) => some (Fin.castAdd S.q j))
      (fun i (_ : Fin D) => some (Fin.natAdd S.p i)))
    (fun j (_ : Fin D) =>
      if 0 < S.colTotal j then
        (Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x2).map
          (Fin.natAdd S.p)
      else none) l x2

private lemma g14_sel2_eq (B' : ℝ) (D : ℕ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (x : Fin D × Fin D) :
    S.sel2 B' D r v x =
      match Gen.Selection.select D B' (S.leafWeight r v) x.1 with
      | none => none
      | some l => S.g14_second B' D r v l x.2 := by
  unfold sel2 g14_second
  cases h : Gen.Selection.select D B' (S.leafWeight r v) x.1 with
  | none => rfl
  | some l =>
    dsimp only
    refine Fin.addCases ?_ ?_ l
    · intro l'
      refine Fin.addCases ?_ ?_ l'
      · intro j
        simp only [Fin.addCases_left, Fin.addCases_right]
      · intro i
        simp only [Fin.addCases_left, Fin.addCases_right]
    · intro j
      simp only [Fin.addCases_left, Fin.addCases_right]

private lemma g14_castAdd_ne_natAdd {m n : ℕ} (j : Fin m) (i : Fin n) :
    Fin.castAdd n j ≠ Fin.natAdd m i := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

private lemma g14_card_filter_univ {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) = ∑ x : α, if P x then 1 else 0 := by
  rw [← Finset.sum_filter (s := (univ : Finset α)) (p := P) (f := fun _ => (1 : ℝ))]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma g14_count_sel2 (B' : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (D : ℕ) (k : Fin (S.p + S.q)) :
    ((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k).card : ℝ)
      = ∑ l : Fin (S.p + S.q + S.p),
          ((univ.filter fun x1 : Fin D =>
              Gen.Selection.select D B' (S.leafWeight r v) x1 = some l).card : ℝ) *
          ((univ.filter fun x2 : Fin D => S.g14_second B' D r v l x2 = some k).card : ℝ) := by
  classical
  rw [g14_card_filter_univ (fun x : Fin D × Fin D => S.sel2 B' D r v x = some k)]
  rw [Fintype.sum_prod_type]
  have hpoint : ∀ x1 : Fin D,
      (∑ x2 : Fin D, if S.sel2 B' D r v (x1, x2) = some k then (1 : ℝ) else 0) =
        ∑ l : Fin (S.p + S.q + S.p),
          if Gen.Selection.select D B' (S.leafWeight r v) x1 = some l then
            ∑ x2 : Fin D, if S.g14_second B' D r v l x2 = some k then (1 : ℝ) else 0
          else 0 := by
    intro x1
    have hsel_eq : ∀ x2 : Fin D, S.sel2 B' D r v (x1, x2) =
        match Gen.Selection.select D B' (S.leafWeight r v) x1 with
        | none => none
        | some l => S.g14_second B' D r v l x2 := fun x2 => S.g14_sel2_eq B' D r v (x1, x2)
    cases hsel : Gen.Selection.select D B' (S.leafWeight r v) x1 with
    | none =>
      have : (∑ x2 : Fin D, if S.sel2 B' D r v (x1, x2) = some k then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x2 _
        rw [hsel_eq x2, hsel]
        simp
      rw [this]
      symm
      apply Finset.sum_eq_zero
      intro l _
      simp [hsel]
    | some l0 =>
      have hlhs : (∑ x2 : Fin D, if S.sel2 B' D r v (x1, x2) = some k then (1 : ℝ) else 0) =
          ∑ x2 : Fin D, if S.g14_second B' D r v l0 x2 = some k then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x2 _
        rw [hsel_eq x2, hsel]
      rw [hlhs]
      symm
      rw [Finset.sum_eq_single l0]
      · simp
      · intro l _ hne
        have hneq : ¬ (some l0 = some l) := by
          intro h
          exact hne (Option.some.inj h).symm
        rw [if_neg hneq]
      · intro h
        exact absurd (Finset.mem_univ l0) h
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [g14_card_filter_univ
    (fun x2 : Fin D => S.g14_second B' D r v l x2 = some k)]
  try ring

private lemma g14_count_price {B' : ℝ} (hB' : 0 < B') (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (htot : S.totalRate r v ≤ B') {D L : ℕ}
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L) (j : Fin S.p) :
    |((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.castAdd S.q j)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.castAdd S.q j) / B'| ≤ (D + 1) * (L + 2) := by
  classical
  set l0 : Fin (S.p + S.q + S.p) :=
    Fin.castAdd S.p (Fin.castAdd S.q j) with hl0
  have hsec : ∀ l : Fin (S.p + S.q + S.p),
      ((univ.filter fun x2 : Fin D =>
          S.g14_second B' D r v l x2 = some (Fin.castAdd S.q j)).card : ℝ)
        = if l = l0 then (D : ℝ) else 0 := by
    intro l
    refine Fin.addCases (motive := fun l =>
      ((univ.filter fun x2 : Fin D =>
          S.g14_second B' D r v l x2 = some (Fin.castAdd S.q j)).card : ℝ)
        = if l = l0 then (D : ℝ) else 0) ?_ ?_ l
    · intro l'
      refine Fin.addCases (motive := fun l' =>
        ((univ.filter fun x2 : Fin D =>
            S.g14_second B' D r v (Fin.castAdd S.p l') x2 =
              some (Fin.castAdd S.q j)).card : ℝ)
          = if Fin.castAdd S.p l' = l0 then (D : ℝ) else 0) ?_ ?_ l'
      · intro j'
        simp only [g14_second, Fin.addCases_left, Fin.addCases_right]
        by_cases hj : j' = j
        · subst hj
          simp [l0]
        · have hneq : Fin.castAdd S.q j' ≠ Fin.castAdd S.q j := by
            intro h
            exact hj (Fin.castAdd_inj.mp h)
          have hlneq : Fin.castAdd S.p (Fin.castAdd S.q j') ≠ l0 := by
            intro h
            exact hneq (Fin.castAdd_inj.mp h)
          simp [hneq, hlneq]
      · intro i'
        simp only [g14_second, Fin.addCases_left, Fin.addCases_right]
        have hneq : Fin.natAdd S.p i' ≠ Fin.castAdd S.q j :=
          (g14_castAdd_ne_natAdd j i').symm
        have hlneq : Fin.castAdd S.p (Fin.natAdd S.p i') ≠ l0 := by
          intro h
          exact hneq (Fin.castAdd_inj.mp h)
        simp [hneq, hlneq]
    · intro j'
      simp only [g14_second, Fin.addCases_right]
      have hT : (0 < S.colTotal j') = False ∨ 0 < S.colTotal j' := by
        by_cases h : 0 < S.colTotal j'
        · exact Or.inr h
        · exact Or.inl (eq_false h)
      rcases hT with hT | hT
      · simp only [hT, if_false]
        have hlneq : Fin.natAdd (S.p + S.q) j' ≠ l0 := by
          intro h
          exact g14_castAdd_ne_natAdd (j := Fin.castAdd S.q j) (i := j') h.symm
        simp [hlneq]
      · simp only [if_pos hT]
        have hfilter : (univ.filter fun x2 : Fin D =>
            (Gen.Selection.select D (S.colTotal j') (fun i => S.mBlock i j') x2).map
              (Fin.natAdd S.p) = some (Fin.castAdd S.q j)) = ∅ := by
          ext x2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          cases hsel : Gen.Selection.select D (S.colTotal j')
              (fun i => S.mBlock i j') x2 with
          | none => simp [hsel]
          | some i =>
            simp only [hsel, Option.map_some, Option.some.injEq]
            exact (g14_castAdd_ne_natAdd j i).symm
        rw [hfilter]
        simp only [Finset.card_empty, Nat.cast_zero]
        have hlneq : Fin.natAdd (S.p + S.q) j' ≠ l0 := by
          intro h
          exact g14_castAdd_ne_natAdd (j := Fin.castAdd S.q j) (i := j') h.symm
        simp [hlneq]
  have hcount := S.g14_count_sel2 B' r v D (Fin.castAdd S.q j)
  have hsum : (∑ l : Fin (S.p + S.q + S.p),
      ((univ.filter fun x1 : Fin D =>
          Gen.Selection.select D B' (S.leafWeight r v) x1 = some l).card : ℝ) *
        ((univ.filter fun x2 : Fin D =>
          S.g14_second B' D r v l x2 = some (Fin.castAdd S.q j)).card : ℝ))
      = (∑ l : Fin (S.p + S.q + S.p),
          ((univ.filter fun x1 : Fin D =>
            Gen.Selection.select D B' (S.leafWeight r v) x1 = some l).card : ℝ) *
            (if l = l0 then (D : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro l _
    rw [hsec l]
  rw [hsum] at hcount
  have hcollapse : (∑ l : Fin (S.p + S.q + S.p),
      ((univ.filter fun x1 : Fin D =>
        Gen.Selection.select D B' (S.leafWeight r v) x1 = some l).card : ℝ) *
          (if l = l0 then (D : ℝ) else 0))
      = ((univ.filter fun x1 : Fin D =>
          Gen.Selection.select D B' (S.leafWeight r v) x1 = some l0).card : ℝ) * D := by
    rw [Finset.sum_eq_single l0]
    · simp [mul_comm]
    · intro l _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ l0) h
  rw [hcollapse] at hcount
  have hleaf0 : S.leafWeight r v l0 = S.priceRate r v j := by
    simp [l0, leafWeight, Fin.addCases_left]
  have hcard := Gen.Selection.card_select D hB' (w := S.leafWeight r v)
    (S.g14_leafWeight_nonneg r v)
    (by
      rw [g14_sum_leafWeight S r v]
      exact htot) l0
  have hprice : S.optWeight r v (Fin.castAdd S.q j) = S.priceRate r v j := by
    simp [optWeight, Fin.addCases_left]
  have hcard' : |((univ.filter fun x1 : Fin D =>
      Gen.Selection.select D B' (S.leafWeight r v) x1 = some l0).card : ℝ) -
        (D : ℝ) * S.priceRate r v j / B'| ≤ 1 := by
    rw [← hleaf0]
    exact hcard
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have habsdiff :
      ((univ.filter fun x : Fin D × Fin D =>
          S.sel2 B' D r v x = some (Fin.castAdd S.q j)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.castAdd S.q j) / B'
      = (((univ.filter fun x1 : Fin D =>
          Gen.Selection.select D B' (S.leafWeight r v) x1 = some l0).card : ℝ) -
          (D : ℝ) * S.priceRate r v j / B') * D := by
    rw [hcount, hprice]
    ring
  rw [habsdiff, abs_mul, abs_of_nonneg hDnonneg]
  calc
    |((univ.filter fun x1 : Fin D =>
        Gen.Selection.select D B' (S.leafWeight r v) x1 = some l0).card : ℝ) -
        (D : ℝ) * S.priceRate r v j / B'| * D
        ≤ 1 * D := mul_le_mul_of_nonneg_right hcard' hDnonneg
    _ ≤ ((D : ℝ) + 1) * (L + 2) := by
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith

set_option maxHeartbeats 1000000 in
private lemma g14_count_block {B' : ℝ} (hB' : 0 < B') (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (htot : S.totalRate r v ≤ B') {D L : ℕ}
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L) (i : Fin S.q) :
    |((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.natAdd S.p i) / B'| ≤ (D + 1) * (L + 2) := by
  classical
  have hw_nonneg := S.g14_leafWeight_nonneg r v
  have hw_tot : (∑ l, S.leafWeight r v l) ≤ B' := by
    rw [g14_sum_leafWeight S r v]
    exact htot
  set Cf : Fin (S.p + S.q + S.p) → ℝ := fun l =>
    ((univ.filter fun x1 : Fin D =>
      Gen.Selection.select D B' (S.leafWeight r v) x1 = some l).card : ℝ) with hCf
  set G : Fin S.p → ℝ := fun j =>
    ((univ.filter fun x2 : Fin D =>
      Gen.Selection.select D (S.colTotal j) (fun k => S.mBlock k j) x2 = some i).card : ℝ) with hG
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hsec_price : ∀ j' : Fin S.p,
      ((univ.filter fun x2 : Fin D =>
        S.g14_second B' D r v (Fin.castAdd S.p (Fin.castAdd S.q j')) x2 =
          some (Fin.natAdd S.p i)).card : ℝ) = 0 := by
    intro j'
    have hfilter : (univ.filter fun x2 : Fin D =>
        S.g14_second B' D r v (Fin.castAdd S.p (Fin.castAdd S.q j')) x2 =
          some (Fin.natAdd S.p i)) = ∅ := by
      ext x2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      simp only [g14_second, Fin.addCases_left, Fin.addCases_right, Option.some.injEq]
      exact g14_castAdd_ne_natAdd j' i
    rw [hfilter]
    simp
  have hsec_block : ∀ i' : Fin S.q,
      ((univ.filter fun x2 : Fin D =>
        S.g14_second B' D r v (Fin.castAdd S.p (Fin.natAdd S.p i')) x2 =
          some (Fin.natAdd S.p i)).card : ℝ) = if i' = i then (D : ℝ) else 0 := by
    intro i'
    simp only [g14_second, Fin.addCases_left, Fin.addCases_right]
    by_cases hi : i' = i
    · subst hi
      simp
    · have hneq : Fin.natAdd S.p i' ≠ Fin.natAdd S.p i := by
        intro h
        exact hi ((Fin.natAdd_inj S.p).mp h)
      simp [hi, hneq]
  have hsec_col : ∀ j' : Fin S.p,
      ((univ.filter fun x2 : Fin D =>
        S.g14_second B' D r v (Fin.natAdd (S.p + S.q) j') x2 =
          some (Fin.natAdd S.p i)).card : ℝ) =
        if 0 < S.colTotal j' then G j' else 0 := by
    intro j'
    by_cases hT : 0 < S.colTotal j'
    · simp only [g14_second, Fin.addCases_right, if_pos hT]
      have hfilt : (univ.filter fun x2 : Fin D =>
          Option.map (Fin.natAdd S.p)
            (Gen.Selection.select D (S.colTotal j') (fun k => S.mBlock k j') x2) =
            some (Fin.natAdd S.p i)) =
          (univ.filter fun x2 : Fin D =>
            Gen.Selection.select D (S.colTotal j') (fun k => S.mBlock k j') x2 = some i) := by
        ext x2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hsel : Gen.Selection.select D (S.colTotal j') (fun k => S.mBlock k j') x2 with
        | none => simp
        | some i' =>
          simp only [Option.map_some, Option.some.injEq]
          constructor
          · intro h
            exact (Fin.natAdd_inj S.p).mp h
          · intro h
            rw [h]
      have hGeq : G j' = ((univ.filter fun x2 : Fin D =>
          Gen.Selection.select D (S.colTotal j') (fun k => S.mBlock k j') x2 = some i).card : ℝ) := by
        rw [hG]
      rw [hfilt]
    · simp [g14_second, Fin.addCases_right, hT]
  have hcount : ((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ)
      = ∑ l : Fin (S.p + S.q + S.p),
          Cf l * ((univ.filter fun x2 : Fin D =>
            S.g14_second B' D r v l x2 = some (Fin.natAdd S.p i)).card : ℝ) := by
    have h := S.g14_count_sel2 B' r v D (Fin.natAdd S.p i)
    rw [h]
  have hdecomp_count :
      ((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ)
        = Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) * D
          + ∑ j : Fin S.p, Cf (Fin.natAdd (S.p + S.q) j) *
              (if 0 < S.colTotal j then G j else 0) := by
    rw [hcount]
    rw [Fin.sum_univ_add]
    have hleft : (∑ l : Fin (S.p + S.q),
        Cf (Fin.castAdd S.p l) *
          ((univ.filter fun x2 : Fin D =>
            S.g14_second B' D r v (Fin.castAdd S.p l) x2 =
              some (Fin.natAdd S.p i)).card : ℝ))
        = Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) * D := by
      rw [Fin.sum_univ_add]
      have hp : (∑ j : Fin S.p,
          Cf (Fin.castAdd S.p (Fin.castAdd S.q j)) *
            ((univ.filter fun x2 : Fin D =>
              S.g14_second B' D r v (Fin.castAdd S.p (Fin.castAdd S.q j)) x2 =
                some (Fin.natAdd S.p i)).card : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hsec_price j]
        ring
      have hb : (∑ i' : Fin S.q,
          Cf (Fin.castAdd S.p (Fin.natAdd S.p i')) *
            ((univ.filter fun x2 : Fin D =>
              S.g14_second B' D r v (Fin.castAdd S.p (Fin.natAdd S.p i')) x2 =
                some (Fin.natAdd S.p i)).card : ℝ))
          = Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) * D := by
        rw [Finset.sum_congr rfl (fun i' _ => by rw [hsec_block i'])]
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hp, hb, zero_add]
    have hright : (∑ j : Fin S.p,
        Cf (Fin.natAdd (S.p + S.q) j) *
          ((univ.filter fun x2 : Fin D =>
            S.g14_second B' D r v (Fin.natAdd (S.p + S.q) j) x2 =
              some (Fin.natAdd S.p i)).card : ℝ))
        = ∑ j : Fin S.p, Cf (Fin.natAdd (S.p + S.q) j) *
            (if 0 < S.colTotal j then G j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hsec_col j]
    rw [hleft, hright]
  -- card_select bounds
  have hcard_leaf (l : Fin (S.p + S.q + S.p)) :
      |Cf l - (D : ℝ) * S.leafWeight r v l / B'| ≤ 1 := by
    have hc := Gen.Selection.card_select D hB' (w := S.leafWeight r v) hw_nonneg hw_tot l
    simpa only [hCf] using hc
  have hCb : |Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) -
      (D : ℝ) * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B'| ≤ 1 := by
    have h := hcard_leaf (Fin.castAdd S.p (Fin.natAdd S.p i))
    have hval : S.leafWeight r v (Fin.castAdd S.p (Fin.natAdd S.p i)) =
        200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|) := by
      simp [leafWeight, Fin.addCases_left, Fin.addCases_right]
    rw [hval] at h
    exact h
  have hCc : ∀ j : Fin S.p,
      |Cf (Fin.natAdd (S.p + S.q) j) -
        (D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B'| ≤ 1 := by
    intro j
    have h := hcard_leaf (Fin.natAdd (S.p + S.q) j)
    have hval : S.leafWeight r v (Fin.natAdd (S.p + S.q) j) =
        200 * S.aCoef v j * S.colTotal j := by
      simp [leafWeight, Fin.addCases_right]
    rw [hval] at h
    exact h
  have hG_bound : ∀ j : Fin S.p, 0 < S.colTotal j →
      |G j - (D : ℝ) * S.mBlock i j / S.colTotal j| ≤ 1 := by
    intro j hT
    have h := Gen.Selection.card_select D hT (w := fun k : Fin S.q => S.mBlock k j)
      (fun k => g14_mBlock_nonneg S k j) (by unfold colTotal; rfl) i
    simpa only [hG] using h
  have hcolLeaf_nonneg : ∀ j : Fin S.p, 0 ≤ 200 * S.aCoef v j * S.colTotal j :=
    fun j => g14_colLeaf_nonneg S v j
  have hsum_col_le_B : (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j) ≤ B' := by
    have hle_total : (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j) ≤
        S.totalRate r v := by
      let f : Fin S.p → Fin (S.p + S.q + S.p) := fun j => Fin.natAdd (S.p + S.q) j
      have hsubset : (univ.image f) ⊆ (univ : Finset (Fin (S.p + S.q + S.p))) := by simp
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun k _ _ => hw_nonneg k)
      rw [Finset.sum_image] at h1
      · calc
          (∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j)
              = ∑ j : Fin S.p, S.leafWeight r v (f j) := by
                apply Finset.sum_congr rfl
                intro j _
                simp [f, leafWeight, Fin.addCases_right]
          _ ≤ ∑ k : Fin (S.p + S.q + S.p), S.leafWeight r v k := h1
          _ = S.totalRate r v := g14_sum_leafWeight S r v
      · intro j _ j' _ h
        exact (Fin.natAdd_inj (S.p + S.q)).mp h
    exact le_trans hle_total htot
  -- per-column error bound
  have hterm_bound : ∀ j : Fin S.p,
      |Cf (Fin.natAdd (S.p + S.q) j) *
          (if 0 < S.colTotal j then G j else 0) -
          (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'|
        ≤ if S.mBlock i j ≠ 0 then
            (D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1
          else 0 := by
    intro j
    by_cases hm0 : S.mBlock i j = 0
    · have hm0' : ¬ S.mBlock i j ≠ 0 := by simp [hm0]
      simp only [hm0', if_false]
      have htarget : (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B' = 0 := by
        rw [hm0]; ring
      by_cases hT : 0 < S.colTotal j
      · have hGzero : G j = 0 := by
          have hfilt : (univ.filter fun x2 : Fin D =>
              Gen.Selection.select D (S.colTotal j) (fun k => S.mBlock k j) x2 = some i) = ∅ := by
            ext x2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact select_zero (K := S.q) (D := D) (B := S.colTotal j)
              (w := fun k => S.mBlock k j) (k := i) hm0 x2
          simp only [hG, hfilt, Finset.card_empty, Nat.cast_zero]
        simp [hGzero, htarget]
      · simp [hT, htarget]
    · have hT : 0 < S.colTotal j := by
        have hnonneg := g14_mBlock_nonneg S i j
        have hle : S.mBlock i j ≤ S.colTotal j := by
          unfold colTotal
          exact Finset.single_le_sum (fun k _ => g14_mBlock_nonneg S k j) (Finset.mem_univ i)
        have hpos : 0 < S.mBlock i j := lt_of_le_of_ne hnonneg (Ne.symm hm0)
        linarith
      have hne : S.mBlock i j ≠ 0 := hm0
      simp only [hne, if_true, if_pos hT]
      set CL := 200 * S.aCoef v j * S.colTotal j with hCL
      set m := S.mBlock i j with hm
      set Ccj := Cf (Fin.natAdd (S.p + S.q) j) with hCcj
      set Gg := G j with hGg
      set X : ℝ := (D : ℝ) * CL / B' with hX
      set Y : ℝ := (D : ℝ) * m / S.colTotal j with hY
      have hX_nonneg : 0 ≤ X := by
        have hCLn : 0 ≤ CL := hcolLeaf_nonneg j
        positivity
      have hm_nonneg : 0 ≤ m := g14_mBlock_nonneg S i j
      have hm_le_T : m ≤ S.colTotal j := by
        unfold colTotal
        exact Finset.single_le_sum (fun k _ => g14_mBlock_nonneg S k j) (Finset.mem_univ i)
      have hY_nonneg : 0 ≤ Y := by
        positivity
      have hY_le_D : Y ≤ D := by
        rw [hY]
        rw [div_le_iff₀ hT]
        have hmul : (D : ℝ) * m ≤ (D : ℝ) * S.colTotal j :=
          mul_le_mul_of_nonneg_left hm_le_T hDnonneg
        linarith
      have hCc' : |Ccj - X| ≤ 1 := by
        rw [hCcj, hX, hCL]
        exact hCc j
      have hG' : |Gg - Y| ≤ 1 := by
        rw [hGg, hY, hm]
        exact hG_bound j hT
      have hXY : X * Y = (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B' := by
        rw [hX, hY, hm, hCL]
        field_simp [hT.ne', hB'.ne']
      have hdecomp : Ccj * Gg -
          (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'
          = X * (Gg - Y) + Y * (Ccj - X) + (Ccj - X) * (Gg - Y) := by
        rw [← hXY]
        ring
      have htri : |Ccj * Gg -
          (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'|
          ≤ X + Y + 1 := by
        rw [hdecomp]
        have h1 : |X * (Gg - Y) + Y * (Ccj - X) + (Ccj - X) * (Gg - Y)|
            ≤ |X * (Gg - Y)| + |Y * (Ccj - X)| + |(Ccj - X) * (Gg - Y)| := by
          calc
            |X * (Gg - Y) + Y * (Ccj - X) + (Ccj - X) * (Gg - Y)|
                ≤ |X * (Gg - Y) + Y * (Ccj - X)| + |(Ccj - X) * (Gg - Y)| :=
                  abs_add_le _ _
            _ ≤ |X * (Gg - Y)| + |Y * (Ccj - X)| + |(Ccj - X) * (Gg - Y)| := by
                  gcongr
                  exact abs_add_le _ _
        have h2 : |X * (Gg - Y)| ≤ X := by
          rw [abs_mul, abs_of_nonneg hX_nonneg]
          nlinarith [hX_nonneg, hG']
        have h3 : |Y * (Ccj - X)| ≤ Y := by
          rw [abs_mul, abs_of_nonneg hY_nonneg]
          nlinarith [hY_nonneg, hCc']
        have h4 : |(Ccj - X) * (Gg - Y)| ≤ 1 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (Ccj - X), abs_nonneg (Gg - Y), hCc', hG']
        linarith
      have hbound : |Ccj * Gg -
          (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'|
          ≤ (D : ℝ) * CL / B' + (D : ℝ) + 1 := by
        calc
          |Ccj * Gg -
            (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'|
              ≤ X + Y + 1 := htri
          _ ≤ X + D + 1 := by
                have : Y + 1 ≤ D + 1 := by linarith
                linarith
          _ = (D : ℝ) * CL / B' + (D : ℝ) + 1 := by rw [hX]
      simpa [hCL, hCcj, hGg, hne, hT] using hbound
  have hopt : S.optWeight r v (Fin.natAdd S.p i) = S.blockRate r v i := by
    simp [optWeight, Fin.addCases_right]
  have hblockRate_decomp :
      (D : ℝ) ^ 2 * S.blockRate r v i / B' =
        (D : ℝ) ^ 2 * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B'
          + ∑ j : Fin S.p,
              (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B' := by
    rw [g14_blockRate_eq S r v i]
    have h1 : (D : ℝ) ^ 2 *
        (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)
          + 200 * (∑ j, S.mBlock i j * S.aCoef v j)) / B'
        = (D : ℝ) ^ 2 * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B'
          + ((D : ℝ) ^ 2 * (200 * (∑ j, S.mBlock i j * S.aCoef v j))) / B' := by
      rw [mul_add, add_div]
    have h2 : ((D : ℝ) ^ 2 * (200 * (∑ j, S.mBlock i j * S.aCoef v j))) / B'
        = ∑ j : Fin S.p,
            (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B' := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h1, h2]
  let term : Fin S.p → ℝ := fun j =>
    Cf (Fin.natAdd (S.p + S.q) j) *
        (if 0 < S.colTotal j then G j else 0) -
      (D : ℝ) ^ 2 * (200 * S.aCoef v j * S.mBlock i j) / B'
  have hdiff_eq : ((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.natAdd S.p i) / B'
      = (Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) -
          (D : ℝ) * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B') * D
        + ∑ j : Fin S.p, term j := by
    rw [hdecomp_count, hopt, hblockRate_decomp, Finset.sum_sub_distrib]
    ring
  have hterm_abs : ∀ j : Fin S.p, |term j| ≤
      if S.mBlock i j ≠ 0 then
        (D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1
      else 0 := by
    intro j
    simpa [term] using hterm_bound j
  have hstep1 : |((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.natAdd S.p i) / B'|
      ≤ (D : ℝ) + ∑ j : Fin S.p, |term j| := by
    rw [hdiff_eq]
    have hCbD : |(Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) -
          (D : ℝ) * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B') * D|
        ≤ D := by
      rw [abs_mul, abs_of_nonneg hDnonneg]
      nlinarith [hCb]
    have hsumabs : |∑ j : Fin S.p, term j| ≤ ∑ j : Fin S.p, |term j| :=
      Finset.abs_sum_le_sum_abs _ _
    have htri := abs_add_le
      ((Cf (Fin.castAdd S.p (Fin.natAdd S.p i)) -
          (D : ℝ) * (200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|)) / B') * D)
      (∑ j : Fin S.p, term j)
    linarith
  have hsum_abs_le : ∑ j : Fin S.p, |term j| ≤ (D : ℝ) + (D + 1) * L := by
    let P : Fin S.p → Prop := fun j => S.mBlock i j ≠ 0
    have hzero : ∀ j : Fin S.p, ¬ P j → |term j| = 0 := by
      intro j hj
      have h := hterm_abs j
      have h' : |term j| ≤ 0 := by
        simpa [P, hj] using h
      exact le_antisymm h' (abs_nonneg _)
    have hfilter_eq : ∑ j : Fin S.p, |term j| =
        ∑ j ∈ (univ.filter P), |term j| := by
      rw [Finset.sum_filter (s := (univ : Finset (Fin S.p))) (p := P)
        (f := fun j => |term j|)]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hP : P j
      · simp [hP]
      · simp [hP, hzero j hP]
    rw [hfilter_eq]
    have hle_terms : ∑ j ∈ (univ.filter P), |term j| ≤
        ∑ j ∈ (univ.filter P),
          ((D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hP : P j := (Finset.mem_filter.mp hj).2
      have h := hterm_abs j
      simpa [P, hP] using h
    have hsum2 :
        ∑ j ∈ (univ.filter P),
          ((D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1)
          ≤ (D : ℝ) + (D + 1) * L := by
      have hrewrite : ∑ j ∈ (univ.filter P),
          ((D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1)
          = ((D : ℝ) / B') *
              (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j)
            + (((univ.filter P).card : ℕ) : ℝ) * ((D : ℝ) + 1) := by
        have hte : ∀ j : Fin S.p,
            (D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1
              = ((D : ℝ) / B') * (200 * S.aCoef v j * S.colTotal j) + ((D : ℝ) + 1) := by
          intro j
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
        calc
          ∑ j ∈ (univ.filter P),
              ((D : ℝ) * (200 * S.aCoef v j * S.colTotal j) / B' + (D : ℝ) + 1)
              = ∑ j ∈ (univ.filter P),
                  (((D : ℝ) / B') * (200 * S.aCoef v j * S.colTotal j) + ((D : ℝ) + 1)) := by
                apply Finset.sum_congr rfl
                intro j _
                exact hte j
          _ = ((D : ℝ) / B') *
                (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j)
              + (((univ.filter P).card : ℕ) : ℝ) * ((D : ℝ) + 1) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hCLfilter_le :
          (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j) ≤ B' := by
        calc
          (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j)
              ≤ ∑ j : Fin S.p, 200 * S.aCoef v j * S.colTotal j := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun j _ _ => hcolLeaf_nonneg j)
          _ ≤ B' := hsum_col_le_B
      have hcard_le_nat : (univ.filter P).card ≤ L := by
        simpa [P] using hL i
      have hcard_le : (((univ.filter P).card : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast hcard_le_nat
      have hDdiv : 0 ≤ (D : ℝ) / B' := by positivity
      have h1D : ((D : ℝ) / B') *
          (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j) ≤ D := by
        calc
          ((D : ℝ) / B') *
              (∑ j ∈ (univ.filter P), 200 * S.aCoef v j * S.colTotal j)
              ≤ ((D : ℝ) / B') * B' := mul_le_mul_of_nonneg_left hCLfilter_le hDdiv
          _ = D := by field_simp [hB'.ne']
      have h2 := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)
      rw [hrewrite]
      nlinarith
    linarith
  have hfinal : |((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.natAdd S.p i) / B'|
      ≤ (D : ℝ) + (D : ℝ) + (D + 1) * L := by
    linarith [hstep1, hsum_abs_le]
  calc
    |((univ.filter fun x : Fin D × Fin D =>
        S.sel2 B' D r v x = some (Fin.natAdd S.p i)).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v (Fin.natAdd S.p i) / B'|
        ≤ (D : ℝ) + (D : ℝ) + (D + 1) * L := hfinal
    _ ≤ ((D : ℝ) + 1) * (L + 2) := by
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith

-- Sketch: count over the product (`Finset.card_product`, `Fintype.card_prod`, sum over x₁ of the
-- x₂-counts). Price j: (D·P_j/B' ± 1)·D. Block i: block leaf (D·b'_i/B' ± 1)·D, plus for each
-- column j with m_ij ≠ 0: A_j·B_ij with A_j = D c_j/B' ± 1 (c_j = column leaf weight) and
-- B_ij = D m_ij/T_j ± 1 (`card_select` at total T_j > 0); A_j B_ij = D² 200 a_j m_ij / B' ±
-- (D m_ij/T_j + D c_j/B' + 1) ≤ … ; columns with m_ij = 0 contribute 0 (`select_zero`); sum of
-- errors ≤ D + L(D+1) + D Σ_j c_j / B' ≤ (D+1)(L+2) using Σ_j c_j ≤ W₀ ≤ B' (the leaf
-- weights sum to `totalRate`: Σ_j c_j = Σ_i 200 Σ_j m_ij a_j). Nonnegativity of the weights:
-- `priceRate`, `bCoef`, `aCoef`, `mBlock` are ≥ 0 (see the private lemmas in Rbcd/Drift.lean).
/-- **Selection law of the two-level sampler.** -/
theorem sel2_count {B' : ℝ} (hB' : 0 < B') (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (htot : S.totalRate r v ≤ B') {D L : ℕ}
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L) (k : Fin (S.p + S.q)) :
    |((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v k / B'| ≤ (D + 1) * (L + 2) := by
  classical
  refine Fin.addCases (motive := fun k : Fin (S.p + S.q) =>
    |((univ.filter fun x : Fin D × Fin D => S.sel2 B' D r v x = some k).card : ℝ) -
        (D : ℝ) ^ 2 * S.optWeight r v k / B'| ≤ (D + 1) * (L + 2)) ?_ ?_ k
  · intro j
    exact S.g14_count_price hB' r v htot hL j
  · intro i
    exact S.g14_count_block hB' r v htot hL i

end BlockFlow.Rbcd.SaddleSystem
