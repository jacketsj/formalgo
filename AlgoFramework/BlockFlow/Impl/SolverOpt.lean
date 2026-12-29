import BlockFlow.Impl.SolverData

/-!
# L2c: the option draw on the solver state (task L2c)

`optM` (yours) returns the two-level selection `sel2 B' D r v x` (Rbcd/TwoLevel.lean) for the
draws `x = (x₁, x₂)`: a sampler `draw` on the leaf tree at `u₁ = (x₁ + 1) B' / D`
(`Spec.select_eq_draw` turns threshold selection into a draw); for a column leaf `j`, a
binary search in the static prefix sums `d.colPre j` at `u₂ = (x₂ + 1) T_j / D`
(`T_j = d.colPre j (colLen j)`; zero-weight blocks are never selected, `select_zero`).
Generic over the opaque scalar type (D12).

Frozen statements; `optM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-- Compute the uniform threshold `(x + 1) * B / D` with scalar service calls. -/
def optU {V : Type} {N : ℕ} (B : V) (D : ℕ) (x : Fin D) : Method (LRet V N) V := do
  let k ← Method.ask (R := LRet V N) (.inl (.const (((x.val + 1 : ℕ) : ℚ))))
  let kb ← Method.ask (R := LRet V N) (.inl (.mul k B))
  let cD ← Method.ask (R := LRet V N) (.inl (.const (D : ℚ)))
  Method.ask (R := LRet V N) (.inl (.div kb cD))

/-- Value of the prefix-sum table at index `i` (clamped to the table). -/
def colAt {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) (i : ℕ) : V :=
  d.colPre j ⟨min i (d.colLen j), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Binary search in the prefix sums `d.colPre j` for the last index with `P_k < u`. -/
def colSearch {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) (u : V) :
    ℕ → ℕ → ℕ → Method (LRet V N) ℕ
  | 0, lo, _ => pure lo
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then do
        let mid := (lo + hi) / 2
        let pmid := colAt d j mid
        let b : Bool ← Method.ask (R := LRet V N) (.inl (.le u pmid))
        if b then
          colSearch d j u fuel lo mid
        else
          colSearch d j u fuel mid hi
      else pure lo


/-- The option draw (yours). -/
def optM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (B' : V) (D : ℕ)
    (st : SolverSt V N p q) (x : Fin D × Fin D) :
    Method (LRet V N) (Option (Fin (p + q))) := do
  let u1 ← optU B' D x.1
  let obj := sumTree V (nLeaves p q)
  let res ← sdLift (N := N) (obj.update (.draw u1) st.tree)
  match res.1 with
  | SResp.pick (some l) =>
      Fin.addCases
        (motive := fun _ => Method (LRet V N) (Option (Fin (p + q))))
        (Fin.addCases
          (motive := fun _ => Method (LRet V N) (Option (Fin (p + q))))
          (fun j => pure (some (Fin.castAdd q j)))
          (fun i => pure (some (Fin.natAdd p i))))
        (fun j => do
          let T := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
          let z ← Method.ask (R := LRet V N) (.inl (.const 0))
          let b0 : Bool ← Method.ask (R := LRet V N) (.inl (.le T z))
          if b0 then pure none else do
            let u2 ← optU T D x.2
            let k ← colSearch d j u2 (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)
            if hk : k < d.colLen j then
              pure (some (Fin.natAdd p (d.colBlk j ⟨k, hk⟩)))
            else pure none) l
  | _ => pure none

lemma optU_spec (S : SaddleSystem) {B' : ℝ} (D : ℕ) (x : Fin D) :
    ((optU (N := S.N) B' D x).link (exactL S)).Ensures
      (fun u => u = ((x.val + 1 : ℝ) * B') / (D : ℝ)) := by
  unfold optU
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const (((x.val + 1 : ℕ) : ℚ))) _ ?_
  intro k
  dsimp only [opRval]
  refine exactL_inl_of S (.mul k.val B') _ ?_
  intro kb
  dsimp only [opRval]
  have hkb := kb.property
  refine exactL_inl_of S (.const (D : ℚ)) _ ?_
  intro cD
  dsimp only [opRval]
  refine exactL_inl_ask_of S (.div kb.val cD.val) _ ?_
  intro z
  dsimp only [opRval]
  rw [z.property, hkb, k.property, cD.property]
  norm_num

lemma optU_within {V : Type} {N : ℕ} (B' : V) (D : ℕ) (x : Fin D)
    (hCost fCost : ℕ) :
    (optU (N := N) B' D x).Within (lFee hCost fCost) 4 := by
  unfold optU
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.const (((x.val + 1 : ℕ) : ℚ))) : LQ V N))
    (lFee hCost fCost)).bind (m := 3) ?_
  intro k
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.mul k B') : LQ V N))
    (lFee hCost fCost)).bind (m := 2) ?_
  intro kb
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.const (D : ℚ)) : LQ V N))
    (lFee hCost fCost)).bind (m := 1) ?_
  intro cD
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.div kb cD) : LQ V N))
    (lFee hCost fCost)).bind (m := 0) ?_
  intro z
  exact Method.within_pure _ _

lemma colSearch_within {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) (u : V)
    (hCost fCost : ℕ) : ∀ (fuel lo hi : ℕ),
    (colSearch d j u fuel lo hi).Within (lFee hCost fCost) fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi
    simp only [colSearch]
    exact Method.within_pure lo _
  | succ fuel ih =>
    intro lo hi
    simp only [colSearch]
    by_cases hlt : lo + 1 < hi
    · rw [if_pos hlt]
      refine ((Method.within_ask (R := LRet V N)
        (q := (Sum.inl (.le u (colAt d j ((lo + hi) / 2))) : LQ V N))
        (lFee hCost fCost)).bind (m := fuel) ?_).mono ?_
      · intro b
        cases b
        · exact ih ((lo + hi) / 2) hi
        · exact ih lo ((lo + hi) / 2)
      · simp [lFee, opFee]; omega
    · rw [if_neg hlt]
      exact (Method.within_pure lo _).mono (Nat.zero_le _)

lemma colAt_eq_colPre {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) {i : ℕ}
    (hi : i ≤ d.colLen j) :
    colAt d j i = d.colPre j ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [colAt, Nat.min_eq_left hi]

lemma colSearch_spec (S : SaddleSystem) {p q : ℕ} (d : SysData ℝ S.N p q) (j : Fin p)
    (u : ℝ) : ∀ (fuel lo hi : ℕ), lo < hi → hi ≤ d.colLen j → hi - lo ≤ 2 ^ fuel →
      colAt d j lo < u → u ≤ colAt d j hi →
      ((colSearch d j u fuel lo hi).link (exactL S)).Ensures
        (fun k => lo ≤ k ∧ k < hi ∧ colAt d j k < u ∧ u ≤ colAt d j (k + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hpos hhi hw hlo hhiu
    simp only [colSearch]
    refine ⟨le_rfl, hpos, hlo, ?_⟩
    have heq : hi = lo + 1 := by omega
    rw [← heq]
    exact hhiu
  | succ fuel ih =>
    intro lo hi hpos hhi hw hlo hhiu
    simp only [colSearch]
    by_cases hlt : lo + 1 < hi
    · rw [if_pos hlt]
      simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
      refine exactL_inl_of S (.le u (colAt d j ((lo + hi) / 2))) _ ?_
      intro z
      dsimp only [opRval]
      rw [z.property]
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by rw [pow_succ]
      have hw' : hi - lo ≤ 2 ^ fuel * 2 := by simpa [hpow] using hw
      have hmidlo : lo < (lo + hi) / 2 := by omega
      have hmidhi : (lo + hi) / 2 < hi := by omega
      by_cases hcase : u ≤ colAt d j ((lo + hi) / 2)
      · have hdec : decide (u ≤ colAt d j ((lo + hi) / 2)) = true := decide_eq_true hcase
        simp only [hdec, if_true]
        have hrec := ih lo ((lo + hi) / 2) hmidlo (le_trans (le_of_lt hmidhi) hhi)
          (by omega) hlo hcase
        refine hrec.weaken ?_
        intro k hk
        exact ⟨hk.1, lt_trans hk.2.1 hmidhi, hk.2.2.1, hk.2.2.2⟩
      · have hdec : decide (u ≤ colAt d j ((lo + hi) / 2)) = false := decide_eq_false hcase
        simp only [hdec, Bool.false_eq_true, if_false]
        have hgt : colAt d j ((lo + hi) / 2) < u := lt_of_not_ge hcase
        have hrec := ih ((lo + hi) / 2) hi hmidhi hhi (by omega) hgt hhiu
        refine hrec.weaken ?_
        intro k hk
        exact ⟨le_trans (le_of_lt hmidlo) hk.1, hk.2.1, hk.2.2.1, hk.2.2.2⟩
    · rw [if_neg hlt]
      have heq : hi = lo + 1 := by omega
      refine ⟨le_rfl, hpos, hlo, ?_⟩
      rw [← heq]
      exact hhiu

lemma prefixSum_mBlock_eq_sum_colBlk (S : SaddleSystem)
    (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) (j : Fin S.p) (K : ℕ) :
    prefixSum (fun i => S.mBlock i j) K =
      ∑ k : Fin (d.colLen j) with (d.colBlk j k).val < K,
        S.mBlock (d.colBlk j k) j := by
  obtain ⟨_, _, _, _, _, hcolInj, hcolSup, _, _, _, _, _, _⟩ := hd
  unfold prefixSum
  let w : Fin S.q → ℝ := fun i => S.mBlock i j
  have hL : (∑ i : Fin S.q with i.val < K, w i)
      = ∑ i ∈ (Finset.univ.filter fun i : Fin S.q => i.val < K ∧ w i ≠ 0), w i := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : i.val < K <;> by_cases h2 : w i = 0 <;> simp [h1, h2]
  rw [hL]
  symm
  refine Finset.sum_bij
    (s := Finset.univ.filter fun k : Fin (d.colLen j) => (d.colBlk j k).val < K)
    (t := Finset.univ.filter fun i : Fin S.q => i.val < K ∧ w i ≠ 0)
    (f := fun k : Fin (d.colLen j) => w (d.colBlk j k))
    (g := fun i : Fin S.q => w i)
    (fun k _ => d.colBlk j k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨hk, ?_⟩
    have hsup := hcolSup j (d.colBlk j k)
    exact hsup.mpr ⟨k, rfl⟩
  · intro k1 _ k2 _ hEq
    exact hcolInj j hEq
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨k, hk⟩ := (hcolSup j b).mp hb.2
    refine ⟨k, ?_, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
    exact hb.1
  · intro k _
    rfl

lemma prefixSum_mBlock_colBlk (S : SaddleSystem)
    (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) (j : Fin S.p) (k : Fin (d.colLen j)) :
    prefixSum (fun i => S.mBlock i j) (d.colBlk j k).val =
      d.colPre j ⟨k.val, Nat.lt_succ_of_le (le_of_lt k.isLt)⟩ := by
  have hcolPre := hd.2.2.2.2.2.2.2.1
  have hmono := hd.2.2.2.2.2.2.2.2.2.2.2.2
  rw [prefixSum_mBlock_eq_sum_colBlk S d hd j]
  rw [hcolPre j ⟨k.val, Nat.lt_succ_of_le (le_of_lt k.isLt)⟩]
  have hfilt : (Finset.univ.filter fun k' : Fin (d.colLen j) =>
      (d.colBlk j k').val < (d.colBlk j k).val) =
      (Finset.univ.filter fun k' : Fin (d.colLen j) => k'.val < k.val) := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmono j).lt_iff_lt
  rw [hfilt]

lemma prefixSum_mBlock_colBlk_succ (S : SaddleSystem)
    (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) (j : Fin S.p) (k : Fin (d.colLen j)) :
    prefixSum (fun i => S.mBlock i j) ((d.colBlk j k).val + 1) =
      d.colPre j ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
  have hcolPre := hd.2.2.2.2.2.2.2.1
  have hmono := hd.2.2.2.2.2.2.2.2.2.2.2.2
  rw [prefixSum_mBlock_eq_sum_colBlk S d hd j]
  rw [hcolPre j ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩]
  have hfilt : (Finset.univ.filter fun k' : Fin (d.colLen j) =>
      (d.colBlk j k').val < (d.colBlk j k).val + 1) =
      (Finset.univ.filter fun k' : Fin (d.colLen j) => k'.val < k.val + 1) := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hnot
      have hge : k.val < k'.val := by omega
      have hlt := hmono j hge
      have hv : (d.colBlk j k).val < (d.colBlk j k').val := hlt
      omega
    · intro h
      have hlt_or : k'.val < k.val ∨ k'.val = k.val := by omega
      rcases hlt_or with hlt | heq
      · have hlt' := hmono j hlt
        have hv : (d.colBlk j k').val < (d.colBlk j k).val := hlt'
        omega
      · have hk : k' = k := Fin.ext heq
        subst hk
        omega
  rw [hfilt]

lemma colAt_eq_colPre_later {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p)
    {i : ℕ} (hi : i ≤ d.colLen j) :
    colAt d j i = d.colPre j ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [colAt, Nat.min_eq_left hi]

lemma colAt_zero {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) :
    colAt d j 0 = d.colPre j ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ := by
  rw [colAt_eq_colPre_later d j (Nat.zero_le _)]

lemma colAt_colLen (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) : colAt d j (d.colLen j) = S.colTotal j := by
  rw [colAt_eq_colPre_later d j le_rfl]
  exact colPre_last_eq_colTotal S d hd j

lemma colAt_zero_val (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) : colAt d j 0 = 0 := by
  have hcolPre := hd.2.2.2.2.2.2.2.1
  rw [colAt_zero d j]
  have hidx : (⟨0, Nat.lt_succ_of_le (Nat.zero_le (d.colLen j))⟩ : Fin (d.colLen j + 1)) = 0 := by
    ext; simp
  rw [hidx, hcolPre j 0]
  simp

lemma sumTree_draw_ensures (n : ℕ) (u : ℝ) (a : SumTreeState ℝ n)
    (hinv : STTreeInv n a.weights a.tree) :
    ((sumTree ℝ n).update (.draw u) a).link exact |>.Ensures
      (fun res => res.2.weights = a.weights ∧ res.2.tree = a.tree ∧
        ((∀ i, 0 ≤ a.weights i) → res.1 = SResp.pick (drawSpec a.weights u))) := by
  change ((sumTree ℝ n).update (.draw u) a).link exact |>.Ensures _
  simp only [sumTree]
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_descend a.tree (STLevels n) (STLevels n) 0 u).weaken ?_
  intro res hres
  rw [hres]
  set r := modelDescend a.tree (STLevels n) (STLevels n) 0 u with hr
  have hfinal : ∀ o : SResp ℝ n,
      ((∀ i, 0 ≤ a.weights i) → o = SResp.pick (drawSpec a.weights u)) →
      (a.weights = a.weights ∧ a.tree = a.tree ∧
        ((∀ i, 0 ≤ a.weights i) → o = SResp.pick (drawSpec a.weights u))) := by
    intro o ho
    exact ⟨rfl, rfl, ho⟩
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_askConst_ensures_iff (0 : ℚ) _).mpr ?_
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_askLe_ensures_iff r.2 ((0 : ℚ) : ℝ) _).mpr ?_
  simp only [Rat.cast_zero]
  by_cases hlow : r.2 ≤ 0
  · have hdec : decide (r.2 ≤ 0) = true := decide_eq_true hlow
    simp only [hdec, if_true]
    rw [link_pure_ensures]
    apply hfinal
    intro hw
    have hd := modelDescend_draw_eq a.weights hw (hinv) u
    rw [← hr] at hd
    simp only [hdec, if_true] at hd
    rw [hd]
  · have hdec : decide (r.2 ≤ 0) = false := decide_eq_false hlow
    simp only [hdec, Bool.false_eq_true, if_false]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_askLe_ensures_iff r.2 (a.tree (STLevels n) r.1) _).mpr ?_
    by_cases hhigh : r.2 ≤ a.tree (STLevels n) r.1
    · have hdech : decide (r.2 ≤ a.tree (STLevels n) r.1) = true :=
        decide_eq_true hhigh
      simp only [hdech, if_true]
      by_cases hp : r.1 < n
      · simp only [hp, dif_pos]
        rw [link_pure_ensures]
        apply hfinal
        intro hw
        have hd := modelDescend_draw_eq a.weights hw (hinv) u
        rw [← hr] at hd
        simp only [hdec, hdech, if_true, Bool.false_eq_true, if_false,
          hp, dif_pos] at hd
        rw [hd]
      · simp only [hp, dif_neg, not_false_eq_true]
        rw [link_pure_ensures]
        apply hfinal
        intro hw
        have hd := modelDescend_draw_eq a.weights hw (hinv) u
        rw [← hr] at hd
        simp only [hdec, hdech, if_true, Bool.false_eq_true, if_false,
          hp, dif_neg, not_false_eq_true] at hd
        rw [hd]
    · have hdech : decide (r.2 ≤ a.tree (STLevels n) r.1) = false :=
        decide_eq_false hhigh
      simp only [hdech, Bool.false_eq_true, if_false]
      rw [link_pure_ensures]
      apply hfinal
      intro hw
      have hd := modelDescend_draw_eq a.weights hw (hinv) u
      rw [← hr] at hd
      simp only [hdec, hdech, Bool.false_eq_true, if_false] at hd
      rw [hd]

lemma sumTree_draw_exactL (S : SaddleSystem) (n : ℕ) (u : ℝ) (a : SumTreeState ℝ n)
    (hinv : STTreeInv n a.weights a.tree) :
    ((sdLift (N := S.N) ((sumTree ℝ n).update (.draw u) a)).link (exactL S)).Ensures
      (fun res => res.2.weights = a.weights ∧ res.2.tree = a.tree ∧
        ((∀ i, 0 ≤ a.weights i) → res.1 = SResp.pick (drawSpec a.weights u))) := by
  rw [sdLift_link_ensures]
  let ptr := (sumTree ℝ n).update (.draw u) a
  let g : Method.Reduction (fun q : OpQ ℝ => OpR q) (LR S) :=
    fun q => Method.ask (R := LR S) (.inl q)
  have heq : ptr.link (fun q => exactL S (Sum.inl q)) = (ptr.link exact).link g :=
    (Method.link_link ptr exact g).symm
  change (ptr.link (fun q => exactL S (Sum.inl q))).Ensures _
  rw [heq]
  exact Method.Ensures.link (sumTree_draw_ensures n u a hinv) g

lemma mBlock_nonneg (S : SaddleSystem) (i : Fin S.q) (j : Fin S.p) :
    0 ≤ S.mBlock i j := by
  unfold SaddleSystem.mBlock
  exact Finset.sum_nonneg fun c _ => abs_nonneg _

lemma bCoef_nonneg (S : SaddleSystem) (r : Fin S.N → ℝ) (i : Fin S.q) :
    0 ≤ S.bCoef r i := by
  unfold SaddleSystem.bCoef
  have h1 : (0 : ℝ) ≤ ((Finset.univ.filter fun c => S.blk c = i).card : ℝ) :=
    Nat.cast_nonneg _
  have h2 : 0 ≤ ∑ c with S.blk c = i, |r c| :=
    Finset.sum_nonneg fun c _ => abs_nonneg _
  linarith

lemma aCoef_nonneg (S : SaddleSystem) (v : Fin S.p → ℝ) (j : Fin S.p) :
    0 ≤ S.aCoef v j := by
  unfold SaddleSystem.aCoef
  linarith [abs_nonneg (v j)]

lemma colTotal_nonneg (S : SaddleSystem) (j : Fin S.p) : 0 ≤ S.colTotal j := by
  unfold SaddleSystem.colTotal
  exact Finset.sum_nonneg fun i _ => mBlock_nonneg S i j

lemma leafWeight_nonneg (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) :
    ∀ k, 0 ≤ S.leafWeight r v k := by
  intro k
  refine Fin.addCases (motive := fun k => 0 ≤ S.leafWeight r v k) ?_ ?_ k
  · intro l
    refine Fin.addCases (motive := fun l => 0 ≤ S.leafWeight r v (Fin.castAdd S.p l)) ?_ ?_ l
    · intro j
      simp only [SaddleSystem.leafWeight, Fin.addCases_left]
      unfold SaddleSystem.priceRate
      have ha := aCoef_nonneg S v j
      have hg : 0 ≤ |S.g j| := abs_nonneg _
      have hs : 0 ≤ ∑ i, S.mBlock i j * S.bCoef r i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mBlock_nonneg S i j) (bCoef_nonneg S r i)
      positivity
    · intro i
      simp only [SaddleSystem.leafWeight, Fin.addCases_left, Fin.addCases_right]
      have hb := bCoef_nonneg S r i
      have hf : 0 ≤ ∑ c with S.blk c = i, |S.F 0 c| :=
        Finset.sum_nonneg fun c _ => abs_nonneg _
      positivity
  · intro j
    simp only [SaddleSystem.leafWeight, Fin.addCases_right]
    have ha := aCoef_nonneg S v j
    have ht := colTotal_nonneg S j
    positivity

lemma colAt_eq_dcolPre_lt {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p)
    {k : ℕ} (hk : k < d.colLen j) :
    colAt d j k = d.colPre j ⟨k, Nat.lt_succ_of_le (le_of_lt hk)⟩ := by
  rw [colAt_eq_colPre_later d j (le_of_lt hk)]

lemma colAt_succ_eq_dcolPre_lt {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p)
    {k : ℕ} (hk : k < d.colLen j) :
    colAt d j (k + 1) = d.colPre j ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  rw [colAt_eq_colPre_later d j (Nat.succ_le_of_lt hk)]

lemma colSelect_eq_colBlk (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {D : ℕ} [NeZero D] (j : Fin S.p) (x2 : Fin D) (hTpos : 0 < S.colTotal j)
    {k : ℕ} (hk : k < d.colLen j)
    (hPk : colAt d j k < ((x2.val + 1 : ℝ) * S.colTotal j) / (D : ℝ))
    (hPk1 : ((x2.val + 1 : ℝ) * S.colTotal j) / (D : ℝ) ≤ colAt d j (k + 1)) :
    Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x2 =
      some (d.colBlk j ⟨k, hk⟩) := by
  have hD : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  rw [select_eq_draw hTpos (fun i => S.mBlock i j) (fun i => mBlock_nonneg S i j) x2]
  rw [drawSpec_eq_some_iff (fun i => S.mBlock i j) (fun i => mBlock_nonneg S i j)]
  constructor
  · rw [prefixSum_mBlock_colBlk S d hd j ⟨k, hk⟩]
    rw [← colAt_eq_dcolPre_lt d j hk]
    exact hPk
  · rw [prefixSum_mBlock_colBlk_succ S d hd j ⟨k, hk⟩]
    rw [← colAt_succ_eq_dcolPre_lt d j hk]
    exact hPk1

lemma optM_col_branch (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (D : ℕ) [NeZero D] (j : Fin S.p) (x2 : Fin D) :
    (((do
        let T := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
        let z ← Method.ask (R := LRet ℝ S.N) (.inl (.const 0))
        let b0 : Bool ← Method.ask (R := LRet ℝ S.N) (.inl (.le T z))
        if b0 then pure none else do
          let u2 ← optU T D x2
          let k ← colSearch d j u2 (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)
          if hk : k < d.colLen j then
            pure (some (Fin.natAdd S.p (d.colBlk j ⟨k, hk⟩)))
          else pure none) : Method (LRet ℝ S.N) (Option (Fin (S.p + S.q)))).link (exactL S)).Ensures
      (fun k => k = if 0 < S.colTotal j then
        (Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x2).map
          (Fin.natAdd S.p) else none) := by
  have hT : d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ = S.colTotal j :=
    colPre_last_eq_colTotal S d hd j
  have hD : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const 0) _ ?_
  intro z
  dsimp only [opRval]
  have hz : z.val = (0 : ℝ) := by simpa using z.property
  refine exactL_inl_of S (.le (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) z.val) _ ?_
  intro b
  dsimp only [opRval]
  have hb : b.val = decide (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ ≤ z.val) := b.property
  rw [hb, hz, hT]
  by_cases hTpos : 0 < S.colTotal j
  · have hnot : ¬ S.colTotal j ≤ (0 : ℝ) := by linarith
    have hdec : decide (S.colTotal j ≤ (0 : ℝ)) = false := decide_eq_false hnot
    simp only [hdec, Bool.false_eq_true, if_false]
    simp only [Method.link_bind, Method.ensures_bind]
    refine (optU_spec S D x2).weaken ?_
    intro u2 hu2
    have hcolLen_pos : 0 < d.colLen j := by
      by_contra hle
      have hzeroLen : d.colLen j = 0 := by omega
      have hcolSup := hd.2.2.2.2.2.2.1
      have hzero : S.colTotal j ≤ 0 := by
        unfold SaddleSystem.colTotal
        apply Finset.sum_nonpos
        intro i _
        have hm0 : S.mBlock i j = 0 := by
          by_contra hne
          obtain ⟨k, _⟩ := (hcolSup j i).mp hne
          have := k.isLt
          omega
        rw [hm0]
      linarith
    have hfuel : d.colLen j ≤ 2 ^ (Nat.log 2 (d.colLen j + 1) + 2) := by
      have hlog := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (d.colLen j + 1)
      have h1 : d.colLen j + 1 ≤ 2 ^ (Nat.log 2 (d.colLen j + 1) + 1) := by omega
      have h2 : (2 : ℕ) ^ (Nat.log 2 (d.colLen j + 1) + 1) ≤
          2 ^ (Nat.log 2 (d.colLen j + 1) + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hlo : colAt d j 0 < u2 := by
      rw [colAt_zero_val S d hd j]
      rw [hu2]
      have hxpos : (0 : ℝ) < ((x2.val : ℝ) + 1) := by positivity
      exact div_pos (mul_pos hxpos hTpos) hD
    have hhiu : u2 ≤ colAt d j (d.colLen j) := by
      rw [colAt_colLen S d hd j]
      rw [hu2, div_le_iff₀ hD]
      have hxle_nat : x2.val + 1 ≤ D := by omega
      have hxle : ((x2.val : ℝ) + 1) ≤ (D : ℝ) := by exact_mod_cast hxle_nat
      calc
        ((x2.val : ℝ) + 1) * S.colTotal j
            ≤ (D : ℝ) * S.colTotal j :=
              mul_le_mul_of_nonneg_right hxle (le_of_lt hTpos)
        _ = S.colTotal j * (D : ℝ) := by ring
    refine (colSearch_spec S d j u2 (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)
      hcolLen_pos le_rfl hfuel hlo hhiu).weaken ?_
    intro k hk
    have hklt : k < d.colLen j := hk.2.1
    rw [hu2] at hk
    have hsel := colSelect_eq_colBlk S d hd j x2 hTpos hklt hk.2.2.1 hk.2.2.2
    rw [dif_pos hklt]
    change (some (Fin.natAdd S.p (d.colBlk j ⟨k, hklt⟩)) =
      if 0 < S.colTotal j then
        (Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x2).map
          (Fin.natAdd S.p) else none)
    rw [if_pos hTpos, hsel]
    rfl
  · have hcol_nn := colTotal_nonneg S j
    have hzero : S.colTotal j = 0 := le_antisymm (le_of_not_gt hTpos) hcol_nn
    have hdec : decide (S.colTotal j ≤ (0 : ℝ)) = true := by
      rw [hzero]; norm_num
    simp only [hdec, if_true]
    change (none = if 0 < S.colTotal j then
      (Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x2).map
        (Fin.natAdd S.p) else none)
    rw [if_neg hTpos]

theorem optM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {B' : ℝ} (hB' : 0 < B') (D : ℕ) [NeZero D]
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) (x : Fin D × Fin D) :
    ((optM d B' D st x).link (exactL S)).Ensures (fun k => k = S.sel2 B' D s.1 s.2 x) := by
  obtain ⟨_hr, _hv, _hMTr, _hcolB, _hnorm, hweights, hinv⟩ := h
  have hnonneg : ∀ i, 0 ≤ st.tree.weights i := by
    intro i
    rw [hweights]
    exact leafWeight_nonneg S s.1 s.2 i
  unfold optM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (optU_spec S D x.1).weaken ?_
  intro u1 hu1
  refine (sumTree_draw_exactL S (nLeaves S.p S.q) u1 st.tree hinv).weaken ?_
  intro res hres
  have hpick : res.1 = SResp.pick (drawSpec st.tree.weights u1) := hres.2.2 hnonneg
  have hdraw : drawSpec st.tree.weights u1 =
      Gen.Selection.select D B' (S.leafWeight s.1 s.2) x.1 := by
    rw [hweights, hu1]
    exact (select_eq_draw hB' (S.leafWeight s.1 s.2)
      (leafWeight_nonneg S s.1 s.2) x.1).symm
  rw [hpick, hdraw]
  cases hsel : Gen.Selection.select D B' (S.leafWeight s.1 s.2) x.1 with
  | none =>
    simp only [SaddleSystem.sel2, hsel]
    rw [link_pure_ensures]
  | some l =>
    simp only [SaddleSystem.sel2, hsel]
    induction l using Fin.addCases with
    | left l' =>
      induction l' using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        rw [link_pure_ensures]
      | right i =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        rw [link_pure_ensures]
    | right j =>
      simp only [Fin.addCases_right]
      exact optM_col_branch S d hd D j x.2

theorem optM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (B' : V)
    (D : ℕ) (st : SolverSt V N p q) (x : Fin D × Fin D) (hCost fCost colMax : ℕ)
    (hcol : ∀ j, d.colLen j ≤ colMax) :
    (optM d B' D st x).Within (lFee hCost fCost)
      (2 * sFee p q + 4 * (Nat.log 2 (colMax + 1) + 2) + 20) := by
  let Lmax := Nat.log 2 (colMax + 1) + 2
  have hcolcost : ∀ j : Fin p,
      (do
        let T := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
        let z ← Method.ask (R := LRet V N) (.inl (.const 0))
        let b0 : Bool ← Method.ask (R := LRet V N) (.inl (.le T z))
        if b0 then pure none else do
          let u2 ← optU T D x.2
          let k ← colSearch d j u2 (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)
          if hk : k < d.colLen j then
            pure (some (Fin.natAdd p (d.colBlk j ⟨k, hk⟩)))
          else pure none : Method (LRet V N) (Option (Fin (p + q)))).Within
        (lFee hCost fCost) (Lmax + 6) := by
    intro j
    dsimp only
    refine ((Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 0) : LQ V N)) (lFee hCost fCost)).bind (m := Lmax + 5) ?_).mono ?_
    · intro z
      refine ((Method.within_ask (R := LRet V N)
        (q := (Sum.inl (.le (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) z) : LQ V N))
        (lFee hCost fCost)).bind (m := Lmax + 4) ?_).mono ?_
      · intro b0
        change Bool at b0
        cases b0
        · simp only [Bool.false_eq_true, if_false]
          have hfuel_le : Nat.log 2 (d.colLen j + 1) + 2 ≤ Lmax := by
            have hle : d.colLen j + 1 ≤ colMax + 1 := by
              have := hcol j
              omega
            have hlog := Nat.log_mono_right (b := 2) hle
            dsimp [Lmax]
            omega
          have hfalse : (do
              let u2 ← optU (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) D x.2
              let k ← colSearch d j u2 (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)
              if hk : k < d.colLen j then
                pure (some (Fin.natAdd p (d.colBlk j ⟨k, hk⟩)))
              else pure none : Method (LRet V N) (Option (Fin (p + q)))).Within
              (lFee hCost fCost)
              (4 + (Nat.log 2 (d.colLen j + 1) + 2)) := by
            refine (optU_within (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) D x.2
              hCost fCost).bind (m := Nat.log 2 (d.colLen j + 1) + 2) ?_
            intro u2
            refine (colSearch_within d j u2 hCost fCost
              (Nat.log 2 (d.colLen j + 1) + 2) 0 (d.colLen j)).bind (m := 0) ?_
            intro k
            split_ifs
            · exact Method.within_pure _ _
            · exact Method.within_pure _ _
          exact hfalse.mono (by omega)
        · simp only [if_true]
          exact Method.within_pure _ _
      · simp [lFee, opFee]; omega
    · simp [lFee, opFee]; omega
  unfold optM
  refine ((optU_within B' D x.1 hCost fCost).bind
    (m := sFee p q + (Lmax + 6)) ?_).mono ?_
  · intro u1
    dsimp only
    have hdraw : (sdLift (N := N)
        ((sumTree V (nLeaves p q)).update (.draw u1) st.tree)).Within
        (lFee hCost fCost) (sFee p q) := by
      have h := sdLift_within (N := N) hCost fCost
        ((sumTree V (nLeaves p q)).update (.draw u1) st.tree)
        (sumTree_within V (nLeaves p q) hCost (.draw u1) st.tree)
      simpa [samplerFee, sFee] using h
    refine hdraw.bind (m := Lmax + 6) ?_
    intro res
    rcases res with ⟨o, tree⟩
    cases o with
    | ack =>
      change (pure none : Method (LRet V N) (Option (Fin (p + q)))).Within
        (lFee hCost fCost) (Lmax + 6)
      exact Method.within_pure _ _
    | value a =>
      change (pure none : Method (LRet V N) (Option (Fin (p + q)))).Within
        (lFee hCost fCost) (Lmax + 6)
      exact Method.within_pure _ _
    | pick opt =>
      cases opt with
      | none =>
        change (pure none : Method (LRet V N) (Option (Fin (p + q)))).Within
          (lFee hCost fCost) (Lmax + 6)
        exact Method.within_pure _ _
      | some l =>
        induction l using Fin.addCases with
        | left l' =>
          induction l' using Fin.addCases with
          | left j =>
            simp only [Fin.addCases_left]
            exact Method.within_pure _ _
          | right i =>
            simp only [Fin.addCases_left, Fin.addCases_right]
            exact Method.within_pure _ _
        | right j =>
          simp only [Fin.addCases_right]
          exact hcolcost j
  · simp [Lmax]; omega


end BlockFlow.Impl
