import BlockFlow.Impl.SolverData

/-!
# L2f: the block step on the solver state (task L2f)

For block `i` with coordinate `c = d.coord i`, `blockM` (yours):
1. predicts `v̂_j` for the `j` in row `c` (from the maintained fields), computes
   `(M v̂)_c = Σ_k rowVal c k · v̂_{rowCol c k}`, the rate `R_i` from row `c`
   (`200 (b_i + ‖F_i(0)‖₁ + Σ_j m_ij a_j)`; it is not maintained) and
   `ρ = H(r_c) + ((M v̂)_c − µ H(r_c)) / R_i`;
2. computes the response `t = respM c ρ R_i (lo c) nUp nDown nBis` (Impl/BlockResponse.lean);
3. applies `blockStep r v i (update r c t)`: `r_c ← t`, `v_j ← Hinv(H(v_j) − M_cj (t − r_c)/R_i)`
   for `j` in row `c` (other `v_j` are unchanged: `M_cj = 0`), and updates `Mᵀr`, `colB`,
   `a_j`, `P_j`, the block leaf `i`, the price and column leaves of those `j`, and the norm.
Generic over the opaque scalar type (D12).

Frozen statements; `blockM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-- The block response used by the implementation, as a function of the iterate. -/
noncomputable def respFun (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (nUp nDown nBis : ℕ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) : Fin S.N → ℝ :=
  Function.update r (d.coord i)
    (respVal (S.phi1 r v (d.coord i)) (S.lo (d.coord i)) nUp nDown nBis)

/-! ### Leaf indices and helper methods -/

/-- Index of the price leaf `j`. -/
def priceLeaf {p q : ℕ} (j : Fin p) : Fin (nLeaves p q) :=
  Fin.castAdd p (Fin.castAdd q j)

/-- Index of the block leaf `i`. -/
def blockLeaf {p q : ℕ} (i : Fin q) : Fin (nLeaves p q) :=
  Fin.castAdd p (Fin.natAdd p i)

/-- Index of the column leaf `j`. -/
def colLeaf {p q : ℕ} (j : Fin p) : Fin (nLeaves p q) :=
  Fin.natAdd (p + q) j

/-- Set one leaf of the sampler tree. -/
def treeSetM {V : Type} [Inhabited V] {N p q : ℕ}
    (tree : SumTreeState V (nLeaves p q)) (idx : Fin (nLeaves p q)) (val : V) :
    Method (LRet V N) (SumTreeState V (nLeaves p q)) := do
  let res ← sdLift (N := N) ((sumTree V (nLeaves p q)).update (.set idx val) tree)
  pure res.2

/-- Predicted price `v̂_j` at the maintained state. -/
def blockPredM {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) : Method (LRet V N) V := do
  let hv ← Method.ask (R := LRet V N) (.inl (.H (st.v j)))
  let eg ← Method.ask (R := LRet V N) (.inl (.add (d.g j) (st.MTr j)))
  let mh ← Method.ask (R := LRet V N) (.inl (.mul d.mu hv))
  let res ← Method.ask (R := LRet V N) (.inl (.add eg mh))
  let Pj := st.tree.weights (priceLeaf j)
  let frac ← Method.ask (R := LRet V N) (.inl (.div res Pj))
  let sub ← Method.ask (R := LRet V N) (.inl (.sub hv frac))
  Method.ask (R := LRet V N) (.inl (.Hinv sub))

/-- Sum `(M v̂)_c` and `Σ_j m_ij a_j` over the entries of row `c`. -/
def blockSumsLoop {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (c : Fin N) :
    ℕ → ℕ → V → V → Method (LRet V N) (V × V)
  | 0, _, mv, ma => pure (mv, ma)
  | fuel + 1, k, mv, ma =>
      if h : k < d.rowLen c then do
        let j := d.rowCol c ⟨k, h⟩
        let vh ← blockPredM d st j
        let term ← Method.ask (R := LRet V N) (.inl (.mul (d.rowVal c ⟨k, h⟩) vh))
        let mv' ← Method.ask (R := LRet V N) (.inl (.add mv term))
        let av ← Method.ask (R := LRet V N) (.inl (.abs (st.v j)))
        let one ← Method.ask (R := LRet V N) (.inl (.const 1))
        let a ← Method.ask (R := LRet V N) (.inl (.add one av))
        let termc ← Method.ask (R := LRet V N) (.inl (.mul (d.rowAbs c ⟨k, h⟩) a))
        let ma' ← Method.ask (R := LRet V N) (.inl (.add ma termc))
        blockSumsLoop d st c fuel (k + 1) mv' ma'
      else pure (mv, ma)

/-- One row-entry update of the state fields and the two leaves. -/
def blockUpdateEntry {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (c : Fin N) (i : Fin q) (t delta R diffAbsB : V)
    (st : SolverSt V N p q) (idx : Fin (d.rowLen c)) :
    Method (LRet V N) (SolverSt V N p q) := do
  let j := d.rowCol c idx
  let mval := d.rowVal c idx
  let mabs := d.rowAbs c idx
  let oldv := st.v j
  let hv ← Method.ask (R := LRet V N) (.inl (.H oldv))
  let prod ← Method.ask (R := LRet V N) (.inl (.mul mval delta))
  let frac ← Method.ask (R := LRet V N) (.inl (.div prod R))
  let arg ← Method.ask (R := LRet V N) (.inl (.sub hv frac))
  let vnew ← Method.ask (R := LRet V N) (.inl (.Hinv arg))
  let oldM := st.MTr j
  let newM ← Method.ask (R := LRet V N) (.inl (.add oldM prod))
  let oldcB := st.colB j
  let prodB ← Method.ask (R := LRet V N) (.inl (.mul mabs diffAbsB))
  let newcB ← Method.ask (R := LRet V N) (.inl (.add oldcB prodB))
  let av ← Method.ask (R := LRet V N) (.inl (.abs vnew))
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let aNew ← Method.ask (R := LRet V N) (.inl (.add one av))
  let absg ← Method.ask (R := LRet V N) (.inl (.abs (d.g j)))
  let s1 ← Method.ask (R := LRet V N) (.inl (.add aNew absg))
  let s2 ← Method.ask (R := LRet V N) (.inl (.add s1 newcB))
  let c200 ← Method.ask (R := LRet V N) (.inl (.const 200))
  let Pnew ← Method.ask (R := LRet V N) (.inl (.mul c200 s2))
  let aMul ← Method.ask (R := LRet V N) (.inl (.mul c200 aNew))
  let T := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
  let Cnew ← Method.ask (R := LRet V N) (.inl (.mul aMul T))
  let oldAbs ← Method.ask (R := LRet V N) (.inl (.abs oldv))
  let n1 ← Method.ask (R := LRet V N) (.inl (.sub st.norm oldAbs))
  let n2 ← Method.ask (R := LRet V N) (.inl (.add n1 av))
  let tree1 ← treeSetM (N := N) st.tree (priceLeaf j) Pnew
  let tree2 ← treeSetM (N := N) tree1 (colLeaf j) Cnew
  pure
    { st with
      v := Function.update st.v j vnew
      MTr := Function.update st.MTr j newM
      colB := Function.update st.colB j newcB
      norm := n2
      tree := tree2 }

/-- Update the state fields and the two leaves for every entry of row `c`. -/
def blockUpdateLoop {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (c : Fin N) (i : Fin q) (t delta R diffAbsB : V) :
    SolverSt V N p q → ℕ → ℕ → Method (LRet V N) (SolverSt V N p q)
  | st, 0, _ => pure st
  | st, fuel + 1, k =>
      if h : k < d.rowLen c then do
        let st' ← blockUpdateEntry d c i t delta R diffAbsB st ⟨k, h⟩
        blockUpdateLoop d c i t delta R diffAbsB st' fuel (k + 1)
      else pure st

/-- The block step (yours). -/
def blockM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (nUp nDown nBis : ℕ)
    (st : SolverSt V N p q) (i : Fin q) : Method (LRet V N) (SolverSt V N p q) := do
  let c := d.coord i
  let zero ← Method.ask (R := LRet V N) (.inl (.const 0))
  let sums ← blockSumsLoop d st c (d.rowLen c) 0 zero zero
  let mv := sums.1
  let ma := sums.2
  let absr ← Method.ask (R := LRet V N) (.inl (.abs (st.r c)))
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let bOld ← Method.ask (R := LRet V N) (.inl (.add one absr))
  let bF ← Method.ask (R := LRet V N) (.inl (.add bOld (d.F0 i)))
  let totalIn ← Method.ask (R := LRet V N) (.inl (.add bF ma))
  let c200 ← Method.ask (R := LRet V N) (.inl (.const 200))
  let R ← Method.ask (R := LRet V N) (.inl (.mul c200 totalIn))
  let hr ← Method.ask (R := LRet V N) (.inl (.H (st.r c)))
  let muH ← Method.ask (R := LRet V N) (.inl (.mul d.mu hr))
  let num ← Method.ask (R := LRet V N) (.inl (.sub mv muH))
  let qv ← Method.ask (R := LRet V N) (.inl (.div num R))
  let rho ← Method.ask (R := LRet V N) (.inl (.add hr qv))
  let t ← respM c rho R (d.lo c) nUp nDown nBis
  let delta ← Method.ask (R := LRet V N) (.inl (.sub t (st.r c)))
  let absT ← Method.ask (R := LRet V N) (.inl (.abs t))
  let diffAbsB ← Method.ask (R := LRet V N) (.inl (.sub absT absr))
  let norm1 ← Method.ask (R := LRet V N) (.inl (.sub st.norm absr))
  let norm2 ← Method.ask (R := LRet V N) (.inl (.add norm1 absT))
  let stR := { st with r := Function.update st.r c t, norm := norm2 }
  let st1 ← blockUpdateLoop d c i t delta R diffAbsB stR (d.rowLen c) 0
  let bT ← Method.ask (R := LRet V N) (.inl (.add one absT))
  let bTF ← Method.ask (R := LRet V N) (.inl (.add bT (d.F0 i)))
  let blkVal ← Method.ask (R := LRet V N) (.inl (.mul c200 bTF))
  let treeB ← treeSetM (N := N) st1.tree (blockLeaf i) blkVal
  pure { st1 with tree := treeB }

/-! ### Scalar-service wrappers -/

lemma exactL_const_ensures (S : SaddleSystem) (c : ℚ) (P : ℝ → Prop) (h : P (c : ℝ)) :
    ((exactL S) (.inl (.const c))).Ensures P :=
  exactL_inl_of S (.const c) P fun z => by
    have hz : z.val = (c : ℝ) := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_add_ensures (S : SaddleSystem) (a b : ℝ) (P : ℝ → Prop) (h : P (a + b)) :
    ((exactL S) (.inl (.add a b))).Ensures P :=
  exactL_inl_of S (.add a b) P fun z => by
    have hz : z.val = a + b := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_sub_ensures (S : SaddleSystem) (a b : ℝ) (P : ℝ → Prop) (h : P (a - b)) :
    ((exactL S) (.inl (.sub a b))).Ensures P :=
  exactL_inl_of S (.sub a b) P fun z => by
    have hz : z.val = a - b := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_mul_ensures (S : SaddleSystem) (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) :
    ((exactL S) (.inl (.mul a b))).Ensures P :=
  exactL_inl_of S (.mul a b) P fun z => by
    have hz : z.val = a * b := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_div_ensures (S : SaddleSystem) (a b : ℝ) (P : ℝ → Prop) (h : P (a / b)) :
    ((exactL S) (.inl (.div a b))).Ensures P :=
  exactL_inl_of S (.div a b) P fun z => by
    have hz : z.val = a / b := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_abs_ensures (S : SaddleSystem) (a : ℝ) (P : ℝ → Prop) (h : P |a|) :
    ((exactL S) (.inl (.abs a))).Ensures P :=
  exactL_inl_of S (.abs a) P fun z => by
    have hz : z.val = |a| := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_H_ensures (S : SaddleSystem) (a : ℝ) (P : ℝ → Prop) (h : P (H a)) :
    ((exactL S) (.inl (.H a))).Ensures P :=
  exactL_inl_of S (.H a) P fun z => by
    have hz : z.val = H a := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_Hinv_ensures (S : SaddleSystem) (a : ℝ) (P : ℝ → Prop) (h : P (Hinv a)) :
    ((exactL S) (.inl (.Hinv a))).Ensures P :=
  exactL_inl_of S (.Hinv a) P fun z => by
    have hz : z.val = Hinv a := z.property
    change P z.val
    rw [hz]
    exact h

lemma exactL_le_ensures (S : SaddleSystem) (a b : ℝ) (P : Bool → Prop)
    (h : P (decide (a ≤ b))) :
    ((exactL S) (.inl (.le a b))).Ensures P :=
  exactL_inl_of S (.le a b) P fun z => by
    have hz : z.val = decide (a ≤ b) := z.property
    change P z.val
    rw [hz]
    exact h

lemma within_ask_one {V : Type} {N : ℕ} (hCost fCost : ℕ) (q : LQ V N)
    (hq : lFee hCost fCost q = 1) :
    (Method.ask (R := LRet V N) q).Within (lFee hCost fCost) 1 := by
  rw [← hq]
  exact Method.within_ask q _

/-! ### Tree updates -/

lemma blk_sumTree_set_tree (S : SaddleSystem) (n : ℕ) (w : Fin n → ℝ)
    (a : SumTreeState ℝ n) (i : Fin n) (x : ℝ)
    (hweights : a.weights = w) (hinv : STTreeInv n w a.tree) :
    ((sdLift (N := S.N) ((sumTree ℝ n).update (.set i x) a)).link (exactL S)).Ensures
      (fun res => res.2.weights = Function.update w i x ∧
        STTreeInv n (Function.update w i x) res.2.tree) := by
  rw [sdLift_link_ensures]
  let p : Method (OpRet ℝ) (SResp ℝ n × SumTreeState ℝ n) :=
    (sumTree ℝ n).update (.set i x) a
  let g : Method.Reduction (fun q : OpQ ℝ => OpR q) (LR S) :=
    fun q => Method.ask (R := LR S) (.inl q)
  have heq : p.link (fun q => exactL S (.inl q)) = (p.link exact).link g :=
    (Method.link_link p exact g).symm
  change (p.link (fun q => exactL S (.inl q))).Ensures _
  rw [heq]
  refine Method.Ensures.link ?_ g
  dsimp only [p]
  simp only [sumTree]
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_rebuild n (stUpdateNode a.tree (STLevels n) i.val x)
    (STLevels n - 1) (i.val / 2)).weaken ?_
  intro tree2 htree2
  rw [htree2]
  rw [link_pure_ensures]
  exact ⟨by simp [hweights], STTreeInv_modelRebuild_set n w a.tree hinv i x⟩

lemma treeSetM_spec (S : SaddleSystem) {p q : ℕ}
    (tree : SumTreeState ℝ (nLeaves p q)) (w w' : Fin (nLeaves p q) → ℝ)
    (idx : Fin (nLeaves p q)) (val : ℝ)
    (hweights : tree.weights = w) (hval : val = w' idx)
    (hagree : ∀ k, k ≠ idx → w' k = w k)
    (hinv : STTreeInv (nLeaves p q) w tree.tree) :
    ((treeSetM (N := S.N) tree idx val).link (exactL S)).Ensures
      (fun tree' => tree'.weights = w' ∧ STTreeInv (nLeaves p q) w' tree'.tree) := by
  unfold treeSetM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (blk_sumTree_set_tree S (nLeaves p q) w tree idx val hweights hinv).weaken ?_
  intro res hres
  have hEq : Function.update w idx val = w' := by
    funext k
    by_cases hk : k = idx
    · subst hk
      simp [hval]
    · rw [Function.update_of_ne hk]
      exact (hagree k hk).symm
  refine ⟨hres.1.trans hEq, ?_⟩
  rw [hEq] at hres
  exact hres.2

lemma treeSetM_within {V : Type} [Inhabited V] {N p q : ℕ}
    (tree : SumTreeState V (nLeaves p q)) (idx : Fin (nLeaves p q)) (val : V)
    (hCost fCost : ℕ) :
    (treeSetM (N := N) tree idx val).Within (lFee hCost fCost) (sFee p q) := by
  unfold treeSetM
  refine (sdLift_within (N := N) hCost fCost
    ((sumTree V (nLeaves p q)).update (.set idx val) tree)
    (sumTree_within V (nLeaves p q) hCost (.set idx val) tree)).bind (m := 0) ?_
  intro res
  exact Method.within_pure _ _
  -- note the bound is definitionally `samplerFee (nLeaves p q) (.set idx val)`
  -- and `simpa` could rewrite; handled below if needed

/-! ### Rep facts for one-coordinate blocks -/

lemma rep_blk_filter_eq_singleton (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (i : Fin S.q) :
    (Finset.univ.filter fun c : Fin S.N => S.blk c = i) = {d.coord i} := by
  obtain ⟨hblk, hcoord, _⟩ := hd
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hc
    have := congrArg d.coord hc
    rwa [hcoord c] at this
  · intro hc
    rw [hc]
    exact hblk i

lemma bCoef_eq_coord (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (r : Fin S.N → ℝ) (i : Fin S.q) :
    S.bCoef r i = 1 + |r (d.coord i)| := by
  unfold SaddleSystem.bCoef
  rw [rep_blk_filter_eq_singleton S d hd i]
  simp

lemma mBlock_eq_coord (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (i : Fin S.q) (j : Fin S.p) :
    S.mBlock i j = |S.M (d.coord i) j| := by
  unfold SaddleSystem.mBlock
  rw [rep_blk_filter_eq_singleton S d hd i]
  simp

lemma hsingle_coord (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (i : Fin S.q) :
    ∀ c', S.blk c' = S.blk (d.coord i) → c' = d.coord i := by
  obtain ⟨hblk, hcoord, _⟩ := hd
  intro c' hc'
  have h := congrArg d.coord hc'
  rw [hblk i] at h
  rw [hcoord c'] at h
  exact h

lemma leafWeight_price (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) :
    S.leafWeight r v (priceLeaf j) = S.priceRate r v j := by
  simp [priceLeaf, SaddleSystem.leafWeight, Fin.addCases_left]

lemma leafWeight_block (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) :
    S.leafWeight r v (blockLeaf i) =
      200 * (S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|) := by
  simp [blockLeaf, SaddleSystem.leafWeight, Fin.addCases_left, Fin.addCases_right]

lemma leafWeight_col (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) :
    S.leafWeight r v (colLeaf j) = 200 * S.aCoef v j * S.colTotal j := by
  simp [colLeaf, SaddleSystem.leafWeight, Fin.addCases_right]

lemma priceLeaf_injective {p q : ℕ} : Function.Injective (priceLeaf (p := p) (q := q)) := by
  intro a b h
  unfold priceLeaf at h
  exact Fin.castAdd_inj.mp (Fin.castAdd_inj.mp h)

lemma colLeaf_injective {p q : ℕ} : Function.Injective (colLeaf (p := p) (q := q)) := by
  intro a b h
  unfold colLeaf at h
  exact (Fin.natAdd_inj (p + q)).mp h

lemma priceLeaf_ne_colLeaf {p q : ℕ} (a b : Fin p) :
    priceLeaf (p := p) (q := q) a ≠ colLeaf (p := p) (q := q) b := by
  intro h
  have hv := congrArg Fin.val h
  unfold priceLeaf colLeaf at hv
  simp at hv
  omega

lemma blockLeaf_ne_priceLeaf {p q : ℕ} (i : Fin q) (j : Fin p) :
    blockLeaf (p := p) (q := q) i ≠ priceLeaf (p := p) (q := q) j := by
  intro h
  have hv := congrArg Fin.val h
  unfold blockLeaf priceLeaf at hv
  simp at hv
  omega

lemma blockLeaf_ne_colLeaf {p q : ℕ} (i : Fin q) (j : Fin p) :
    blockLeaf (p := p) (q := q) i ≠ colLeaf (p := p) (q := q) j := by
  intro h
  have hv := congrArg Fin.val h
  unfold blockLeaf colLeaf at hv
  simp at hv
  omega

lemma leafWeight_price_zero {S : SaddleSystem} (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) :
    S.priceRate r v j =
      200 * (1 + |v j| + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i) := by
  unfold SaddleSystem.priceRate SaddleSystem.aCoef
  ring

lemma sum_rowVal_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (c : Fin S.N) (f : Fin S.p → ℝ) :
    (∑ k : Fin (d.rowLen c), d.rowVal c k * f (d.rowCol c k)) =
      ∑ j : Fin S.p, S.M c j * f j := by
  obtain ⟨_, _, hrowInj, hrowSup, hrowVal, _⟩ := hd
  have hfilter : (Finset.univ.filter fun j : Fin S.p => S.M c j ≠ 0) =
      Finset.univ.image (d.rowCol c) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact (hrowSup c j).mp h
    · rintro ⟨k, rfl⟩
      exact (hrowSup c (d.rowCol c k)).mpr ⟨k, rfl⟩
  have hsum : (∑ j : Fin S.p, S.M c j * f j) =
      ∑ j ∈ (Finset.univ.filter fun j : Fin S.p => S.M c j ≠ 0), S.M c j * f j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : S.M c j = 0 <;> simp [h]
  rw [hsum, hfilter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k _
    rw [(hrowVal c k).1]
  · intro x _ y _ hxy
    exact hrowInj c hxy

lemma sum_rowAbs_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (c : Fin S.N) (f : Fin S.p → ℝ) :
    (∑ k : Fin (d.rowLen c), d.rowAbs c k * f (d.rowCol c k)) =
      ∑ j : Fin S.p, |S.M c j| * f j := by
  obtain ⟨_, _, hrowInj, hrowSup, hrowVal, _⟩ := hd
  have hfilter : (Finset.univ.filter fun j : Fin S.p => |S.M c j| ≠ 0) =
      Finset.univ.image (d.rowCol c) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have h' : S.M c j ≠ 0 := by simpa [abs_eq_zero] using h
      exact (hrowSup c j).mp h'
    · rintro ⟨k, rfl⟩
      have h' : S.M c (d.rowCol c k) ≠ 0 := (hrowSup c (d.rowCol c k)).mpr ⟨k, rfl⟩
      simpa [abs_eq_zero] using h'
  have hsum : (∑ j : Fin S.p, |S.M c j| * f j) =
      ∑ j ∈ (Finset.univ.filter fun j : Fin S.p => |S.M c j| ≠ 0),
        |S.M c j| * f j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : |S.M c j| = 0 <;> simp [h]
  rw [hsum, hfilter, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k _
    rw [(hrowVal c k).2]
  · intro x _ y _ hxy
    exact hrowInj c hxy

lemma sum_rowAbs_mBlock (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) (f : Fin S.p → ℝ) :
    (∑ k : Fin (d.rowLen (d.coord i)),
        d.rowAbs (d.coord i) k * f (d.rowCol (d.coord i) k)) =
      ∑ j : Fin S.p, S.mBlock i j * f j := by
  rw [sum_rowAbs_eq S d hd (d.coord i) f]
  apply Finset.sum_congr rfl
  intro j _
  rw [mBlock_eq_coord S d hd i j]

lemma sum_fin_filter_ge_succ {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    (∑ i : Fin n with k ≤ i.val, f i) =
      f ⟨k, hk⟩ + ∑ i : Fin n with k + 1 ≤ i.val, f i := by
  classical
  have hset : (Finset.univ.filter fun i : Fin n => k ≤ i.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases eq_or_lt_of_le hi with heq | hlt
      · left
        exact Fin.ext heq.symm
      · right
        omega
    · rintro (rfl | hi)
      · simp
      · omega
  have hnot : (⟨k, hk⟩ : Fin n) ∉
      (Finset.univ.filter fun i : Fin n => k + 1 ≤ i.val) := by
    simp
  rw [hset, Finset.sum_insert hnot]

lemma treeSetM_spec_self (S : SaddleSystem) {p q : ℕ}
    (tree : SumTreeState ℝ (nLeaves p q)) (idx : Fin (nLeaves p q)) (val : ℝ)
    (hinv : STTreeInv (nLeaves p q) tree.weights tree.tree) :
    ((treeSetM (N := S.N) tree idx val).link (exactL S)).Ensures
      (fun tree' => tree'.weights = Function.update tree.weights idx val ∧
        STTreeInv (nLeaves p q) (Function.update tree.weights idx val) tree'.tree) := by
  exact treeSetM_spec S tree tree.weights (Function.update tree.weights idx val)
    idx val rfl (by simp) (fun k hk => by rw [Function.update_of_ne hk]) hinv

noncomputable def blockR' {N p q : ℕ} (d : SysData ℝ N p q) (r0 : Fin N → ℝ)
    (i : Fin q) (t : ℝ) : Fin N → ℝ :=
  Function.update r0 (d.coord i) t

noncomputable def blockV' (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ) : Fin S.p → ℝ :=
  fun j => Hinv (H (v0 j) - S.M (d.coord i) j * (t - r0 (d.coord i)) / R)

def blockProc {N p q : ℕ} (d : SysData ℝ N p q) (c : Fin N) (k : ℕ) (j : Fin p) : Prop :=
  ∃ idx : Fin (d.rowLen c), idx.val < k ∧ d.rowCol c idx = j

def BlockUpdInv (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (st : SolverSt ℝ S.N S.p S.q) (k : ℕ) : Prop :=
  let c := d.coord i
  let r' := blockR' d r0 i t
  let v' := blockV' S d r0 v0 i t R
  st.r = r' ∧
  (∀ j : Fin S.p, blockProc d c k j → st.v j = v' j) ∧
  (∀ j : Fin S.p, ¬ blockProc d c k j → st.v j = v0 j) ∧
  (∀ j : Fin S.p, blockProc d c k j → st.MTr j = S.MT r' j) ∧
  (∀ j : Fin S.p, ¬ blockProc d c k j → st.MTr j = S.MT r0 j) ∧
  (∀ j : Fin S.p, blockProc d c k j →
    st.colB j = ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r' kk) ∧
  (∀ j : Fin S.p, ¬ blockProc d c k j →
    st.colB j = ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r0 kk) ∧
  st.norm = (∑ x : Fin S.N, |r' x|) + (∑ j : Fin S.p, |v0 j|) +
    ∑ idx : Fin (d.rowLen c) with idx.val < k,
      (|v' (d.rowCol c idx)| - |v0 (d.rowCol c idx)|) ∧
  (∀ idx : Fin (d.rowLen c), idx.val < k →
    st.tree.weights (priceLeaf (d.rowCol c idx)) = S.priceRate r' v' (d.rowCol c idx) ∧
    st.tree.weights (colLeaf (d.rowCol c idx)) =
      200 * S.aCoef v' (d.rowCol c idx) * S.colTotal (d.rowCol c idx)) ∧
  (∀ l : Fin (nLeaves S.p S.q),
    (¬ ∃ idx : Fin (d.rowLen c), idx.val < k ∧
      (l = priceLeaf (d.rowCol c idx) ∨ l = colLeaf (d.rowCol c idx))) →
      st.tree.weights l = S.leafWeight r0 v0 l) ∧
  STTreeInv (nLeaves S.p S.q) st.tree.weights st.tree.tree

lemma MT_update_coord (S : SaddleSystem) (r0 : Fin S.N → ℝ)
    (c0 : Fin S.N) (t : ℝ) (j : Fin S.p) :
    S.MT (Function.update r0 c0 t) j = S.MT r0 j + S.M c0 j * (t - r0 c0) := by
  unfold SaddleSystem.MT
  calc
    (∑ c, S.M c j * Function.update r0 c0 t c)
        = ∑ c, (S.M c j * r0 c + if c = c0 then S.M c0 j * (t - r0 c0) else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases h : c = c0
          · subst h
            simp
            ring
          · rw [Function.update_of_ne h]
            simp [h]
    _ = (∑ c, S.M c j * r0 c) + ∑ c, (if c = c0 then S.M c0 j * (t - r0 c0) else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ c, S.M c j * r0 c) + S.M c0 j * (t - r0 c0) := by
          congr 1
          simp [Finset.sum_ite_eq]

lemma bCoef_update_eq_of_ne (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r0 : Fin S.N → ℝ) (i : Fin S.q) (t : ℝ) (k : Fin S.q) (hk : k ≠ i) :
    S.bCoef (Function.update r0 (d.coord i) t) k = S.bCoef r0 k := by
  obtain ⟨hblk, _⟩ := hd
  unfold SaddleSystem.bCoef
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hcblk : S.blk c = k := (Finset.mem_filter.mp hc).2
  have hne : c ≠ d.coord i := by
    intro heq
    apply hk
    rw [← hcblk, heq, hblk i]
  rw [Function.update_of_ne hne]

lemma bCoef_update_on (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r0 : Fin S.N → ℝ) (i : Fin S.q) (t : ℝ) :
    S.bCoef (Function.update r0 (d.coord i) t) i = 1 + |t| := by
  rw [bCoef_eq_coord S d hd (Function.update r0 (d.coord i) t) i]
  simp

lemma colB_update_sum (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r0 : Fin S.N → ℝ) (i : Fin S.q) (t : ℝ) (j : Fin S.p) :
    (∑ kk : Fin S.q, S.mBlock kk j * S.bCoef (blockR' d r0 i t) kk) =
      (∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r0 kk) +
        S.mBlock i j * (|t| - |r0 (d.coord i)|) := by
  let b' : Fin S.q → ℝ := fun kk => S.bCoef (blockR' d r0 i t) kk
  let b0 : Fin S.q → ℝ := fun kk => S.bCoef r0 kk
  have hbi : b' i - b0 i = |t| - |r0 (d.coord i)| := by
    dsimp [b', b0]
    unfold blockR'
    rw [bCoef_update_on S d hd r0 i t, bCoef_eq_coord S d hd r0 i]
    ring
  have hterm : ∀ kk : Fin S.q,
      S.mBlock kk j * b' kk =
        S.mBlock kk j * b0 kk +
          if kk = i then S.mBlock i j * (b' i - b0 i) else 0 := by
    intro kk
    by_cases hk : kk = i
    · subst hk
      simp
      ring
    · have hbeq : b' kk = b0 kk := by
        dsimp [b', b0]
        unfold blockR'
        exact bCoef_update_eq_of_ne S d hd r0 i t kk hk
      rw [hbeq]
      simp [hk]
  calc
    (∑ kk : Fin S.q, S.mBlock kk j * b' kk)
        = ∑ kk : Fin S.q,
            (S.mBlock kk j * b0 kk +
              if kk = i then S.mBlock i j * (b' i - b0 i) else 0) := by
          apply Finset.sum_congr rfl
          intro kk _
          exact hterm kk
    _ = (∑ kk : Fin S.q, S.mBlock kk j * b0 kk) +
          ∑ kk : Fin S.q,
            (if kk = i then S.mBlock i j * (b' i - b0 i) else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ kk : Fin S.q, S.mBlock kk j * b0 kk) +
          S.mBlock i j * (b' i - b0 i) := by
          congr 1
          simp
    _ = (∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r0 kk) +
          S.mBlock i j * (|t| - |r0 (d.coord i)|) := by
          rw [hbi]

lemma blockV'_eq_self_of_not_row (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (j : Fin S.p) (hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
      d.rowCol (d.coord i) idx = j) :
    blockV' S d r0 v0 i t R j = v0 j := by
  have hrowSup := hd.2.2.2.1
  have hM0 : S.M (d.coord i) j = 0 := by
    by_contra hne
    exact hnot ((hrowSup (d.coord i) j).mp hne)
  unfold blockV'
  rw [hM0]
  simp [Hinv_H]

lemma priceRate_update_eq_not_row (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (j : Fin S.p) (hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
      d.rowCol (d.coord i) idx = j) :
    S.priceRate (blockR' d r0 i t) (blockV' S d r0 v0 i t R) j =
      S.priceRate r0 v0 j := by
  have hrowSup := hd.2.2.2.1
  have hM0 : S.M (d.coord i) j = 0 := by
    by_contra hne
    exact hnot ((hrowSup (d.coord i) j).mp hne)
  have hv : blockV' S d r0 v0 i t R j = v0 j :=
    blockV'_eq_self_of_not_row S d hd r0 v0 i t R j hnot
  have hmBlock : S.mBlock i j = 0 := by
    rw [mBlock_eq_coord S d hd i j, hM0]
    simp
  have hsum : (∑ k : Fin S.q, S.mBlock k j * S.bCoef (blockR' d r0 i t) k) =
      ∑ k : Fin S.q, S.mBlock k j * S.bCoef r0 k := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = i
    · subst hk
      rw [hmBlock]
      simp
    · have hbeq : S.bCoef (blockR' d r0 i t) k = S.bCoef r0 k := by
        unfold blockR'
        exact bCoef_update_eq_of_ne S d hd r0 i t k hk
      rw [hbeq]
  unfold SaddleSystem.priceRate SaddleSystem.aCoef
  rw [hv, hsum]

lemma colLeaf_update_eq_not_row (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (j : Fin S.p) (hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
      d.rowCol (d.coord i) idx = j) :
    200 * S.aCoef (blockV' S d r0 v0 i t R) j * S.colTotal j =
      200 * S.aCoef v0 j * S.colTotal j := by
  have hv : blockV' S d r0 v0 i t R j = v0 j :=
    blockV'_eq_self_of_not_row S d hd r0 v0 i t R j hnot
  unfold SaddleSystem.aCoef
  rw [hv]

lemma blockLeaf_update_eq_of_ne (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (k : Fin S.q) (hk : k ≠ i) :
    200 * (S.bCoef (blockR' d r0 i t) k + ∑ c with S.blk c = k, |S.F 0 c|) =
      200 * (S.bCoef r0 k + ∑ c with S.blk c = k, |S.F 0 c|) := by
  have hbeq : S.bCoef (blockR' d r0 i t) k = S.bCoef r0 k := by
    unfold blockR'
    exact bCoef_update_eq_of_ne S d hd r0 i t k hk
  rw [hbeq]

lemma sum_abs_vTarget_eq (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ) :
    (∑ j : Fin S.p, |blockV' S d r0 v0 i t R j|) =
      (∑ j : Fin S.p, |v0 j|) +
        ∑ idx : Fin (d.rowLen (d.coord i)),
          (|blockV' S d r0 v0 i t R (d.rowCol (d.coord i) idx)| -
            |v0 (d.rowCol (d.coord i) idx)|) := by
  classical
  have hrowInj := hd.2.2.1
  let P : Fin S.p → Prop := fun j =>
    ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j
  let v' := blockV' S d r0 v0 i t R
  have hPimg : (Finset.univ.filter P) =
      Finset.univ.image (d.rowCol (d.coord i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
  have hsplitV := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin S.p))) (p := P) (f := fun j => |v' j|)
  have hsplit0 := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin S.p))) (p := P) (f := fun j => |v0 j|)
  rw [hPimg, Finset.sum_image (fun x _ y _ hxy => hrowInj (d.coord i) hxy)] at hsplitV
  rw [hPimg, Finset.sum_image (fun x _ y _ hxy => hrowInj (d.coord i) hxy)] at hsplit0
  have hnotEq : (∑ j ∈ (Finset.univ.filter fun j : Fin S.p => ¬ P j), |v' j|) =
      ∑ j ∈ (Finset.univ.filter fun j : Fin S.p => ¬ P j), |v0 j| := by
    apply Finset.sum_congr rfl
    intro j hj
    have hnotP : ¬ P j := (Finset.mem_filter.mp hj).2
    congr 1
    exact blockV'_eq_self_of_not_row S d hd r0 v0 i t R j hnotP
  have hnot0 : (∑ j ∈ (Finset.univ.filter fun j : Fin S.p => ¬ P j), |v0 j|) =
      (∑ j : Fin S.p, |v0 j|) -
        ∑ idx : Fin (d.rowLen (d.coord i)),
          |v0 (d.rowCol (d.coord i) idx)| := by
    linarith [hsplit0]
  calc
    (∑ j : Fin S.p, |v' j|)
        = (∑ idx : Fin (d.rowLen (d.coord i)),
              |v' (d.rowCol (d.coord i) idx)|) +
            ∑ j ∈ (Finset.univ.filter fun j : Fin S.p => ¬ P j), |v' j| :=
          hsplitV.symm
    _ = (∑ idx : Fin (d.rowLen (d.coord i)),
              |v' (d.rowCol (d.coord i) idx)|) +
          ∑ j ∈ (Finset.univ.filter fun j : Fin S.p => ¬ P j), |v0 j| := by
          rw [hnotEq]
    _ = (∑ idx : Fin (d.rowLen (d.coord i)),
              |v' (d.rowCol (d.coord i) idx)|) +
          ((∑ j : Fin S.p, |v0 j|) -
            ∑ idx : Fin (d.rowLen (d.coord i)),
              |v0 (d.rowCol (d.coord i) idx)|) := by
          rw [hnot0]
    _ = (∑ j : Fin S.p, |v0 j|) +
          ∑ idx : Fin (d.rowLen (d.coord i)),
            (|v' (d.rowCol (d.coord i) idx)| -
              |v0 (d.rowCol (d.coord i) idx)|) := by
          rw [Finset.sum_sub_distrib]
          ring

lemma sum_fin_filter_lt_succ {n : ℕ} (f : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    (∑ i : Fin n with i.val < k + 1, f i) =
      (∑ i : Fin n with i.val < k, f i) + f ⟨k, hk⟩ := by
  classical
  have hset : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases lt_or_eq_of_le (by omega : i.val ≤ k) with hlt | heq
      · right; exact hlt
      · left; exact Fin.ext heq
    · rintro (rfl | hi)
      · simp
      · omega
  have hnot : (⟨k, hk⟩ : Fin n) ∉
      (Finset.univ.filter fun i : Fin n => i.val < k) := by
    simp
  rw [hset, Finset.sum_insert hnot]
  ring

lemma blockPredM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (hst : RepSt S d st s) (j : Fin S.p) :
    ((blockPredM d st j).link (exactL S)).Ensures
      (fun y => y = S.predict s.1 s.2 j) := by
  unfold blockPredM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.H (st.v j)) _ ?_
  intro zH
  dsimp only [opRval] at zH ⊢
  have hH : zH.val = H (st.v j) := zH.property
  rw [hH]
  refine exactL_inl_of S (.add (d.g j) (st.MTr j)) _ ?_
  intro zEg
  dsimp only [opRval] at zEg ⊢
  have hEg : zEg.val = d.g j + st.MTr j := zEg.property
  rw [hEg]
  refine exactL_inl_of S (.mul d.mu (H (st.v j))) _ ?_
  intro zMh
  dsimp only [opRval] at zMh ⊢
  have hMh : zMh.val = d.mu * H (st.v j) := zMh.property
  rw [hMh]
  refine exactL_inl_of S (.add (d.g j + st.MTr j) (d.mu * H (st.v j))) _ ?_
  intro zRes
  dsimp only [opRval] at zRes ⊢
  have hRes : zRes.val = (d.g j + st.MTr j) + d.mu * H (st.v j) := zRes.property
  rw [hRes]
  refine exactL_inl_of S (.div ((d.g j + st.MTr j) + d.mu * H (st.v j))
    (st.tree.weights (priceLeaf j))) _ ?_
  intro zFrac
  dsimp only [opRval] at zFrac ⊢
  have hFrac : zFrac.val =
      ((d.g j + st.MTr j) + d.mu * H (st.v j)) / st.tree.weights (priceLeaf j) :=
    zFrac.property
  rw [hFrac]
  refine exactL_inl_of S (.sub (H (st.v j)) (((d.g j + st.MTr j) + d.mu * H (st.v j)) /
    st.tree.weights (priceLeaf j))) _ ?_
  intro zSub
  dsimp only [opRval] at zSub ⊢
  have hSub : zSub.val = H (st.v j) - ((d.g j + st.MTr j) + d.mu * H (st.v j)) /
      st.tree.weights (priceLeaf j) := zSub.property
  rw [hSub]
  refine exactL_inl_of S (.Hinv (H (st.v j) - ((d.g j + st.MTr j) + d.mu * H (st.v j)) /
    st.tree.weights (priceLeaf j))) _ ?_
  intro zInv
  dsimp only [opRval] at zInv ⊢
  rw [show zInv.val = Hinv (H (st.v j) - ((d.g j + st.MTr j) + d.mu * H (st.v j)) /
    st.tree.weights (priceLeaf j)) from zInv.property]
  obtain ⟨hblk, hcoord, hrowInj, hrowSup, hrowVal, hcolInj, hcolSup, hcolPre,
    hg, hF0, hlo, hmu, _⟩ := hd
  rw [hst.2.1, hst.2.2.1, hg j, hmu]
  have hP : st.tree.weights (priceLeaf j) = S.priceRate s.1 s.2 j := by
    rw [hst.2.2.2.2.2.1]
    exact leafWeight_price S s.1 s.2 j
  rw [hP]
  unfold SaddleSystem.predict SaddleSystem.priceResidual
  congr 1

lemma blockPredM_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (j : Fin p) (hCost fCost : ℕ) :
    (blockPredM d st j).Within (lFee hCost fCost) (2 * hCost + 8) := by
  unfold blockPredM
  change (Method.ask (R := LRet V N) (.inl (.H (st.v j))) >>= fun hv =>
    Method.ask (R := LRet V N) (.inl (.add (d.g j) (st.MTr j))) >>= fun eg =>
    Method.ask (R := LRet V N) (.inl (.mul d.mu hv)) >>= fun mh =>
    Method.ask (R := LRet V N) (.inl (.add eg mh)) >>= fun res =>
    let Pj := st.tree.weights (priceLeaf j)
    Method.ask (R := LRet V N) (.inl (.div res Pj)) >>= fun frac =>
    Method.ask (R := LRet V N) (.inl (.sub hv frac)) >>= fun sub =>
    Method.ask (R := LRet V N) (.inl (.Hinv sub))).Within (lFee hCost fCost) (2 * hCost + 8)
  have h1 : (Method.ask (R := LRet V N) (.inl (.H (st.v j)))).Within (lFee hCost fCost) hCost := by
    simpa [lFee, opFee] using
      (Method.within_ask (R := LRet V N) (.inl (.H (st.v j))) (lFee hCost fCost))
  refine (h1.bind (m := hCost + 8) ?_).mono (by omega)
  intro hv
  have hAdd : (Method.ask (R := LRet V N)
      (.inl (.add (d.g j) (st.MTr j)))).Within (lFee hCost fCost) 1 :=
    within_ask_one hCost fCost (.inl (.add (d.g j) (st.MTr j))) (by simp [lFee, opFee])
  refine (hAdd.bind (m := hCost + 7) ?_).mono (by omega)
  intro eg
  have hMul : (Method.ask (R := LRet V N)
      (.inl (.mul d.mu hv))).Within (lFee hCost fCost) 1 :=
    within_ask_one hCost fCost (.inl (.mul d.mu hv)) (by simp [lFee, opFee])
  refine (hMul.bind (m := hCost + 6) ?_).mono (by omega)
  intro mh
  have hAdd2 : (Method.ask (R := LRet V N)
      (.inl (.add eg mh))).Within (lFee hCost fCost) 1 :=
    within_ask_one hCost fCost (.inl (.add eg mh)) (by simp [lFee, opFee])
  refine (hAdd2.bind (m := hCost + 5) ?_).mono (by omega)
  intro res
  have hDiv : (Method.ask (R := LRet V N)
      (.inl (.div res (st.tree.weights (priceLeaf j))))).Within (lFee hCost fCost) 1 :=
    within_ask_one hCost fCost
      (.inl (.div res (st.tree.weights (priceLeaf j)))) (by simp [lFee, opFee])
  refine (hDiv.bind (m := hCost + 4) ?_).mono (by omega)
  intro frac
  have hSub : (Method.ask (R := LRet V N)
      (.inl (.sub hv frac))).Within (lFee hCost fCost) 1 :=
    within_ask_one hCost fCost (.inl (.sub hv frac)) (by simp [lFee, opFee])
  refine (hSub.bind (m := hCost + 3) ?_).mono (by omega)
  intro sub
  have hlast := Method.within_ask (R := LRet V N) (.inl (.Hinv sub))
    (lFee hCost fCost)
  have hlast' : (Method.ask (R := LRet V N) (.inl (.Hinv sub))).Within
      (lFee hCost fCost) hCost := by
    simpa [lFee, opFee] using hlast
  exact hlast'.mono (by omega)

lemma blockSumsLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (hst : RepSt S d st s) (c : Fin S.N) :
    ∀ (fuel k : ℕ) (mv ma : ℝ), k + fuel = d.rowLen c →
      ((blockSumsLoop d st c fuel k mv ma).link (exactL S)).Ensures
        (fun res =>
          res.1 = mv + ∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
            d.rowVal c idx * S.predict s.1 s.2 (d.rowCol c idx) ∧
          res.2 = ma + ∑ idx : Fin (d.rowLen c) with k ≤ idx.val,
            d.rowAbs c idx * (1 + |s.2 (d.rowCol c idx)|)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k mv ma hk
    have hk0 : k = d.rowLen c := by omega
    subst k
    have hsum1 : (∑ idx : Fin (d.rowLen c) with d.rowLen c ≤ idx.val,
        d.rowVal c idx * S.predict s.1 s.2 (d.rowCol c idx)) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      simp at hidx
      omega
    have hsum2 : (∑ idx : Fin (d.rowLen c) with d.rowLen c ≤ idx.val,
        d.rowAbs c idx * (1 + |s.2 (d.rowCol c idx)|)) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      simp at hidx
      omega
    unfold blockSumsLoop
    change (mv = mv + ∑ idx : Fin (d.rowLen c) with d.rowLen c ≤ idx.val,
        d.rowVal c idx * S.predict s.1 s.2 (d.rowCol c idx) ∧
      ma = ma + ∑ idx : Fin (d.rowLen c) with d.rowLen c ≤ idx.val,
        d.rowAbs c idx * (1 + |s.2 (d.rowCol c idx)|))
    rw [hsum1, hsum2]
    simp
  | succ fuel ih =>
    intro k mv ma hk
    have hlt : k < d.rowLen c := by omega
    have hk' : (k + 1) + fuel = d.rowLen c := by omega
    simp only [blockSumsLoop]
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
    let idx : Fin (d.rowLen c) := ⟨k, hlt⟩
    let j : Fin S.p := d.rowCol c idx
    refine (blockPredM_spec S d hd st s hst j).weaken ?_
    intro vh hvh
    rw [hvh]
    refine exactL_inl_of S (.mul (d.rowVal c idx) (S.predict s.1 s.2 j)) _ ?_
    intro zTerm
    dsimp only [opRval] at zTerm ⊢
    have hTerm : zTerm.val = d.rowVal c idx * S.predict s.1 s.2 j := zTerm.property
    rw [hTerm]
    refine exactL_inl_of S (.add mv (d.rowVal c idx * S.predict s.1 s.2 j)) _ ?_
    intro zMv
    dsimp only [opRval] at zMv ⊢
    have hMv : zMv.val = mv + d.rowVal c idx * S.predict s.1 s.2 j := zMv.property
    rw [hMv]
    refine exactL_inl_of S (.abs (st.v j)) _ ?_
    intro zAv
    dsimp only [opRval] at zAv ⊢
    have hAv : zAv.val = |st.v j| := zAv.property
    rw [hAv, hst.2.1]
    refine exactL_inl_of S (.const 1) _ ?_
    intro zOne
    dsimp only [opRval] at zOne ⊢
    have hOne : zOne.val = (1 : ℝ) := by simpa using zOne.property
    rw [hOne]
    refine exactL_inl_of S (.add 1 |s.2 j|) _ ?_
    intro zA
    dsimp only [opRval] at zA ⊢
    have hA : zA.val = 1 + |s.2 j| := zA.property
    rw [hA]
    refine exactL_inl_of S (.mul (d.rowAbs c idx) (1 + |s.2 j|)) _ ?_
    intro zTermc
    dsimp only [opRval] at zTermc ⊢
    have hTermc : zTermc.val = d.rowAbs c idx * (1 + |s.2 j|) := zTermc.property
    rw [hTermc]
    refine exactL_inl_of S (.add ma (d.rowAbs c idx * (1 + |s.2 j|))) _ ?_
    intro zMa
    dsimp only [opRval] at zMa ⊢
    have hMa : zMa.val = ma + d.rowAbs c idx * (1 + |s.2 j|) := zMa.property
    rw [hMa]
    refine (ih (k + 1) (mv + d.rowVal c idx * S.predict s.1 s.2 j)
      (ma + d.rowAbs c idx * (1 + |s.2 j|)) hk').weaken ?_
    intro res hres
    have hsum1 := sum_fin_filter_ge_succ
      (fun idx : Fin (d.rowLen c) => d.rowVal c idx * S.predict s.1 s.2 (d.rowCol c idx))
      k hlt
    have hsum2 := sum_fin_filter_ge_succ
      (fun idx : Fin (d.rowLen c) => d.rowAbs c idx * (1 + |s.2 (d.rowCol c idx)|)) k hlt
    dsimp only [idx, j] at hres hsum1 hsum2
    refine ⟨?_, ?_⟩
    · rw [hres.1, hsum1]
      ring
    · rw [hres.2, hsum2]
      ring

lemma blockSumsLoop_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (c : Fin N) (hCost fCost : ℕ) :
    ∀ (fuel k : ℕ) (mv ma : V),
      (blockSumsLoop d st c fuel k mv ma).Within (lFee hCost fCost)
        (fuel * (2 * hCost + 16)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k mv ma
    unfold blockSumsLoop
    exact Method.within_pure (mv, ma) _
  | succ fuel ih =>
    intro k mv ma
    have htarget : (fuel + 1) * (2 * hCost + 16) =
        (2 * hCost + 8) + (8 + fuel * (2 * hCost + 16)) := by ring
    rw [htarget]
    simp only [blockSumsLoop]
    split_ifs with h
    · change (blockPredM d st (d.rowCol c ⟨k, h⟩) >>= fun vh =>
        Method.ask (R := LRet V N) (.inl (.mul (d.rowVal c ⟨k, h⟩) vh)) >>= fun term =>
        Method.ask (R := LRet V N) (.inl (.add mv term)) >>= fun mv' =>
        Method.ask (R := LRet V N) (.inl (.abs (st.v (d.rowCol c ⟨k, h⟩)))) >>= fun av =>
        Method.ask (R := LRet V N) (.inl (.const 1)) >>= fun one =>
        Method.ask (R := LRet V N) (.inl (.add one av)) >>= fun a =>
        Method.ask (R := LRet V N) (.inl (.mul (d.rowAbs c ⟨k, h⟩) a)) >>= fun termc =>
        Method.ask (R := LRet V N) (.inl (.add ma termc)) >>= fun ma' =>
        blockSumsLoop d st c fuel (k + 1) mv' ma').Within (lFee hCost fCost)
          ((2 * hCost + 8) + (8 + fuel * (2 * hCost + 16)))
      refine (blockPredM_within d st (d.rowCol c ⟨k, h⟩) hCost fCost).bind
        (m := 8 + fuel * (2 * hCost + 16)) ?_
      intro vh
      refine ((within_ask_one hCost fCost (.inl (.mul (d.rowVal c ⟨k, h⟩) vh))
        (by simp [lFee, opFee])).bind (m := 7 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro term
      refine ((within_ask_one hCost fCost (.inl (.add mv term))
        (by simp [lFee, opFee])).bind
        (m := 6 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro mv'
      refine ((within_ask_one hCost fCost (.inl (.abs (st.v (d.rowCol c ⟨k, h⟩))))
        (by simp [lFee, opFee])).bind
        (m := 5 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro av
      refine ((within_ask_one hCost fCost (.inl (.const 1)) (by simp [lFee, opFee])).bind
        (m := 4 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro one
      refine ((within_ask_one hCost fCost (.inl (.add one av)) (by simp [lFee, opFee])).bind
        (m := 3 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro a
      refine ((within_ask_one hCost fCost (.inl (.mul (d.rowAbs c ⟨k, h⟩) a))
        (by simp [lFee, opFee])).bind
        (m := 2 + fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro termc
      refine ((within_ask_one hCost fCost (.inl (.add ma termc))
        (by simp [lFee, opFee])).bind
        (m := fuel * (2 * hCost + 16)) ?_).mono (by omega)
      intro ma'
      exact ih (k + 1) mv' ma'
    · exact (Method.within_pure (R := LRet V N) (a := (mv, ma))
        (fee := lFee hCost fCost) (n := 0)).mono (by omega)

lemma blockUpdateEntry_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (t R delta diffAbsB : ℝ)
    (hdelta : delta = t - r0 (d.coord i))
    (hdiff : diffAbsB = |t| - |r0 (d.coord i)|)
    (st : SolverSt ℝ S.N S.p S.q) (k : ℕ)
    (idx : Fin (d.rowLen (d.coord i))) (hidx : idx.val = k)
    (hinv : BlockUpdInv S d r0 v0 i t R st k) :
    ((blockUpdateEntry d (d.coord i) i t delta R diffAbsB st idx).link
      (exactL S)).Ensures
      (fun st' => BlockUpdInv S d r0 v0 i t R st' (k + 1)) := by
  classical
  let c : Fin S.N := d.coord i
  let r' : Fin S.N → ℝ := blockR' d r0 i t
  let v' : Fin S.p → ℝ := blockV' S d r0 v0 i t R
  let j : Fin S.p := d.rowCol c idx
  let mval : ℝ := d.rowVal c idx
  let mabs : ℝ := d.rowAbs c idx
  have hrowInj := hd.2.2.1
  have hrowSup := hd.2.2.2.1
  have hrowVal := hd.2.2.2.2.1
  have hg := hd.2.2.2.2.2.2.2.2.1
  have hcolPre := hd.2.2.2.2.2.2.2.1
  dsimp only [BlockUpdInv] at hinv
  obtain ⟨hr, hvP, hvN, hMP, hMN, hBP, hBN, hnorm, htree, hother, hInvv⟩ := hinv
  have hnotProc : ¬ blockProc d c k j := by
    rintro ⟨idx', hlt, hrow⟩
    have heq : idx' = idx := hrowInj c (by
      change d.rowCol c idx' = d.rowCol c idx
      exact hrow)
    have hval := congrArg Fin.val heq
    omega
  have holdv : st.v j = v0 j := hvN j hnotProc
  have hmval : mval = S.M c j := by
    dsimp [mval, j]
    exact (hrowVal c idx).1
  have hmabs : mabs = |S.M c j| := by
    dsimp [mabs, j]
    exact (hrowVal c idx).2
  unfold blockUpdateEntry
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.H (st.v j)) _ ?_
  intro zH
  dsimp only [opRval] at zH ⊢
  have hH : zH.val = H (st.v j) := zH.property
  rw [hH]
  refine exactL_inl_of S (.mul mval delta) _ ?_
  intro zProd
  dsimp only [opRval] at zProd ⊢
  have hProd : zProd.val = mval * delta := zProd.property
  rw [hProd]
  refine exactL_inl_of S (.div (mval * delta) R) _ ?_
  intro zFrac
  dsimp only [opRval] at zFrac ⊢
  have hFrac : zFrac.val = (mval * delta) / R := zFrac.property
  rw [hFrac]
  refine exactL_inl_of S (.sub (H (st.v j)) ((mval * delta) / R)) _ ?_
  intro zArg
  dsimp only [opRval] at zArg ⊢
  have hArg : zArg.val = H (st.v j) - (mval * delta) / R := zArg.property
  rw [hArg]
  refine exactL_inl_of S (.Hinv (H (st.v j) - (mval * delta) / R)) _ ?_
  intro zVnew
  dsimp only [opRval] at zVnew ⊢
  have hVnew : zVnew.val = Hinv (H (st.v j) - (mval * delta) / R) := zVnew.property
  rw [hVnew]
  refine exactL_inl_of S (.add (st.MTr j) (mval * delta)) _ ?_
  intro zNewM
  dsimp only [opRval] at zNewM ⊢
  have hNewM : zNewM.val = st.MTr j + mval * delta := zNewM.property
  rw [hNewM]
  refine exactL_inl_of S (.mul mabs diffAbsB) _ ?_
  intro zProdB
  dsimp only [opRval] at zProdB ⊢
  have hProdB : zProdB.val = mabs * diffAbsB := zProdB.property
  rw [hProdB]
  refine exactL_inl_of S (.add (st.colB j) (mabs * diffAbsB)) _ ?_
  intro zNewB
  dsimp only [opRval] at zNewB ⊢
  have hNewB : zNewB.val = st.colB j + mabs * diffAbsB := zNewB.property
  rw [hNewB]
  refine exactL_inl_of S (.abs (Hinv (H (st.v j) - (mval * delta) / R))) _ ?_
  intro zAv
  dsimp only [opRval] at zAv ⊢
  have hAv : zAv.val = |Hinv (H (st.v j) - (mval * delta) / R)| := zAv.property
  rw [hAv]
  refine exactL_inl_of S (.const 1) _ ?_
  intro zOne
  dsimp only [opRval] at zOne ⊢
  have hOne : zOne.val = (1 : ℝ) := by simpa using zOne.property
  rw [hOne]
  refine exactL_inl_of S
    (.add 1 |Hinv (H (st.v j) - (mval * delta) / R)|) _ ?_
  intro zAnew
  dsimp only [opRval] at zAnew ⊢
  have hAnew : zAnew.val = 1 + |Hinv (H (st.v j) - (mval * delta) / R)| :=
    zAnew.property
  rw [hAnew]
  refine exactL_inl_of S (.abs (d.g j)) _ ?_
  intro zAbsg
  dsimp only [opRval] at zAbsg ⊢
  have hAbsg : zAbsg.val = |d.g j| := zAbsg.property
  rw [hAbsg]
  refine exactL_inl_of S
    (.add (1 + |Hinv (H (st.v j) - (mval * delta) / R)|) |d.g j|) _ ?_
  intro zS1
  dsimp only [opRval] at zS1 ⊢
  have hS1 : zS1.val =
      1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j| := zS1.property
  rw [hS1]
  refine exactL_inl_of S
    (.add (1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|)
      (st.colB j + mabs * diffAbsB)) _ ?_
  intro zS2
  dsimp only [opRval] at zS2 ⊢
  have hS2 : zS2.val =
      (1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|) +
        (st.colB j + mabs * diffAbsB) := zS2.property
  rw [hS2]
  refine exactL_inl_of S (.const 200) _ ?_
  intro z200
  dsimp only [opRval] at z200 ⊢
  have h200 : z200.val = (200 : ℝ) := by simpa using z200.property
  rw [h200]
  refine exactL_inl_of S
    (.mul 200 ((1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|) +
      (st.colB j + mabs * diffAbsB))) _ ?_
  intro zPnew
  dsimp only [opRval] at zPnew ⊢
  have hPnew : zPnew.val =
      200 * ((1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|) +
        (st.colB j + mabs * diffAbsB)) := zPnew.property
  rw [hPnew]
  refine exactL_inl_of S
    (.mul 200 (1 + |Hinv (H (st.v j) - (mval * delta) / R)|)) _ ?_
  intro zAmul
  dsimp only [opRval] at zAmul ⊢
  have hAmul : zAmul.val =
      200 * (1 + |Hinv (H (st.v j) - (mval * delta) / R)|) := zAmul.property
  rw [hAmul]
  refine exactL_inl_of S
    (.mul (200 * (1 + |Hinv (H (st.v j) - (mval * delta) / R)|))
      (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) _ ?_
  intro zCnew
  dsimp only [opRval] at zCnew ⊢
  have hCnew : zCnew.val =
      (200 * (1 + |Hinv (H (st.v j) - (mval * delta) / R)|)) *
        d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ := zCnew.property
  rw [hCnew]
  refine exactL_inl_of S (.abs (st.v j)) _ ?_
  intro zOldAbs
  dsimp only [opRval] at zOldAbs ⊢
  have hOldAbs : zOldAbs.val = |st.v j| := zOldAbs.property
  rw [hOldAbs]
  refine exactL_inl_of S (.sub st.norm |st.v j|) _ ?_
  intro zN1
  dsimp only [opRval] at zN1 ⊢
  have hN1 : zN1.val = st.norm - |st.v j| := zN1.property
  rw [hN1]
  refine exactL_inl_of S
    (.add (st.norm - |st.v j|) |Hinv (H (st.v j) - (mval * delta) / R)|) _ ?_
  intro zN2
  dsimp only [opRval] at zN2 ⊢
  have hN2 : zN2.val =
      st.norm - |st.v j| + |Hinv (H (st.v j) - (mval * delta) / R)| := zN2.property
  rw [hN2]
  refine (treeSetM_spec_self S st.tree (priceLeaf j)
    (200 * ((1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|) +
      (st.colB j + mabs * diffAbsB))) hInvv).weaken ?_
  intro tree1 htree1
  have hI1 : STTreeInv (nLeaves S.p S.q) tree1.weights tree1.tree := by
    rw [htree1.1]
    exact htree1.2
  refine (treeSetM_spec_self S tree1 (colLeaf j)
    ((200 * (1 + |Hinv (H (st.v j) - (mval * delta) / R)|)) *
      d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) hI1).weaken ?_
  intro tree2 htree2
  -- Goal: BlockUpdInv for the updated state.
  have hvj : Hinv (H (st.v j) - (mval * delta) / R) = v' j := by
    unfold v'
    rw [holdv, hdelta, hmval]
    congr 1
  have hcolB_new :
      (∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r0 kk) +
        S.mBlock i j * (|t| - |r0 (d.coord i)|) =
      ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r' kk := by
    have h := colB_update_sum S d hd r0 i t j
    exact h.symm
  have hmBlock : S.mBlock i j = mabs := by
    rw [mBlock_eq_coord S d hd i j]
    exact hmabs.symm
  have hB_sum_final : st.colB j + mabs * diffAbsB =
      ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r' kk := by
    rw [hBN j hnotProc, hdiff, ← hmBlock]
    exact hcolB_new
  have hPtarget :
      200 * ((1 + |Hinv (H (st.v j) - (mval * delta) / R)| + |d.g j|) +
        (st.colB j + mabs * diffAbsB)) =
      S.priceRate r' v' j := by
    have hgj : d.g j = S.g j := hg j
    unfold SaddleSystem.priceRate SaddleSystem.aCoef
    rw [hvj, hgj, hB_sum_final]
  have hCtarget :
      (200 * (1 + |Hinv (H (st.v j) - (mval * delta) / R)|)) *
        d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ =
      200 * S.aCoef v' j * S.colTotal j := by
    have hT : d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ = S.colTotal j :=
      colPre_last_eq_colTotal S d hd j
    unfold SaddleSystem.aCoef
    rw [hvj, hT]
  have hMTr_new : st.MTr j + mval * delta = S.MT r' j := by
    have hmt : S.MT r' j = S.MT r0 j + S.M c j * (t - r0 c) := by
      dsimp [r', blockR']
      exact MT_update_coord S r0 (d.coord i) t j
    rw [hMN j hnotProc, hdelta, hmval, hmt]
  dsimp only [j, c, r', v'] at *
  dsimp only [BlockUpdInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- r field unchanged
    exact hr
  · -- processed v at k+1
    intro jj hproc
    rcases hproc with ⟨idx', hlt, hrow⟩
    by_cases heq : idx' = idx
    · subst heq
      have hj_eq : jj = j := hrow.symm
      subst hj_eq
      change Function.update st.v (d.rowCol (d.coord i) idx')
        (Hinv (H (st.v (d.rowCol (d.coord i) idx')) - mval * delta / R)) j =
        blockV' S d r0 v0 i t R j
      rw [Function.update_self]
      exact hvj
    · have hlt' : idx'.val < k := by
        have : idx'.val ≠ idx.val := by
          intro hval; apply heq; exact Fin.ext hval
        omega
      have hproc' : blockProc d c k jj := ⟨idx', hlt', hrow⟩
      have hj_ne : jj ≠ j := by
        intro hj
        apply heq
        apply hrowInj c
        exact hrow.trans hj
      change Function.update st.v (d.rowCol (d.coord i) idx)
        (Hinv (H (st.v (d.rowCol (d.coord i) idx)) - mval * delta / R)) jj =
        blockV' S d r0 v0 i t R jj
      rw [Function.update_of_ne hj_ne]
      exact hvP jj hproc'
  · -- unprocessed v at k+1
    intro jj hnot
    have hnotj : jj ≠ j := by
      intro hj
      apply hnot
      refine ⟨idx, ?_, hj.symm⟩
      rw [hidx]
      omega
    have hnot' : ¬ blockProc d c k jj := by
      intro hproc
      apply hnot
      rcases hproc with ⟨idx', hlt, hrow⟩
      exact ⟨idx', by omega, hrow⟩
    change Function.update st.v (d.rowCol (d.coord i) idx)
      (Hinv (H (st.v (d.rowCol (d.coord i) idx)) - mval * delta / R)) jj =
      v0 jj
    rw [Function.update_of_ne hnotj]
    exact hvN jj hnot'
  · -- processed MTr at k+1
    intro jj hproc
    rcases hproc with ⟨idx', hlt, hrow⟩
    by_cases heq : idx' = idx
    · subst heq
      have hj_eq : jj = j := hrow.symm
      subst hj_eq
      change Function.update st.MTr (d.rowCol (d.coord i) idx')
        (st.MTr (d.rowCol (d.coord i) idx') + mval * delta) j =
        S.MT (blockR' d r0 i t) j
      rw [Function.update_self]
      exact hMTr_new
    · have hlt' : idx'.val < k := by
        have : idx'.val ≠ idx.val := by
          intro hval; apply heq; exact Fin.ext hval
        omega
      have hproc' : blockProc d c k jj := ⟨idx', hlt', hrow⟩
      have hj_ne : jj ≠ j := by
        intro hj
        apply heq
        apply hrowInj c
        exact hrow.trans hj
      change Function.update st.MTr (d.rowCol (d.coord i) idx)
        (st.MTr (d.rowCol (d.coord i) idx) + mval * delta) jj =
        S.MT (blockR' d r0 i t) jj
      rw [Function.update_of_ne hj_ne]
      exact hMP jj hproc'
  · -- unprocessed MTr at k+1
    intro jj hnot
    have hnotj : jj ≠ j := by
      intro hj
      apply hnot
      refine ⟨idx, ?_, hj.symm⟩
      rw [hidx]
      omega
    have hnot' : ¬ blockProc d c k jj := by
      intro hproc
      apply hnot
      rcases hproc with ⟨idx', hlt, hrow⟩
      exact ⟨idx', by omega, hrow⟩
    change Function.update st.MTr (d.rowCol (d.coord i) idx)
      (st.MTr (d.rowCol (d.coord i) idx) + mval * delta) jj =
      S.MT r0 jj
    rw [Function.update_of_ne hnotj]
    exact hMN jj hnot'
  · -- processed colB at k+1
    intro jj hproc
    rcases hproc with ⟨idx', hlt, hrow⟩
    by_cases heq : idx' = idx
    · subst heq
      have hj_eq : jj = j := hrow.symm
      subst hj_eq
      change Function.update st.colB (d.rowCol (d.coord i) idx')
        (st.colB (d.rowCol (d.coord i) idx') + mabs * diffAbsB) j =
        ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef (blockR' d r0 i t) kk
      rw [Function.update_self]
      exact hB_sum_final
    · have hlt' : idx'.val < k := by
        have : idx'.val ≠ idx.val := by
          intro hval; apply heq; exact Fin.ext hval
        omega
      have hproc' : blockProc d c k jj := ⟨idx', hlt', hrow⟩
      have hj_ne : jj ≠ j := by
        intro hj
        apply heq
        apply hrowInj c
        exact hrow.trans hj
      change Function.update st.colB (d.rowCol (d.coord i) idx)
        (st.colB (d.rowCol (d.coord i) idx) + mabs * diffAbsB) jj =
        ∑ kk : Fin S.q, S.mBlock kk jj * S.bCoef (blockR' d r0 i t) kk
      rw [Function.update_of_ne hj_ne]
      exact hBP jj hproc'
  · -- unprocessed colB at k+1
    intro jj hnot
    have hnotj : jj ≠ j := by
      intro hj
      apply hnot
      refine ⟨idx, ?_, hj.symm⟩
      rw [hidx]
      omega
    have hnot' : ¬ blockProc d c k jj := by
      intro hproc
      apply hnot
      rcases hproc with ⟨idx', hlt, hrow⟩
      exact ⟨idx', by omega, hrow⟩
    change Function.update st.colB (d.rowCol (d.coord i) idx)
      (st.colB (d.rowCol (d.coord i) idx) + mabs * diffAbsB) jj =
      ∑ kk : Fin S.q, S.mBlock kk jj * S.bCoef r0 kk
    rw [Function.update_of_ne hnotj]
    exact hBN jj hnot'
  · -- norm
    have hklt : k < d.rowLen c := by rw [← hidx]; exact idx.isLt
    have hsum := sum_fin_filter_lt_succ
      (fun idx : Fin (d.rowLen c) => |v' (d.rowCol c idx)| - |v0 (d.rowCol c idx)|)
      hklt
    have hidxfin : (⟨k, hklt⟩ : Fin (d.rowLen c)) = idx := Fin.ext hidx.symm
    have hvj_abs : |Hinv (H (st.v j) - (mval * delta) / R)| = |v' j| := by
      rw [hvj]
    have hstv : |st.v j| = |v0 j| := by rw [holdv]
    dsimp only [c, v'] at hsum
    simp only [hidxfin] at hsum
    rw [hnorm, hvj_abs, hstv]
    rw [hsum]
    ring
  · -- processed leaves
    intro idx' hidx'
    rw [htree2.1, htree1.1]
    -- two updates
    by_cases hleq : idx'.val = k
    · have heqidx : idx' = idx := Fin.ext (hleq.trans hidx.symm)
      subst heqidx
      constructor
      · rw [Function.update_of_ne (by
            intro h; exact priceLeaf_ne_colLeaf _ _ h)]
        rw [Function.update_self]
        exact hPtarget
      · rw [Function.update_self]
        exact hCtarget
    · have hlt' : idx'.val < k := by omega
      have hne_j : d.rowCol c idx' ≠ j := by
        intro hrow
        have heq := hrowInj c hrow
        have hval := congrArg Fin.val heq
        rw [hidx] at hval
        omega
      have hprice_ne : priceLeaf (d.rowCol c idx') ≠ priceLeaf j :=
        fun h => hne_j (priceLeaf_injective (p := S.p) (q := S.q) h)
      have hcol_ne : colLeaf (d.rowCol c idx') ≠ colLeaf j :=
        fun h => hne_j (colLeaf_injective (p := S.p) (q := S.q) h)
      have hprice_ne_col : priceLeaf (d.rowCol c idx') ≠ colLeaf j :=
        priceLeaf_ne_colLeaf (p := S.p) (q := S.q) _ _
      have hcol_ne_price : colLeaf (d.rowCol c idx') ≠ priceLeaf j :=
        fun h => priceLeaf_ne_colLeaf (p := S.p) (q := S.q) _ _ h.symm
      constructor
      · rw [Function.update_of_ne hprice_ne_col, Function.update_of_ne hprice_ne]
        exact (htree idx' hlt').1
      · rw [Function.update_of_ne hcol_ne, Function.update_of_ne hcol_ne_price]
        exact (htree idx' hlt').2
  · -- other leaves
    intro l hnotproc
    rw [htree2.1, htree1.1]
    have hne_price : l ≠ priceLeaf j := by
      intro hl
      apply hnotproc
      refine ⟨idx, ?_, Or.inl hl⟩
      rw [hidx]; omega
    have hne_col : l ≠ colLeaf j := by
      intro hl
      apply hnotproc
      refine ⟨idx, ?_, Or.inr hl⟩
      rw [hidx]; omega
    rw [Function.update_of_ne hne_col, Function.update_of_ne hne_price]
    apply hother l
    intro hproc
    rcases hproc with ⟨idx', hlt, hrow⟩
    apply hnotproc
    exact ⟨idx', by omega, hrow⟩
  · -- tree invariant
    rw [htree2.1]
    exact htree2.2

lemma within_ask_H {V : Type} {N : ℕ} (hCost fCost : ℕ) (a : V) :
    (Method.ask (R := LRet V N) (.inl (.H a))).Within (lFee hCost fCost) hCost := by
  simpa [lFee, opFee] using
    (Method.within_ask (R := LRet V N) (.inl (.H a)) (lFee hCost fCost))

lemma within_ask_Hinv {V : Type} {N : ℕ} (hCost fCost : ℕ) (a : V) :
    (Method.ask (R := LRet V N) (.inl (.Hinv a))).Within (lFee hCost fCost) hCost := by
  simpa [lFee, opFee] using
    (Method.within_ask (R := LRet V N) (.inl (.Hinv a)) (lFee hCost fCost))

set_option maxHeartbeats 400000 in
lemma blockUpdateEntry_within {V : Type} [Inhabited V] {N p q : ℕ}
    (d : SysData V N p q) (c : Fin N) (i : Fin q) (t delta R diffAbsB : V)
    (st : SolverSt V N p q) (idx : Fin (d.rowLen c)) (hCost fCost : ℕ) :
    (blockUpdateEntry d c i t delta R diffAbsB st idx).Within (lFee hCost fCost)
      (2 * hCost + 2 * sFee p q + 19) := by
  unfold blockUpdateEntry
  dsimp only
  rw [show 2 * hCost + 2 * sFee p q + 19 = hCost + (hCost + 2 * sFee p q + 19) by ring]
  refine (within_ask_H hCost fCost _).bind (m := hCost + 2 * sFee p q + 19) ?_
  intro hv
  rw [show hCost + 2 * sFee p q + 19 = 1 + (hCost + 2 * sFee p q + 18) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := hCost + 2 * sFee p q + 18) ?_
  intro prod
  rw [show hCost + 2 * sFee p q + 18 = 1 + (hCost + 2 * sFee p q + 17) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := hCost + 2 * sFee p q + 17) ?_
  intro frac
  rw [show hCost + 2 * sFee p q + 17 = 1 + (hCost + 2 * sFee p q + 16) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := hCost + 2 * sFee p q + 16) ?_
  intro arg
  rw [show hCost + 2 * sFee p q + 16 = hCost + (2 * sFee p q + 16) by ring]
  refine (within_ask_Hinv hCost fCost _).bind (m := 2 * sFee p q + 16) ?_
  intro vnew
  rw [show 2 * sFee p q + 16 = 1 + (2 * sFee p q + 15) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 15) ?_
  intro newM
  rw [show 2 * sFee p q + 15 = 1 + (2 * sFee p q + 14) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 14) ?_
  intro prodB
  rw [show 2 * sFee p q + 14 = 1 + (2 * sFee p q + 13) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 13) ?_
  intro newcB
  rw [show 2 * sFee p q + 13 = 1 + (2 * sFee p q + 12) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 12) ?_
  intro av
  rw [show 2 * sFee p q + 12 = 1 + (2 * sFee p q + 11) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 11) ?_
  intro one
  rw [show 2 * sFee p q + 11 = 1 + (2 * sFee p q + 10) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 10) ?_
  intro aNew
  rw [show 2 * sFee p q + 10 = 1 + (2 * sFee p q + 9) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 9) ?_
  intro absg
  rw [show 2 * sFee p q + 9 = 1 + (2 * sFee p q + 8) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 8) ?_
  intro s1
  rw [show 2 * sFee p q + 8 = 1 + (2 * sFee p q + 7) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 7) ?_
  intro s2
  rw [show 2 * sFee p q + 7 = 1 + (2 * sFee p q + 6) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 6) ?_
  intro c200
  rw [show 2 * sFee p q + 6 = 1 + (2 * sFee p q + 5) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 5) ?_
  intro Pnew
  rw [show 2 * sFee p q + 5 = 1 + (2 * sFee p q + 4) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 4) ?_
  intro aMul
  rw [show 2 * sFee p q + 4 = 1 + (2 * sFee p q + 3) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 3) ?_
  intro Cnew
  rw [show 2 * sFee p q + 3 = 1 + (2 * sFee p q + 2) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 2) ?_
  intro oldAbs
  rw [show 2 * sFee p q + 2 = 1 + (2 * sFee p q + 1) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q + 1) ?_
  intro n1
  rw [show 2 * sFee p q + 1 = 1 + (2 * sFee p q) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := 2 * sFee p q) ?_
  intro n2
  rw [show 2 * sFee p q = sFee p q + (sFee p q) by ring]
  refine (treeSetM_within st.tree (priceLeaf (d.rowCol c idx)) Pnew hCost fCost).bind (m := sFee p q) ?_
  intro tree1
  rw [show sFee p q = sFee p q + (0) by ring]
  refine (treeSetM_within tree1 (colLeaf (d.rowCol c idx)) Cnew hCost fCost).bind (m := 0) ?_
  intro tree2
  exact Method.within_pure _ _

lemma blockUpdateLoop_within {V : Type} [Inhabited V] {N p q : ℕ}
    (d : SysData V N p q) (c : Fin N) (i : Fin q) (t delta R diffAbsB : V) :
    ∀ (st : SolverSt V N p q) (fuel k : ℕ) (hCost fCost : ℕ),
      (blockUpdateLoop d c i t delta R diffAbsB st fuel k).Within (lFee hCost fCost)
        (fuel * (2 * hCost + 2 * sFee p q + 19)) := by
  intro st fuel
  induction fuel generalizing st with
  | zero =>
    intro k hCost fCost
    unfold blockUpdateLoop
    exact Method.within_pure st _
  | succ fuel ih =>
    intro k hCost fCost
    unfold blockUpdateLoop
    split_ifs with hk
    · have htarget : (fuel + 1) * (2 * hCost + 2 * sFee p q + 19) =
          (2 * hCost + 2 * sFee p q + 19) +
            fuel * (2 * hCost + 2 * sFee p q + 19) := by ring
      rw [htarget]
      refine (blockUpdateEntry_within d c i t delta R diffAbsB st ⟨k, hk⟩
        hCost fCost).bind (m := fuel * (2 * hCost + 2 * sFee p q + 19)) ?_
      intro st'
      exact ih st' (k + 1) hCost fCost
    · exact (Method.within_pure st _).mono (Nat.zero_le _)

lemma blockUpdateLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (t R : ℝ) :
    ∀ (st : SolverSt ℝ S.N S.p S.q) (k fuel : ℕ),
      k + fuel = d.rowLen (d.coord i) →
      BlockUpdInv S d r0 v0 i t R st k →
      ((blockUpdateLoop d (d.coord i) i t (t - r0 (d.coord i)) R
        (|t| - |r0 (d.coord i)|) st fuel k).link (exactL S)).Ensures
        (fun st' => BlockUpdInv S d r0 v0 i t R st' (k + fuel)) := by
  intro st k fuel
  induction fuel generalizing st k with
  | zero =>
    intro hk hinv
    have hk0 : k = d.rowLen (d.coord i) := by omega
    subst hk0
    unfold blockUpdateLoop
    rw [Nat.add_zero]
    exact hinv
  | succ fuel ih =>
    intro hk hinv
    have hlt : k < d.rowLen (d.coord i) := by omega
    unfold blockUpdateLoop
    rw [dif_pos hlt]
    simp only [Method.link_bind, Method.ensures_bind]
    refine (blockUpdateEntry_spec S d hd i r0 v0 t R (t - r0 (d.coord i))
      (|t| - |r0 (d.coord i)|) rfl rfl st k ⟨k, hlt⟩ rfl hinv).weaken ?_
    intro st' hst'
    have hk' : k + 1 + fuel = d.rowLen (d.coord i) := by omega
    have hres := ih st' (k + 1) hk' hst'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres


lemma sum_filter_zero_le {n : ℕ} (f : Fin n → ℝ) :
    (∑ idx : Fin n with 0 ≤ idx.val, f idx) = ∑ idx : Fin n, f idx := by
  rw [Finset.filter_true_of_mem]
  intro idx _
  exact Nat.zero_le _

lemma sum_abs_update_coord {n : ℕ} (f : Fin n → ℝ) (c : Fin n) (t : ℝ) :
    (∑ x : Fin n, |Function.update f c t x|) =
      (∑ x : Fin n, |f x|) - |f c| + |t| := by
  have hterm : ∀ x : Fin n, |Function.update f c t x| =
      |f x| + if x = c then (|t| - |f c|) else 0 := by
    intro x
    by_cases hx : x = c
    · subst hx
      rw [Function.update_self]
      simp
    · rw [Function.update_of_ne hx]
      simp [hx]
  calc
    (∑ x : Fin n, |Function.update f c t x|)
        = ∑ x : Fin n, (|f x| + if x = c then (|t| - |f c|) else 0) :=
          Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x : Fin n, |f x|) +
          ∑ x : Fin n, (if x = c then (|t| - |f c|) else 0) :=
          Finset.sum_add_distrib
    _ = (∑ x : Fin n, |f x|) + (|t| - |f c|) := by simp
    _ = (∑ x : Fin n, |f x|) - |f c| + |t| := by ring

lemma sum_M_sub_update (S : SaddleSystem) (r0 : Fin S.N → ℝ) (c0 : Fin S.N) (t : ℝ)
    (j : Fin S.p) :
    (∑ c, S.M c j * (Function.update r0 c0 t c - r0 c)) =
      S.M c0 j * (t - r0 c0) := by
  calc
    (∑ c, S.M c j * (Function.update r0 c0 t c - r0 c))
        = ∑ c, (if c = c0 then S.M c0 j * (t - r0 c0) else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases h : c = c0
          · subst h
            simp
          · rw [Function.update_of_ne h]
            simp [h]
    _ = S.M c0 j * (t - r0 c0) := by simp

lemma blockV'_eq_blockStep (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (r0 : Fin S.N → ℝ) (v0 : Fin S.p → ℝ) (i : Fin S.q) (t R : ℝ)
    (hR : R = S.blockRate r0 v0 i) :
    blockV' S d r0 v0 i t R = (S.blockStep r0 v0 i (blockR' d r0 i t)).2 := by
  funext j
  unfold blockV' SaddleSystem.blockStep
  rw [hR]
  congr 1
  dsimp only [blockR']
  rw [sum_M_sub_update S r0 (d.coord i) t j]

lemma blockProc_rowLen_iff {N p q : ℕ} (d : SysData ℝ N p q) (c : Fin N) (j : Fin p) :
    blockProc d c (d.rowLen c) j ↔ ∃ idx : Fin (d.rowLen c), d.rowCol c idx = j := by
  unfold blockProc
  constructor
  · rintro ⟨idx, _, h⟩
    exact ⟨idx, h⟩
  · rintro ⟨idx, h⟩
    exact ⟨idx, idx.isLt, h⟩

lemma blockUpdInv_zero (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s)
    (i : Fin S.q) (t R : ℝ) :
    BlockUpdInv S d s.1 s.2 i t R
      { st with
        r := Function.update st.r (d.coord i) t,
        norm := st.norm - |st.r (d.coord i)| + |t| } 0 := by
  classical
  obtain ⟨hr, hv, hMTr, hcolB, hnorm, htree, hinv⟩ := h
  let c : Fin S.N := d.coord i
  dsimp only [BlockUpdInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Function.update st.r c t = blockR' d s.1 i t
    rw [hr]
    rfl
  · intro j hj
    rcases hj with ⟨idx, hlt, _⟩
    omega
  · intro j _
    exact congrFun hv j
  · intro j hj
    rcases hj with ⟨idx, hlt, _⟩
    omega
  · intro j _
    exact congrFun hMTr j
  · intro j hj
    rcases hj with ⟨idx, hlt, _⟩
    omega
  · intro j _
    exact congrFun hcolB j
  · -- norm
    have hsum0 : (∑ idx : Fin (d.rowLen c) with idx.val < 0,
        (|blockV' S d s.1 s.2 i t R (d.rowCol c idx)| -
          |s.2 (d.rowCol c idx)|)) = 0 := by
      apply Finset.sum_eq_zero
      intro idx hidx
      simp at hidx
    rw [hsum0, add_zero]
    have hr' : (∑ x : Fin S.N, |blockR' d s.1 i t x|) =
        (∑ x : Fin S.N, |s.1 x|) - |s.1 c| + |t| := by
      dsimp only [blockR', c]
      exact sum_abs_update_coord s.1 (d.coord i) t
    rw [hnorm, hr']
    have hrc : |st.r c| = |s.1 c| := by rw [hr]
    rw [hrc]
    ring
  · intro idx hidx
    omega
  · intro l _
    exact congrFun htree l
  · exact hinv

theorem blockM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (nUp nDown nBis : ℕ) (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s)
    (i : Fin S.q) :
    ((blockM d nUp nDown nBis st i).link (exactL S)).Ensures
      (fun st' => RepSt S d st'
        (S.blockStep s.1 s.2 i (respFun S d nUp nDown nBis s.1 s.2 i))) := by
  have hd0 : d.Rep S := hd
  obtain ⟨hblk, hcoord, hrowInj, hrowSup, hrowVal, hcolInj, hcolSup, hcolPre, hg, hF0,
    hlo, hmu, _⟩ := hd
  unfold blockM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const 0) _ ?_
  intro z0
  dsimp only [opRval] at z0 ⊢
  have h0 : z0.val = (0 : ℝ) := by simpa using z0.property
  rw [h0]
  refine (blockSumsLoop_spec S d hd0 st s h (d.coord i) (d.rowLen (d.coord i)) 0 0 0
    (by omega)).weaken ?_
  intro sums hs
  refine exactL_inl_of S (.abs (st.r (d.coord i))) _ ?_
  intro zAbsr
  refine exactL_inl_of S (.const 1) _ ?_
  intro zOne
  refine exactL_inl_of S (.add zOne.val zAbsr.val) _ ?_
  intro zBOld
  refine exactL_inl_of S (.add zBOld.val (d.F0 i)) _ ?_
  intro zBF
  refine exactL_inl_of S (.add zBF.val sums.2) _ ?_
  intro zTotalIn
  refine exactL_inl_of S (.const 200) _ ?_
  intro zC200
  refine exactL_inl_of S (.mul zC200.val zTotalIn.val) _ ?_
  intro zR
  refine exactL_inl_of S (.H (st.r (d.coord i))) _ ?_
  intro zHr
  refine exactL_inl_of S (.mul d.mu zHr.val) _ ?_
  intro zMuH
  refine exactL_inl_of S (.sub sums.1 zMuH.val) _ ?_
  intro zNum
  refine exactL_inl_of S (.div zNum.val zR.val) _ ?_
  intro zQv
  refine exactL_inl_of S (.add zHr.val zQv.val) _ ?_
  intro zRho
  have hmv : sums.1 = S.Mv (S.predict s.1 s.2) (d.coord i) := by
    rw [hs.1, zero_add, sum_filter_zero_le]
    exact sum_rowVal_eq S d hd0 (d.coord i) (fun j => S.predict s.1 s.2 j)
  have hma : sums.2 = ∑ j : Fin S.p, S.mBlock i j * S.aCoef s.2 j := by
    rw [hs.2, zero_add, sum_filter_zero_le]
    have hsm := sum_rowAbs_mBlock S d hd0 i (S.aCoef s.2)
    simpa [SaddleSystem.aCoef] using hsm
  have hOne : zOne.val = (1 : ℝ) := by simpa using zOne.property
  have hC200 : zC200.val = (200 : ℝ) := by simpa using zC200.property
  have hR_i : zR.val = S.blockRate s.1 s.2 i := by
    rw [zR.property, zC200.property, zTotalIn.property, zBF.property, zBOld.property,
      zOne.property, zAbsr.property, h.1, hma]
    simp only [Rat.cast_one, Rat.cast_ofNat]
    rw [SaddleSystem.blockRate, bCoef_eq_coord S d hd0 s.1 i]
    rw [hF0 i]
  have hR_c : zR.val = S.blockRate s.1 s.2 (S.blk (d.coord i)) := by
    rw [hblk i]
    exact hR_i
  have hRho : zRho.val = H (s.1 (d.coord i)) +
      (S.Mv (S.predict s.1 s.2) (d.coord i) - S.mu * H (s.1 (d.coord i))) / zR.val := by
    rw [zRho.property, zQv.property, zNum.property, zMuH.property, zHr.property]
    rw [show H (st.r (d.coord i)) = H (s.1 (d.coord i)) from
      congrArg H (congrFun h.1 (d.coord i))]
    rw [hmu, hmv]
  refine (respM_spec S s.1 s.2 (d.coord i) (hsingle_coord S d hd0 i) hR_c hRho
    (d.lo (d.coord i)) nUp nDown nBis).weaken ?_
  intro t ht
  refine exactL_inl_of S (.sub t (st.r (d.coord i))) _ ?_
  intro zDelta
  refine exactL_inl_of S (.abs t) _ ?_
  intro zAbsT
  refine exactL_inl_of S (.sub zAbsT.val zAbsr.val) _ ?_
  intro zDiff
  refine exactL_inl_of S (.sub st.norm zAbsr.val) _ ?_
  intro zNorm1
  refine exactL_inl_of S (.add zNorm1.val zAbsT.val) _ ?_
  intro zNorm2
  have hDelta : zDelta.val = t - s.1 (d.coord i) := by
    rw [zDelta.property, h.1]
  have hDiff : zDiff.val = |t| - |s.1 (d.coord i)| := by
    rw [zDiff.property, zAbsT.property, zAbsr.property, h.1]
  have hNorm2 : zNorm2.val = st.norm - |st.r (d.coord i)| + |t| := by
    rw [zNorm2.property, zNorm1.property, zAbsT.property, zAbsr.property]
  dsimp only [opRval]
  rw [hDelta, hDiff, hNorm2]
  let stR : SolverSt ℝ S.N S.p S.q :=
    { st with
      r := Function.update st.r (d.coord i) t
      norm := st.norm - |st.r (d.coord i)| + |t| }
  refine (blockUpdateLoop_spec S d hd0 i s.1 s.2 t zR.val stR
    0 (d.rowLen (d.coord i)) (by omega)
    (blockUpdInv_zero S d hd0 st s h i t zR.val)).weaken ?_
  intro st1 hst1
  refine exactL_inl_of S (.add zOne.val zAbsT.val) _ ?_
  intro zBT
  refine exactL_inl_of S (.add zBT.val (d.F0 i)) _ ?_
  intro zBTF
  refine exactL_inl_of S (.mul zC200.val zBTF.val) _ ?_
  intro zBlkVal
  have hInv1 : STTreeInv (nLeaves S.p S.q) st1.tree.weights st1.tree.tree := by
    have h' : BlockUpdInv S d s.1 s.2 i t zR.val st1 (d.rowLen (d.coord i)) := by
      simpa using hst1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hInv1'⟩ := h'
    exact hInv1' 
  refine (treeSetM_spec_self S st1.tree (blockLeaf i) zBlkVal.val hInv1).weaken ?_
  intro treeB htreeB
  let r' : Fin S.N → ℝ := blockR' d s.1 i t
  let v' : Fin S.p → ℝ := blockV' S d s.1 s.2 i t zR.val
  have htS : t = respVal (S.phi1 s.1 s.2 (d.coord i)) (S.lo (d.coord i))
      nUp nDown nBis := by
    rw [ht, hlo (d.coord i)]
  have hr'_resp : r' = respFun S d nUp nDown nBis s.1 s.2 i := by
    dsimp only [r', blockR', respFun]
    rw [htS]
  have hv'_step : v' = (S.blockStep s.1 s.2 i r').2 := by
    dsimp only [v', r']
    exact blockV'_eq_blockStep S d hd0 s.1 s.2 i t zR.val hR_i
  have h' : BlockUpdInv S d s.1 s.2 i t zR.val st1 (d.rowLen (d.coord i)) := by
    simpa using hst1
  rcases h' with ⟨hr1, hvP1, hvN1, hMP1, hMN1, hBP1, hBN1, hnorm1, htree1, hother1, hInv1'⟩
  have hMzero_not : ∀ j : Fin S.p,
      (¬ ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j) →
      S.M (d.coord i) j = 0 := by
    intro j hj
    by_contra hne
    exact hj ((hrowSup (d.coord i) j).mp hne)
  have hproc_iff : ∀ j : Fin S.p,
      blockProc d (d.coord i) (d.rowLen (d.coord i)) j ↔
        ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j :=
    fun j => blockProc_rowLen_iff d (d.coord i) j
  -- weights of the intermediate tree away from the block leaf
  have hpre : ∀ l : Fin (nLeaves S.p S.q), l ≠ blockLeaf i →
      st1.tree.weights l = S.leafWeight r' v' l := by
    intro l hlne
    induction l using Fin.addCases with
    | left l1 =>
      induction l1 using Fin.addCases with
      | left j =>
        change st1.tree.weights (priceLeaf j) = S.leafWeight r' v' (priceLeaf j)
        rw [leafWeight_price S r' v' j]
        by_cases hrow : ∃ idx : Fin (d.rowLen (d.coord i)),
            d.rowCol (d.coord i) idx = j
        · obtain ⟨idx, hidx⟩ := hrow
          have hp : blockProc d (d.coord i) (d.rowLen (d.coord i)) j :=
            (hproc_iff j).mpr ⟨idx, hidx⟩
          have hw := (htree1 idx idx.isLt).1
          rw [hidx] at hw
          exact hw
        · have hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
              idx.val < d.rowLen (d.coord i) ∧
                (priceLeaf (p := S.p) (q := S.q) j =
                  priceLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx) ∨
                priceLeaf (p := S.p) (q := S.q) j =
                  colLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx)) := by
            rintro ⟨idx, _, h | h⟩
            · exact hrow ⟨idx, (priceLeaf_injective (p := S.p) (q := S.q) h).symm⟩
            · exact priceLeaf_ne_colLeaf (p := S.p) (q := S.q) j _ h
          rw [hother1 _ hnot, leafWeight_price S s.1 s.2 j]
          exact (priceRate_update_eq_not_row S d hd0 s.1 s.2 i t zR.val j hrow).symm
      | right k =>
        change st1.tree.weights (blockLeaf k) = S.leafWeight r' v' (blockLeaf k)
        have hki : k ≠ i := by
          intro hki
          subst hki
          exact hlne rfl
        have hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
            idx.val < d.rowLen (d.coord i) ∧
              (blockLeaf (p := S.p) (q := S.q) k =
                priceLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx) ∨
              blockLeaf (p := S.p) (q := S.q) k =
                colLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx)) := by
          rintro ⟨idx, _, h | h⟩
          · exact blockLeaf_ne_priceLeaf (p := S.p) (q := S.q) k _ h
          · exact blockLeaf_ne_colLeaf (p := S.p) (q := S.q) k _ h
        rw [hother1 _ hnot, leafWeight_block S s.1 s.2 k, leafWeight_block S r' v' k]
        exact (blockLeaf_update_eq_of_ne S d hd0 s.1 s.2 i t zR.val k hki).symm
    | right j =>
      change st1.tree.weights (colLeaf j) = S.leafWeight r' v' (colLeaf j)
      rw [leafWeight_col S r' v' j]
      by_cases hrow : ∃ idx : Fin (d.rowLen (d.coord i)),
          d.rowCol (d.coord i) idx = j
      · obtain ⟨idx, hidx⟩ := hrow
        have hw := (htree1 idx idx.isLt).2
        rw [hidx] at hw
        exact hw
      · have hnot : ¬ ∃ idx : Fin (d.rowLen (d.coord i)),
            idx.val < d.rowLen (d.coord i) ∧
              (colLeaf (p := S.p) (q := S.q) j =
                priceLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx) ∨
              colLeaf (p := S.p) (q := S.q) j =
                colLeaf (p := S.p) (q := S.q) (d.rowCol (d.coord i) idx)) := by
          rintro ⟨idx, _, h | h⟩
          · exact priceLeaf_ne_colLeaf (p := S.p) (q := S.q) _ j h.symm
          · exact hrow ⟨idx, (colLeaf_injective (p := S.p) (q := S.q) h).symm⟩
        rw [hother1 _ hnot, leafWeight_col S s.1 s.2 j]
        exact (colLeaf_update_eq_not_row S d hd0 s.1 s.2 i t zR.val j hrow).symm
  rw [← hr'_resp]
  unfold RepSt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hr1
  · funext j
    rw [← hv'_step]
    by_cases hrow : ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j
    · exact hvP1 j ((hproc_iff j).mpr hrow)
    · have hn : ¬ blockProc d (d.coord i) (d.rowLen (d.coord i)) j :=
        fun hp => hrow ((hproc_iff j).mp hp)
      rw [hvN1 j hn]
      exact (blockV'_eq_self_of_not_row S d hd0 s.1 s.2 i t zR.val j hrow).symm
  · funext j
    by_cases hrow : ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j
    · exact hMP1 j ((hproc_iff j).mpr hrow)
    · have hn : ¬ blockProc d (d.coord i) (d.rowLen (d.coord i)) j :=
        fun hp => hrow ((hproc_iff j).mp hp)
      rw [hMN1 j hn]
      have hM0 := hMzero_not j hrow
      have hmt := MT_update_coord S s.1 (d.coord i) t j
      change S.MT s.1 j = S.MT r' j
      dsimp only [r']
      rw [show blockR' d s.1 i t = Function.update s.1 (d.coord i) t from rfl, hmt, hM0]
      ring
  · funext j
    by_cases hrow : ∃ idx : Fin (d.rowLen (d.coord i)), d.rowCol (d.coord i) idx = j
    · exact hBP1 j ((hproc_iff j).mpr hrow)
    · have hn : ¬ blockProc d (d.coord i) (d.rowLen (d.coord i)) j :=
        fun hp => hrow ((hproc_iff j).mp hp)
      rw [hBN1 j hn]
      have hM0 := hMzero_not j hrow
      have hmb0 : S.mBlock i j = 0 := by
        rw [mBlock_eq_coord S d hd0 i j, hM0]
        simp
      have hsum := colB_update_sum S d hd0 s.1 i t j
      change (∑ kk : Fin S.q, S.mBlock kk j * S.bCoef s.1 kk) =
        ∑ kk : Fin S.q, S.mBlock kk j * S.bCoef r' kk
      dsimp only [r']
      rw [show blockR' d s.1 i t = blockR' d s.1 i t from rfl, hsum, hmb0]
      ring
  · rw [hnorm1]
    have hfilt : (∑ idx : Fin (d.rowLen (d.coord i)) with
        idx.val < d.rowLen (d.coord i),
        (|v' (d.rowCol (d.coord i) idx)| - |s.2 (d.rowCol (d.coord i) idx)|)) =
        ∑ idx : Fin (d.rowLen (d.coord i)),
          (|v' (d.rowCol (d.coord i) idx)| - |s.2 (d.rowCol (d.coord i) idx)|) := by
      rw [Finset.filter_true_of_mem]
      intro idx _
      exact idx.isLt
    rw [hfilt, ← hv'_step]
    have hsumv := sum_abs_vTarget_eq S d hd0 s.1 s.2 i t zR.val
    change (∑ x : Fin S.N, |r' x|) + (∑ j : Fin S.p, |s.2 j|) +
      ∑ idx : Fin (d.rowLen (d.coord i)),
        (|v' (d.rowCol (d.coord i) idx)| - |s.2 (d.rowCol (d.coord i) idx)|) =
      (∑ x : Fin S.N, |r' x|) + (∑ j : Fin S.p, |v' j|)
    rw [add_assoc]
    rw [← hsumv]
  · rw [← hv'_step]
    rw [htreeB.1]
    funext l
    by_cases hl : l = blockLeaf i
    · subst hl
      rw [Function.update_self]
      change zBlkVal.val = S.leafWeight r' v' (blockLeaf i)
      rw [leafWeight_block S r' v' i]
      have hblkVal : zBlkVal.val =
          200 * (S.bCoef r' i + ∑ c with S.blk c = i, |S.F 0 c|) := by
        rw [zBlkVal.property, zBTF.property, zBT.property, hOne, zAbsT.property, hC200]
        have hb : S.bCoef r' i = 1 + |t| := by
          dsimp only [r']
          simpa [blockR'] using bCoef_update_on S d hd0 s.1 i t
        rw [hb, hF0 i]
      exact hblkVal
    · rw [Function.update_of_ne hl]
      exact hpre l hl
  · show STTreeInv (nLeaves S.p S.q) treeB.weights treeB.tree
    rw [htreeB.1]
    exact htreeB.2

theorem blockM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (nUp nDown nBis : ℕ) (st : SolverSt V N p q) (i : Fin q) (hCost fCost : ℕ) :
    (blockM d nUp nDown nBis st i).Within (lFee hCost fCost)
      ((d.rowLen (d.coord i) + 1) * (4 * hCost + 4 * sFee p q + 40) + 2 +
        (nUp + nDown + nBis) * (hCost + fCost + 8)) := by
  unfold blockM
  dsimp only
  rw [show ((d.rowLen (d.coord i) + 1) * (4 * hCost + 4 * sFee p q + 40) + 2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) = (1) + (((d.rowLen (d.coord i) * (2 * hCost + 16)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := ((d.rowLen (d.coord i) * (2 * hCost + 16)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))))))) ?_
  intro zero
  rw [show ((d.rowLen (d.coord i) * (2 * hCost + 16)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))))) = ((d.rowLen (d.coord i) * (2 * hCost + 16))) + ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))))) by ring]
  refine (blockSumsLoop_within d st (d.coord i) hCost fCost (d.rowLen (d.coord i)) 0 zero zero).bind (m := (1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))))) ?_
  intro sums
  rw [show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))))) = (1) + ((1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))))) ?_
  intro absr
  rw [show (1 + (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))) = (1) + ((1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))))) ?_
  intro one
  rw [show (1 + (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))) = (1) + ((1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))))) ?_
  intro bOld
  rw [show (1 + (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))) = (1) + ((1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))))) ?_
  intro bF
  rw [show (1 + (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))) = (1) + ((1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))))) ?_
  intro totalIn
  rw [show (1 + (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))) = (1) + ((1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))))) ?_
  intro c200
  rw [show (1 + (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))) = (1) + ((hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))))) ?_
  intro R
  rw [show (hCost + (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))) = (hCost) + ((1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))) by ring]
  refine (within_ask_H hCost fCost _).bind (m := (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))))) ?_
  intro hr
  rw [show (1 + (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))) = (1) + ((1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))))) ?_
  intro muH
  rw [show (1 + (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))) = (1) + ((1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))))) ?_
  intro num
  rw [show (1 + (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))) = (1) + ((1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))))) ?_
  intro qv
  rw [show (1 + ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))) = (1) + (((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))))) ?_
  intro rho
  rw [show ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) + (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))) = ((2 + (nUp + nDown + nBis) * (hCost + fCost + 8))) + ((1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))) by ring]
  refine (respM_within hCost fCost (d.coord i) rho R (d.lo (d.coord i)) nUp nDown nBis).bind (m := (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))))) ?_
  intro t
  rw [show (1 + (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))) = (1) + ((1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))))) ?_
  intro delta
  rw [show (1 + (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))) = (1) + ((1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))))) ?_
  intro absT
  rw [show (1 + (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))) = (1) + ((1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))))) ?_
  intro diffAbsB
  rw [show (1 + (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))) = (1) + ((1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))))) ?_
  intro norm1
  rw [show (1 + ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))) = (1) + (((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))))) ?_
  intro norm2
  rw [show ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19)) + (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))) = ((d.rowLen (d.coord i) * (2 * hCost + 2 * sFee p q + 19))) + ((1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))) by ring]
  refine (blockUpdateLoop_within d (d.coord i) i t delta R diffAbsB
    { st with r := Function.update st.r (d.coord i) t, norm := norm2 } (d.rowLen (d.coord i)) 0 hCost fCost).bind (m := (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))))) ?_
  intro st1
  rw [show (1 + (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))) = (1) + ((1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))))) ?_
  intro bT
  rw [show (1 + (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))) = (1) + ((1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)))) ?_
  intro bTF
  rw [show (1 + (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))) = (1) + ((sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))) by ring]
  refine (within_ask_one hCost fCost _ (by simp [lFee, opFee])).bind (m := (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20))) ?_
  intro blkVal
  rw [show (sFee p q + (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)) = (sFee p q) + ((d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)) by ring]
  refine (treeSetM_within st1.tree (blockLeaf i) blkVal hCost fCost).bind (m := (d.rowLen (d.coord i) * (2 * sFee p q + 5) + 3 * hCost + 3 * sFee p q + 20)) ?_
  intro treeB
  exact Method.within_pure _ _

end BlockFlow.Impl
