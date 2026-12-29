import BlockFlow.Impl.SumTree
import BlockFlow.Impl.BlockResponse
import BlockFlow.Spec.SolverState
import BlockFlow.Rbcd.TwoLevel

/-!
# L2: solver state, data and state layer (task L2a, PLAN §3B, D12)

Scope: one-coordinate blocks (the max-flow case; larger blocks need the ellipsoid solver, R4b).

**Data** (`SysData V N p q`, manager-written): the saddle system in sparse form over the opaque
scalar type `V`: the coordinate of each block, the nonzeros of each row of `M` (with absolute
values), per column the blocks with `m_ij ≠ 0` and their prefix sums (static second-level
sampler, paper §5.2 leaf table), `g`, `‖F_i(0)‖₁`, `lo`, `µ`. `SysData.Rep` ties it to `S` at `ℝ`.

**State** (yours: `SolverSt`, `RepSt`, `buildM`, `stopM`, `readM`): suggested fields: `r`, `v`,
`MTr j = Σ_c M c j r c`, `colB j = Σ_i m_ij b_i` (so `P_j = 200(a_j + |g_j| + colB j)`), the
norm `Σ|r| + Σ|v|`, and a `SumTreeState V (S.p + S.q + S.p)` holding the leaf weights
(`leafWeight`, Rbcd/TwoLevel.lean: price leaves `P_j`, block leaves `200(b_i + ‖F_i(0)‖₁)`,
column leaves `200 a_j T_j`); `RepSt` says each field equals its formula for the abstract
iterate `s = (r, v)` and the tree's weights are `leafWeight r v`. Use `Impl.sumTree` (its
`update` methods, linked into `LRet` by `Sum.inl` questions) for the leaves.

All your methods are generic over `V` (no arithmetic outside `ask`s; O(1) bookkeeping between
asks). Later tasks (price step, block step, option draw) use your `SolverSt`/`RepSt`.

Frozen (manager-written statements; the five definitions marked "yours" are agent-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd Finset

/-- The saddle system in sparse form. -/
structure SysData (V : Type) (N p q : ℕ) where
  coord : Fin q → Fin N
  rowLen : Fin N → ℕ
  rowCol : (c : Fin N) → Fin (rowLen c) → Fin p
  rowVal : (c : Fin N) → Fin (rowLen c) → V
  rowAbs : (c : Fin N) → Fin (rowLen c) → V
  colLen : Fin p → ℕ
  colBlk : (j : Fin p) → Fin (colLen j) → Fin q
  colPre : (j : Fin p) → Fin (colLen j + 1) → V
  g : Fin p → V
  F0 : Fin q → V
  lo : Fin N → V
  mu : V

/-- `d` represents `S` (one-coordinate blocks). -/
def SysData.Rep (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) : Prop :=
  (∀ i, S.blk (d.coord i) = i) ∧ (∀ c, d.coord (S.blk c) = c) ∧
  (∀ c, Function.Injective (d.rowCol c)) ∧
  (∀ c j, S.M c j ≠ 0 ↔ ∃ k, d.rowCol c k = j) ∧
  (∀ c k, d.rowVal c k = S.M c (d.rowCol c k) ∧ d.rowAbs c k = |S.M c (d.rowCol c k)|) ∧
  (∀ j, Function.Injective (d.colBlk j)) ∧
  (∀ j i, S.mBlock i j ≠ 0 ↔ ∃ k, d.colBlk j k = i) ∧
  (∀ j (k : Fin (d.colLen j + 1)),
    d.colPre j k = ∑ k' : Fin (d.colLen j) with k'.val < k.val, S.mBlock (d.colBlk j k') j) ∧
  (∀ j, d.g j = S.g j) ∧ (∀ i, d.F0 i = ∑ c with S.blk c = i, |S.F 0 c|) ∧
  (∀ c, d.lo c = S.lo c) ∧ d.mu = S.mu ∧
  (∀ j, StrictMono (d.colBlk j))

/-- Leaves of the sampling tree. -/
abbrev nLeaves (p q : ℕ) : ℕ := p + q + p

/-- Fee of one sampler operation on the leaf tree. -/
def sFee (p q : ℕ) : ℕ := 4 * (Nat.log 2 (nLeaves p q) + 2)

/-- Private solver state data (yours). -/
structure SolverStData (V : Type) (N p q : ℕ) where
  r : Fin N → V
  v : Fin p → V
  MTr : Fin p → V
  colB : Fin p → V
  norm : V
  tree : SumTreeState V (nLeaves p q)

/-- Private solver state (yours). -/
abbrev SolverSt (V : Type) (N p q : ℕ) : Type := SolverStData V N p q

/-- Representation relation (yours). -/
def RepSt (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (st : SolverSt ℝ S.N S.p S.q)
    (s : Iter S) : Prop :=
  st.r = s.1 ∧ st.v = s.2 ∧
  st.MTr = (fun j => S.MT s.1 j) ∧
  st.colB = (fun j => ∑ i, S.mBlock i j * S.bCoef s.1 i) ∧
  st.norm = ((∑ c, |s.1 c|) + ∑ j, |s.2 j|) ∧
  st.tree.weights = S.leafWeight s.1 s.2 ∧
  STTreeInv (nLeaves S.p S.q) st.tree.weights st.tree.tree

/-- Lift a scalar-service method to the local-step interface. -/
def sdLift {V : Type} {N : ℕ} {A : Type} :
    Method (OpRet V) A → Method (LRet V N) A
  | .done a => .done a
  | .call q k => .call (.inl q) (fun r => sdLift (k r))

lemma sdLift_accounts {V : Type} {N : ℕ} {A : Type} (hCost fCost : ℕ)
    (p : Method (OpRet V) A) : ∀ (P : A → ℕ → Prop),
    p.Accounts (opFee hCost) P →
      (sdLift (N := N) p).Accounts (lFee hCost fCost) P := by
  induction p with
  | done a => intro P h; exact h
  | call q k ih =>
    intro P h r
    exact ih r (fun a t => P a (opFee hCost q + t)) (h r)

lemma sdLift_within {V : Type} {N : ℕ} {A : Type} (hCost fCost : ℕ)
    (p : Method (OpRet V) A) {n : ℕ} (h : p.Within (opFee hCost) n) :
    (sdLift (N := N) p).Within (lFee hCost fCost) n :=
  sdLift_accounts hCost fCost p (fun _ t => t ≤ n) h

lemma sdLift_link_eq {V : Type} {N : ℕ} {A : Type} {J : Type} {T : J → Type}
    (impl : Method.Reduction (LRet V N) T) (p : Method (OpRet V) A) :
    (sdLift (N := N) p).link impl =
      p.link (fun q => impl (Sum.inl q)) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    simp only [sdLift, Method.link]
    congr 1
    funext r
    exact ih r

lemma sdLift_link_ensures {V : Type} {N : ℕ} {A : Type} {J : Type} {T : J → Type}
    (impl : Method.Reduction (LRet V N) T) (p : Method (OpRet V) A) (P : A → Prop) :
    ((sdLift (N := N) p).link impl).Ensures P ↔
      (p.link (fun q => impl (Sum.inl q))).Ensures P := by
  rw [sdLift_link_eq]

/-! ### Zero-iterate leaf weights from the sparse data -/

/-- Price leaf value at the zero iterate. -/
def zeroPriceM {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) :
    Method (LRet V N) V := do
  let ga ← Method.ask (R := LRet V N) (.inl (.abs (d.g j)))
  let t := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
  let s ← Method.ask (R := LRet V N) (.inl (.add ga t))
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let w ← Method.ask (R := LRet V N) (.inl (.add s one))
  let c ← Method.ask (R := LRet V N) (.inl (.const 200))
  Method.ask (R := LRet V N) (.inl (.mul c w))

/-- Block leaf value at the zero iterate. -/
def zeroBlockM {V : Type} {N p q : ℕ} (d : SysData V N p q) (i : Fin q) :
    Method (LRet V N) V := do
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let s ← Method.ask (R := LRet V N) (.inl (.add one (d.F0 i)))
  let c ← Method.ask (R := LRet V N) (.inl (.const 200))
  Method.ask (R := LRet V N) (.inl (.mul c s))

/-- Column leaf value at the zero iterate. -/
def zeroColM {V : Type} {N p q : ℕ} (d : SysData V N p q) (j : Fin p) :
    Method (LRet V N) V := do
  let c ← Method.ask (R := LRet V N) (.inl (.const 200))
  let t := d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
  Method.ask (R := LRet V N) (.inl (.mul c t))

/-- Leaf value at any index, at the zero iterate. -/
def zeroLeafM {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (k : Fin (nLeaves p q)) : Method (LRet V N) V :=
  Fin.addCases (motive := fun _ => Method (LRet V N) V)
    (Fin.addCases (motive := fun _ => Method (LRet V N) V)
      (fun j => zeroPriceM d j) (fun i => zeroBlockM d i))
    (fun j => zeroColM d j) k

/-- Populate all leaf entries `0 .. k-1` of a function. -/
def buildLeafLoop {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) :
    (k : ℕ) → (Fin (nLeaves p q) → V) →
      Method (LRet V N) (Fin (nLeaves p q) → V)
  | 0, acc => pure acc
  | k + 1, acc => do
      if h : k < nLeaves p q then
        let val ← zeroLeafM d ⟨k, h⟩
        buildLeafLoop d k (Function.update acc ⟨k, h⟩ val)
      else pure acc

/-- Build the state for the zero iterate (yours). -/
def buildM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) :
    Method (LRet V N) (SolverSt V N p q) := do
  let w ← buildLeafLoop d (nLeaves p q) (fun _ => default)
  let obj := sumTree V (nLeaves p q)
  let res ← sdLift (obj.update (.load w) obj.initial)
  let colB : Fin p → V := fun j =>
    d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩
  pure
    { r := fun _ => default
      v := fun _ => default
      MTr := fun _ => default
      colB := colB
      norm := default
      tree := res.2 }

/-- Stop test `Bcut ≤ Σ|r| + Σ|v|` (yours). -/
def stopM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (Bcut : V)
    (st : SolverSt V N p q) : Method (LRet V N) Bool :=
  Method.ask (R := LRet V N) (q := (Sum.inl (.le Bcut st.norm) : LQ V N))

/-- Read the iterate (yours). -/
def readM {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) : Method (LRet V N) ((Fin N → V) × (Fin p → V)) :=
  pure (st.r, st.v)

/-! ### Semantic lemmas for the sparse data -/

lemma bCoef_zero_eq_one (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) : S.bCoef (0 : Fin S.N → ℝ) i = 1 := by
  obtain ⟨hblk, hcoord, _⟩ := hd
  unfold SaddleSystem.bCoef
  have hcard : (univ.filter fun c : Fin S.N => S.blk c = i).card = 1 := by
    have hset : (univ.filter fun c : Fin S.N => S.blk c = i) = {d.coord i} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc
        have := congrArg d.coord hc
        rwa [hcoord c] at this
      · intro hc
        rw [hc]
        exact hblk i
    rw [hset]
    simp
  have hsum : (∑ c with S.blk c = i, |(0 : Fin S.N → ℝ) c|) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp
  rw [hcard, hsum]
  norm_num

lemma colPre_last_eq_colTotal (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) :
    d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ = S.colTotal j := by
  obtain ⟨_, _, _, _, _, hcolInj, hcolSup, hcolPre, _⟩ := hd
  unfold SaddleSystem.colTotal
  rw [hcolPre j ⟨d.colLen j, Nat.lt_succ_self _⟩]
  have hfilt : (Finset.univ.filter fun k' : Fin (d.colLen j) =>
      k'.val < (⟨d.colLen j, Nat.lt_succ_self _⟩ : Fin (d.colLen j + 1)).val) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro k' _
    exact k'.isLt
  rw [hfilt]
  let f : Fin S.q → ℝ := fun i => S.mBlock i j
  let g : Fin (d.colLen j) → Fin S.q := fun k => d.colBlk j k
  have hsup' : ∀ i, f i ≠ 0 ↔ ∃ k, g k = i := fun i => hcolSup j i
  have hfilter : (Finset.univ.filter fun i : Fin S.q => f i ≠ 0) =
      Finset.univ.image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (hsup' i).mp h
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact (hsup' i).mpr ⟨k, hk⟩
  have hsumf : (∑ i : Fin S.q, f i) =
      ∑ i ∈ (Finset.univ.filter fun i : Fin S.q => f i ≠ 0), f i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : f i = 0
    · simp [h]
    · simp [h]
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin (d.colLen j))) := by
    intro x _ y _ hxy
    exact hcolInj j hxy
  rw [hsumf, hfilter, Finset.sum_image hinj]

lemma priceRate_zero (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) :
    S.priceRate (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ) j =
      200 * (1 + |S.g j| + S.colTotal j) := by
  unfold SaddleSystem.priceRate SaddleSystem.aCoef
  have hsum : (∑ i : Fin S.q,
      S.mBlock i j * S.bCoef (0 : Fin S.N → ℝ) i) = S.colTotal j := by
    unfold SaddleSystem.colTotal
    apply Finset.sum_congr rfl
    intro i _
    rw [bCoef_zero_eq_one S d hd i, mul_one]
  simp only [Pi.zero_apply, abs_zero, add_zero]
  rw [hsum]

lemma blockLeaf_zero (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) :
    200 * (S.bCoef (0 : Fin S.N → ℝ) i +
        ∑ c with S.blk c = i, |S.F 0 c|) = 200 * (1 + d.F0 i) := by
  have hb := bCoef_zero_eq_one S d hd i
  obtain ⟨_, _, _, _, _, _, _, _, _, hF0, _, _⟩ := hd
  rw [hb, ← hF0 i]

lemma colLeaf_zero (S : SaddleSystem) (j : Fin S.p) :
    200 * S.aCoef (0 : Fin S.p → ℝ) j * S.colTotal j =
      200 * S.colTotal j := by
  unfold SaddleSystem.aCoef
  simp

lemma leafWeight_zero_price (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) :
    S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ)
        (Fin.castAdd S.p (Fin.castAdd S.q j)) =
      200 * (1 + |S.g j| + S.colTotal j) := by
  simp only [SaddleSystem.leafWeight, Fin.addCases_left]
  exact priceRate_zero S d hd j

lemma leafWeight_zero_block (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) :
    S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ)
        (Fin.castAdd S.p (Fin.natAdd S.p i)) =
      200 * (1 + d.F0 i) := by
  simp only [SaddleSystem.leafWeight, Fin.addCases_left, Fin.addCases_right]
  exact blockLeaf_zero S d hd i

lemma leafWeight_zero_col (S : SaddleSystem) (j : Fin S.p) :
    S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ)
        (Fin.natAdd (S.p + S.q) j) =
      200 * S.colTotal j := by
  simp only [SaddleSystem.leafWeight, Fin.addCases_right]
  exact colLeaf_zero S j

lemma zeroPriceM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) :
    ((zeroPriceM d j).link (exactL S)).Ensures
      (fun v => v = 200 * (1 + |S.g j| + S.colTotal j)) := by
  unfold zeroPriceM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.abs (d.g j)) _ ?_
  intro zga
  dsimp only [opRval]
  have hga : zga.val = |d.g j| := zga.property
  refine exactL_inl_of S (.add zga.val (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) _ ?_
  intro zs
  dsimp only [opRval]
  have hs : zs.val = zga.val + d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩ := zs.property
  refine exactL_inl_of S (.const 1) _ ?_
  intro zone
  dsimp only [opRval]
  have hone : zone.val = (1 : ℝ) := by simpa using zone.property
  refine exactL_inl_of S (.add zs.val zone.val) _ ?_
  intro zw
  dsimp only [opRval]
  have hw : zw.val = zs.val + zone.val := zw.property
  refine exactL_inl_of S (.const 200) _ ?_
  intro zc
  dsimp only [opRval]
  have hc : zc.val = (200 : ℝ) := by simpa using zc.property
  refine exactL_inl_of S (.mul zc.val zw.val) _ ?_
  intro zv
  dsimp only [opRval]
  rw [zv.property, hc, hw, hs, hone, hga]
  rw [show (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩) = S.colTotal j from
    colPre_last_eq_colTotal S d hd j]
  have hg : d.g j = S.g j := hd.2.2.2.2.2.2.2.2.1 j
  rw [hg]
  ring

lemma zeroBlockM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (i : Fin S.q) :
    ((zeroBlockM d i).link (exactL S)).Ensures
      (fun v => v = 200 * (1 + d.F0 i)) := by
  unfold zeroBlockM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const 1) _ ?_
  intro zone
  dsimp only [opRval]
  have hone : zone.val = (1 : ℝ) := by simpa using zone.property
  refine exactL_inl_of S (.add zone.val (d.F0 i)) _ ?_
  intro zs
  dsimp only [opRval]
  have hs : zs.val = zone.val + d.F0 i := zs.property
  refine exactL_inl_of S (.const 200) _ ?_
  intro zc
  dsimp only [opRval]
  have hc : zc.val = (200 : ℝ) := by simpa using zc.property
  refine exactL_inl_of S (.mul zc.val zs.val) _ ?_
  intro zv
  dsimp only [opRval]
  rw [zv.property, hc, hs, hone]

lemma zeroColM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (j : Fin S.p) :
    ((zeroColM d j).link (exactL S)).Ensures
      (fun v => v = 200 * S.colTotal j) := by
  unfold zeroColM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const 200) _ ?_
  intro zc
  dsimp only [opRval]
  have hc : zc.val = (200 : ℝ) := by simpa using zc.property
  refine exactL_inl_of S (.mul zc.val (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) _ ?_
  intro zv
  dsimp only [opRval]
  rw [zv.property, hc, colPre_last_eq_colTotal S d hd j]

lemma zeroLeafM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (k : Fin (nLeaves S.p S.q)) :
    ((zeroLeafM d k).link (exactL S)).Ensures
      (fun v => v = S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ) k) := by
  induction k using Fin.addCases with
  | left l =>
    induction l using Fin.addCases with
    | left j =>
      unfold zeroLeafM
      simp only [Fin.addCases_left]
      refine (zeroPriceM_spec S d hd j).weaken ?_
      intro v hv
      rw [hv, leafWeight_zero_price S d hd j]
    | right i =>
      unfold zeroLeafM
      simp only [Fin.addCases_left, Fin.addCases_right]
      refine (zeroBlockM_spec S d hd i).weaken ?_
      intro v hv
      rw [hv, leafWeight_zero_block S d hd i]
  | right j =>
    unfold zeroLeafM
    simp only [Fin.addCases_right]
    refine (zeroColM_spec S d hd j).weaken ?_
    intro v hv
    rw [hv, leafWeight_zero_col S j]

lemma zeroPriceM_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (hCost fCost : ℕ) (j : Fin p) :
    (zeroPriceM d j).Within (lFee hCost fCost) 6 := by
  unfold zeroPriceM
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.abs (d.g j)) : LQ V N)) (lFee hCost fCost)).bind (m := 5) ?_
  intro ga
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.add ga (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) :
      LQ V N)) (lFee hCost fCost)).bind (m := 4) ?_
  intro zs
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.const 1) : LQ V N)) (lFee hCost fCost)).bind (m := 3) ?_
  intro zone
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.add zs zone) : LQ V N)) (lFee hCost fCost)).bind (m := 2) ?_
  intro zw
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.const 200) : LQ V N)) (lFee hCost fCost)).bind (m := 1) ?_
  intro zc
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.mul zc zw) : LQ V N)) (lFee hCost fCost)).bind (m := 0) ?_
  intro zv
  exact Method.within_pure _ _

lemma zeroBlockM_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (hCost fCost : ℕ) (i : Fin q) :
    (zeroBlockM d i).Within (lFee hCost fCost) 6 := by
  have h : (zeroBlockM d i).Within (lFee hCost fCost) 4 := by
    unfold zeroBlockM
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 1) : LQ V N)) (lFee hCost fCost)).bind (m := 3) ?_
    intro zone
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.add zone (d.F0 i)) : LQ V N)) (lFee hCost fCost)).bind (m := 2) ?_
    intro zs
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 200) : LQ V N)) (lFee hCost fCost)).bind (m := 1) ?_
    intro zc
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.mul zc zs) : LQ V N)) (lFee hCost fCost)).bind (m := 0) ?_
    intro zv
    exact Method.within_pure _ _
  exact h.mono (by omega)

lemma zeroColM_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (hCost fCost : ℕ) (j : Fin p) :
    (zeroColM d j).Within (lFee hCost fCost) 6 := by
  have h : (zeroColM d j).Within (lFee hCost fCost) 2 := by
    unfold zeroColM
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.const 200) : LQ V N)) (lFee hCost fCost)).bind (m := 1) ?_
    intro zc
    refine (Method.within_ask (R := LRet V N)
      (q := (Sum.inl (.mul zc (d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩)) :
        LQ V N)) (lFee hCost fCost)).bind (m := 0) ?_
    intro zv
    exact Method.within_pure _ _
  exact h.mono (by omega)

lemma zeroLeafM_within {V : Type} {N p q : ℕ} (d : SysData V N p q)
    (hCost fCost : ℕ) (k : Fin (nLeaves p q)) :
    (zeroLeafM d k).Within (lFee hCost fCost) 6 := by
  induction k using Fin.addCases with
  | left l =>
    induction l using Fin.addCases with
    | left j =>
      unfold zeroLeafM
      simp only [Fin.addCases_left]
      exact zeroPriceM_within d hCost fCost j
    | right i =>
      unfold zeroLeafM
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact zeroBlockM_within d hCost fCost i
  | right j =>
    unfold zeroLeafM
    simp only [Fin.addCases_right]
    exact zeroColM_within d hCost fCost j

lemma buildLeafLoop_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) :
    ∀ (k : ℕ) (acc : Fin (nLeaves S.p S.q) → ℝ), k ≤ nLeaves S.p S.q →
      ((buildLeafLoop d k acc).link (exactL S)).Ensures
        (fun acc' =>
          (∀ idx : Fin (nLeaves S.p S.q), idx.val < k →
            acc' idx = S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ) idx) ∧
          (∀ idx : Fin (nLeaves S.p S.q), k ≤ idx.val → acc' idx = acc idx)) := by
  intro k
  induction k with
  | zero =>
    intro acc _
    simp only [buildLeafLoop, Method.link, Method.ensures_pure]
    constructor
    · intro idx hlt; omega
    · intro idx _; rfl
  | succ k ih =>
    intro acc hk
    have hkn : k < nLeaves S.p S.q := by omega
    simp only [buildLeafLoop]
    rw [dif_pos hkn]
    simp only [Method.link_bind, Method.ensures_bind]
    refine (zeroLeafM_spec S d hd ⟨k, hkn⟩).weaken ?_
    intro val hval
    refine (ih (Function.update acc ⟨k, hkn⟩ val) (by omega)).weaken ?_
    intro hres hprop
    constructor
    · intro idx hidx
      rcases Nat.lt_or_ge idx.val k with hlt | hge
      · exact hprop.1 idx hlt
      · have hidxeq : idx.val = k := by omega
        have hidxFin : idx = ⟨k, hkn⟩ := Fin.ext hidxeq
        subst idx
        rw [hprop.2 ⟨k, hkn⟩ le_rfl]
        simp
        exact hval
    · intro idx hge
      have hgek : k ≤ idx.val := by omega
      rw [hprop.2 idx hgek]
      have hne : idx ≠ (⟨k, hkn⟩ : Fin (nLeaves S.p S.q)) := by
        intro heq
        have hval' := congrArg Fin.val heq
        simp only [Fin.val_mk] at hval'
        omega
      rw [Function.update_of_ne hne]

lemma buildLeafLoop_within {V : Type} [Inhabited V] {N p q : ℕ}
    (d : SysData V N p q) (hCost fCost : ℕ) :
    ∀ (k : ℕ) (acc : Fin (nLeaves p q) → V),
      (buildLeafLoop d k acc).Within (lFee hCost fCost) (6 * k) := by
  intro k
  induction k with
  | zero =>
    intro acc
    exact Method.within_pure acc _
  | succ k ih =>
    intro acc
    simp only [buildLeafLoop]
    split_ifs with hkn
    · refine ((zeroLeafM_within d hCost fCost ⟨k, hkn⟩).bind (m := 6 * k) ?_).mono ?_
      · intro val
        exact ih (Function.update acc ⟨k, hkn⟩ val)
      · omega
    · exact (Method.within_pure acc _).mono (Nat.zero_le _)

lemma sumTree_load_ensures (n : ℕ) (w : Fin n → ℝ) (a : SumTreeState ℝ n) :
    ((sumTree ℝ n).update (.load w) a).Ensures (fun res => res.2.weights = w) := by
  simp only [sumTree, Method.ensures_bind, Method.ensures_pure]
  apply Method.any_reply
  intro tree1
  apply Method.any_reply
  intro tree2
  trivial

lemma sumTree_load_weights (S : SaddleSystem) (n : ℕ) (w : Fin n → ℝ)
    (a : SumTreeState ℝ n) :
    ((sdLift (N := S.N) ((sumTree ℝ n).update (.load w) a)).link (exactL S)).Ensures
      (fun res => res.2.weights = w) := by
  rw [sdLift_link_ensures]
  exact (sumTree_load_ensures n w a).link (fun q => (exactL S) (Sum.inl q))

lemma sumTree_load_tree (S : SaddleSystem) (n : ℕ) (w : Fin n → ℝ)
    (a : SumTreeState ℝ n) :
    ((sdLift (N := S.N) ((sumTree ℝ n).update (.load w) a)).link (exactL S)).Ensures
      (fun res => res.2.weights = w ∧ STTreeInv n w res.2.tree) := by
  rw [sdLift_link_ensures]
  let p : Method (OpRet ℝ) (SResp ℝ n × SumTreeState ℝ n) :=
    (sumTree ℝ n).update (.load w) a
  let g : Method.Reduction (fun q : OpQ ℝ => OpR q) (LR S) :=
    fun q => Method.ask (R := LR S) (.inl q)
  have heq : p.link (fun q => exactL S (Sum.inl q)) = (p.link exact).link g :=
    (Method.link_link p exact g).symm
  change (p.link (fun q => exactL S (Sum.inl q))).Ensures _
  rw [heq]
  refine Method.Ensures.link ?_ g
  dsimp only [p]
  simp only [sumTree]
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_buildLeaves n w (fun _ _ => (default : ℝ)) (STLeafStart n)).weaken ?_
  intro tree1 htree1
  rw [htree1]
  rw [Method.link_bind, Method.ensures_bind]
  refine (link_buildAbove n
    (modelBuildLeaves n w (fun _ _ => (default : ℝ)) (STLeafStart n))
    (STLevels n - 1)).weaken ?_
  intro tree2 htree2
  rw [link_pure_ensures]
  exact ⟨rfl, by rw [htree2]; exact modelBuildTree_inv n w (fun _ _ => (default : ℝ))⟩

/-- **Build**: represents the zero iterate. -/
theorem buildM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) :
    ((buildM d).link (exactL S)).Ensures (fun st => RepSt S d st (0, 0)) := by
  unfold buildM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (buildLeafLoop_spec S d hd (nLeaves S.p S.q) (fun _ => (0 : ℝ)) le_rfl).weaken ?_
  intro w hw
  have hwEq : w = S.leafWeight (0 : Fin S.N → ℝ) (0 : Fin S.p → ℝ) := by
    funext idx
    exact hw.1 idx idx.isLt
  refine (sumTree_load_tree S (nLeaves S.p S.q) w
    (sumTree ℝ (nLeaves S.p S.q)).initial).weaken ?_
  intro res hres
  change RepSt S d
    { r := fun _ => (0 : ℝ), v := fun _ => (0 : ℝ), MTr := fun _ => (0 : ℝ),
      colB := fun j => d.colPre j ⟨d.colLen j, Nat.lt_succ_self _⟩,
      norm := (0 : ℝ), tree := res.2 } (0, 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext c; rfl
  · funext j; rfl
  · funext j
    unfold SaddleSystem.MT
    simp
  · funext j
    dsimp only
    rw [colPre_last_eq_colTotal S d hd j]
    unfold SaddleSystem.colTotal
    apply Finset.sum_congr rfl
    intro i _
    rw [bCoef_zero_eq_one S d hd i, mul_one]
  · simp
  · refine ⟨?_, ?_⟩
    · rw [hres.1, hwEq]
    · rw [hres.1]
      simpa [hwEq] using hres.2

/-- **Build cost**: linear in the data size. -/
theorem buildM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (hCost fCost : ℕ) :
    (buildM d).Within (lFee hCost fCost)
      (50 * (N + p + q + 1) + ∑ j, d.colLen j + ∑ c, d.rowLen c) := by
  have hmain : (buildM d).Within (lFee hCost fCost)
      (6 * nLeaves p q + (4 * nLeaves p q + 4)) := by
    unfold buildM
    dsimp only
    refine (buildLeafLoop_within d hCost fCost (nLeaves p q) (fun _ => default)).bind
      (m := 4 * nLeaves p q + 4) ?_
    intro w
    have hst := sumTree_within V (nLeaves p q) hCost (.load w)
      (sumTree V (nLeaves p q)).initial
    have hupd : (sdLift (N := N)
        ((sumTree V (nLeaves p q)).update (.load w)
          (sumTree V (nLeaves p q)).initial)).Within (lFee hCost fCost)
          (4 * nLeaves p q + 4) := by
      have h' := sdLift_within (N := N) hCost fCost
        ((sumTree V (nLeaves p q)).update (.load w)
          (sumTree V (nLeaves p q)).initial) hst
      simpa [samplerFee] using h'
    refine hupd.bind (m := 0) ?_
    intro res
    exact Method.within_pure _ _
  refine hmain.mono ?_
  unfold nLeaves
  omega


/-- **Stop test.** -/
theorem stopM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S) (Bcut : ℝ)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) :
    ((stopM d Bcut st).link (exactL S)).Ensures
      (fun b => b = decide (Bcut ≤ (∑ c, |s.1 c|) + ∑ j, |s.2 j|)) := by
  unfold stopM
  refine exactL_inl_ask_of S (.le Bcut st.norm) _ ?_
  intro z
  dsimp only [opRval]
  rw [z.property]
  have hnorm : st.norm = ((∑ c, |s.1 c|) + ∑ j, |s.2 j|) := h.2.2.2.2.1
  rw [hnorm]

theorem stopM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q) (Bcut : V)
    (st : SolverSt V N p q) (hCost fCost : ℕ) :
    (stopM d Bcut st).Within (lFee hCost fCost) 4 := by
  unfold stopM
  refine (Method.within_ask (R := LRet V N)
    (q := (Sum.inl (.le Bcut st.norm) : LQ V N)) (lFee hCost fCost)).mono ?_
  simp [lFee, opFee]

/-- **Read.** -/
theorem readM_spec (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    (st : SolverSt ℝ S.N S.p S.q) (s : Iter S) (h : RepSt S d st s) :
    ((readM d st).link (exactL S)).Ensures (fun x => x = s) := by
  unfold readM
  change (st.r, st.v) = s
  rw [h.1, h.2.1]

theorem readM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : SysData V N p q)
    (st : SolverSt V N p q) (hCost fCost : ℕ) :
    (readM d st).Within (lFee hCost fCost) 1 := by
  unfold readM
  exact Method.within_pure _ _

end BlockFlow.Impl
