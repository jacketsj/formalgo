import BlockFlow.Spec.Sampler

/-!
# L1 provider: the sum-tree sampler (task L1s, PLAN §3B, D12)

**You write** `SumTreeState` and `sumTree` (replace the placeholders): a binary sum tree over
`n` leaves, generic over the opaque scalar type `V`. `V` has no arithmetic: every scalar
operation must be an `ask` of an `OpQ V` question (`const`, `add`, `sub`, `le`, …). Between two
asks do only O(1) bookkeeping (reading/writing a stored entry, branching on a reply,
building a tuple); no recursion over all leaves except in `load`.

Suggested representation: `levels : ℕ` with `2^levels ≥ n`, node values `Fin (2^(levels+1)) → V`
(heap layout, leaves at offset `2^levels`), plus the abstract weights for the proof (a ghost
field is fine: it is never read to compute a reply). `set i x`: write the leaf, walk to the
root recomputing each parent with one `add` (or: one `sub` + one `add` per level using the old
leaf). `draw u`: at each level compare `u` with the left child's sum (`le`), go right after one
`sub`. `total`: the root. `load`: build bottom-up.

Frozen statements below; the two definitions are yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec
open Engine.Method

/-- Scalar operation helpers over the opaque reply interface. -/
def askAdd {V : Type} (a b : V) : Method (OpRet V) V := Method.ask (OpQ.add a b)
def askSub {V : Type} (a b : V) : Method (OpRet V) V := Method.ask (OpQ.sub a b)
def askLe {V : Type} (a b : V) : Method (OpRet V) Bool := Method.ask (OpQ.le a b)
def askConst {V : Type} (c : ℚ) : Method (OpRet V) V := Method.ask (OpQ.const c)

/-- Number of levels of the tree (root at depth `0`, leaves at depth `STLevels n`). -/
def STLevels (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Number of leaves of the complete tree. -/
def STLeafStart (n : ℕ) : ℕ := 2 ^ STLevels n

/-- Overwrite one node `(d, j)` of a level/position indexed tree. -/
def stUpdateNode {V : Type} (tree : ℕ → ℕ → V) (d j : ℕ) (v : V) : ℕ → ℕ → V :=
  fun d' j' => if d' = d ∧ j' = j then v else tree d' j'

/-- Private state of the sum tree: node values by `(depth, position)` plus the abstract
weights (ghost: only used in the correctness proof, never to compute a reply). -/
structure SumTreeData (V : Type) (n : ℕ) where
  tree : ℕ → ℕ → V
  weights : Fin n → V

/-- Private state of the sum tree (yours). -/
abbrev SumTreeState (V : Type) (n : ℕ) : Type := SumTreeData V n

/-- Rebuild the ancestors of a node at depth `d`, position `j`, up to the root. -/
def stRebuild {V : Type} (tree : ℕ → ℕ → V) : ℕ → ℕ →
    Method (OpRet V) (ℕ → ℕ → V)
  | 0, j => do
      let s ← askAdd (tree 1 (2 * j)) (tree 1 (2 * j + 1))
      pure (stUpdateNode tree 0 j s)
  | d + 1, j => do
      let s ← askAdd (tree (d + 2) (2 * j)) (tree (d + 2) (2 * j + 1))
      let tree' := stUpdateNode tree (d + 1) j s
      stRebuild tree' d (j / 2)

/-- Descend from the root to a leaf, maintaining the residual threshold. -/
def stDescend {V : Type} (tree : ℕ → ℕ → V) (L : ℕ) :
    ℕ → ℕ → V → Method (OpRet V) (ℕ × V)
  | 0, pos, u => pure (pos, u)
  | k + 1, pos, u => do
      let left := tree (L - k) (2 * pos)
      let b ← askLe u left
      if b then
        stDescend tree L k (2 * pos) u
      else do
        let u' ← askSub u left
        stDescend tree L k (2 * pos + 1) u'

/-- Fill all leaves `0 .. leafStart-1`; leaves beyond `n` get an exact zero. -/
def stBuildLeaves {V : Type} [Inhabited V] (n : ℕ) (w : Fin n → V) :
    (ℕ → ℕ → V) → ℕ → Method (OpRet V) (ℕ → ℕ → V)
  | tree, 0 => pure tree
  | tree, j + 1 => do
      let tree' ← if h : j < n then
          pure (stUpdateNode tree (STLevels n) j (w ⟨j, h⟩))
        else do
          let z ← askConst 0
          pure (stUpdateNode tree (STLevels n) j z)
      stBuildLeaves n w tree' j

/-- Build all nodes at depth `d`, positions `0 .. m-1`, from their children. -/
def stBuildLevel {V : Type} (tree : ℕ → ℕ → V) (d : ℕ) :
    ℕ → Method (OpRet V) (ℕ → ℕ → V)
  | 0 => pure tree
  | m + 1 => do
      let s ← askAdd (tree (d + 1) (2 * m)) (tree (d + 1) (2 * m + 1))
      let tree' := stUpdateNode tree d m s
      stBuildLevel tree' d m

/-- Build internal levels `d, d-1, ..., 0` (bottom-up). -/
def stBuildAbove {V : Type} (tree : ℕ → ℕ → V) :
    ℕ → Method (OpRet V) (ℕ → ℕ → V)
  | 0 => stBuildLevel tree 0 1
  | d + 1 => do
      let tree' ← stBuildLevel tree (d + 1) (2 ^ (d + 1))
      stBuildAbove tree' d

/-- The sum-tree object. -/
def sumTree (V : Type) [Inhabited V] (n : ℕ) : Object (OpRet V) (SReq V n) (SResp V n)
    (SumTreeState V n) :=
  ⟨{ tree := fun _ _ => default, weights := fun _ => default }, fun q a =>
    match q with
    | .load w => do
        let tree0 := fun _ _ => default
        let tree1 ← stBuildLeaves n w tree0 (STLeafStart n)
        let tree2 ← stBuildAbove tree1 (STLevels n - 1)
        pure (SResp.ack, { tree := tree2, weights := w })
    | .set i x => do
        let tree1 := stUpdateNode a.tree (STLevels n) i.val x
        let tree2 ← stRebuild tree1 (STLevels n - 1) (i.val / 2)
        pure (SResp.ack, { tree := tree2, weights := Function.update a.weights i x })
    | .draw u => do
        let res ← stDescend a.tree (STLevels n) (STLevels n) 0 u
        let pos := res.1
        let u' := res.2
        let leafVal := a.tree (STLevels n) pos
        let z ← askConst 0
        let bLow ← askLe u' z
        if bLow then
          pure (SResp.pick none, a)
        else do
          let bHigh ← askLe u' leafVal
          if bHigh then
            if h : pos < n then
              pure (SResp.pick (some ⟨pos, h⟩), a)
            else pure (SResp.pick none, a)
          else pure (SResp.pick none, a)
    | .total => pure (SResp.value (a.tree 0 0), a)⟩

/-! ### Cost proofs -/

lemma within_askAdd {V : Type} (hCost : ℕ) (a b : V) :
    (askAdd a b).Within (opFee hCost) 1 := by
  unfold askAdd
  exact within_ask (R := OpRet V) (OpQ.add a b) (opFee hCost)

lemma within_askSub {V : Type} (hCost : ℕ) (a b : V) :
    (askSub a b).Within (opFee hCost) 1 := by
  unfold askSub
  exact within_ask (R := OpRet V) (OpQ.sub a b) (opFee hCost)

lemma within_askLe {V : Type} (hCost : ℕ) (a b : V) :
    (askLe a b).Within (opFee hCost) 1 := by
  unfold askLe
  exact within_ask (R := OpRet V) (OpQ.le a b) (opFee hCost)

lemma within_askConst {V : Type} (hCost : ℕ) (c : ℚ) :
    (askConst (V := V) c).Within (opFee hCost) 1 := by
  unfold askConst
  exact within_ask (R := OpRet V) (OpQ.const c) (opFee hCost)

lemma stRebuild_within {V : Type} (tree : ℕ → ℕ → V) (hCost : ℕ) (d j : ℕ) :
    (stRebuild tree d j).Within (opFee hCost) (d + 1) := by
  induction d generalizing tree j with
  | zero =>
    simp only [stRebuild]
    have hb := (within_askAdd hCost (tree 1 (2 * j)) (tree 1 (2 * j + 1))).bind
      (m := 0) (fun s => within_pure (n := 0) (stUpdateNode tree 0 j s) (opFee hCost))
    simpa using hb
  | succ d ih =>
    simp only [stRebuild]
    have hb := (within_askAdd hCost (tree (d + 2) (2 * j)) (tree (d + 2) (2 * j + 1))).bind
      (m := d + 1) (fun s => ih (stUpdateNode tree (d + 1) j s) (j / 2))
    exact hb.mono (by omega)

lemma stBuildLevel_within {V : Type} (tree : ℕ → ℕ → V) (hCost : ℕ) (d m : ℕ) :
    (stBuildLevel tree d m).Within (opFee hCost) m := by
  induction m generalizing tree with
  | zero => exact within_pure _ _
  | succ m ih =>
    simp only [stBuildLevel]
    have hb := (within_askAdd hCost (tree (d + 1) (2 * m)) (tree (d + 1) (2 * m + 1))).bind
      (m := m) (fun s => ih (stUpdateNode tree d m s))
    exact hb.mono (by omega)

lemma stBuildAbove_within {V : Type} (tree : ℕ → ℕ → V) (hCost : ℕ) (d : ℕ) :
    (stBuildAbove tree d).Within (opFee hCost) (2 ^ (d + 1) - 1) := by
  induction d generalizing tree with
  | zero =>
    simp only [stBuildAbove]
    simpa using (stBuildLevel_within tree hCost 0 1)
  | succ d ih =>
    simp only [stBuildAbove]
    have hb := (stBuildLevel_within tree hCost (d + 1) (2 ^ (d + 1))).bind
      (m := 2 ^ (d + 1) - 1) (fun tree' => ih tree')
    refine hb.mono ?_
    have hp : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, mul_comm]
    have hpos : 0 < 2 ^ (d + 1) := Nat.pow_pos (by norm_num)
    omega

lemma stBuildLeaves_within {V : Type} [Inhabited V] (n : ℕ) (w : Fin n → V)
    (hCost : ℕ) (tree : ℕ → ℕ → V) (m : ℕ) :
    (stBuildLeaves n w tree m).Within (opFee hCost) m := by
  induction m generalizing tree with
  | zero => exact within_pure _ _
  | succ m ih =>
    simp only [stBuildLeaves]
    split_ifs with h
    · have hb := (within_pure (n := 0) (stUpdateNode tree (STLevels n) m (w ⟨m, h⟩)) (opFee hCost)).bind
        (m := m) (fun tree' => ih tree')
      exact hb.mono (by omega)
    · have hinner : ∀ z : V,
          (do
            let tree' ← pure (stUpdateNode tree (STLevels n) m z)
            stBuildLeaves n w tree' m).Within (opFee hCost) m := by
        intro z
        have hb := (within_pure (n := 0) (stUpdateNode tree (STLevels n) m z) (opFee hCost)).bind
          (m := m) (fun tree' => ih tree')
        exact hb.mono (by omega)
      have hb := (within_askConst (V := V) hCost 0).bind (m := m) hinner
      exact hb.mono (by omega)

lemma stDescend_within {V : Type} (tree : ℕ → ℕ → V) (L : ℕ) (hCost : ℕ)
    (k pos : ℕ) (u : V) :
    (stDescend tree L k pos u).Within (opFee hCost) (2 * k) := by
  induction k generalizing pos u with
  | zero => exact within_pure _ _
  | succ k ih =>
    simp only [stDescend]
    have htrue : (stDescend tree L k (2 * pos) u).Within (opFee hCost) (2 * k + 1) :=
      (ih (2 * pos) u).mono (by omega)
    have hfalse : (do
        let u' ← askSub u (tree (L - k) (2 * pos))
        stDescend tree L k (2 * pos + 1) u').Within (opFee hCost) (2 * k + 1) := by
      have hsub := (within_askSub hCost u (tree (L - k) (2 * pos))).bind
        (m := 2 * k) (fun u' => ih (2 * pos + 1) u')
      exact hsub.mono (by omega)
    have hcont : ∀ b : Bool,
        (if b then stDescend tree L k (2 * pos) u
          else do
            let u' ← askSub u (tree (L - k) (2 * pos))
            stDescend tree L k (2 * pos + 1) u').Within (opFee hCost) (2 * k + 1) := by
      intro b
      cases b
      · simp only [Bool.false_eq_true, if_false]
        exact hfalse
      · simp only [if_true]
        exact htrue
    have hb := (within_askLe hCost u (tree (L - k) (2 * pos))).bind
      (m := 2 * k + 1) hcont
    exact hb.mono (by omega)

lemma STLeafStart_le (n : ℕ) : STLeafStart n ≤ 2 * n + 2 := by
  unfold STLeafStart STLevels
  by_cases hn : n = 0
  · subst n; simp
  · have h := Nat.pow_log_le_self 2 hn
    rw [pow_succ]
    omega

lemma stLoad_bound (n : ℕ) : 2 * STLeafStart n - 1 ≤ 4 * n + 4 := by
  have := STLeafStart_le n
  omega

lemma stAboveLevel_eq (n : ℕ) :
    2 ^ ((STLevels n - 1) + 1) - 1 = STLeafStart n - 1 := by
  unfold STLeafStart
  congr 1

/-- **Cost**: scalar operations per request, for every scalar type and every reachable or
unreachable private state. -/
theorem sumTree_within (V : Type) [Inhabited V] (n : ℕ) (hCost : ℕ) (q : SReq V n)
    (a : SumTreeState V n) :
    ((sumTree V n).update q a).Within (opFee hCost) (samplerFee n q) := by
  cases q with
  | load w =>
    simp only [sumTree, samplerFee]
    have hcont : ∀ tree1 : ℕ → ℕ → V,
        (do
          let tree2 ← stBuildAbove tree1 (STLevels n - 1)
          pure ((SResp.ack, { tree := tree2, weights := w }) :
            SResp V n × SumTreeState V n)).Within (opFee hCost) (STLeafStart n - 1) := by
      intro tree1
      have hb := (stBuildAbove_within tree1 hCost (STLevels n - 1)).bind
        (m := 0) (fun tree2 => within_pure (n := 0)
          ((SResp.ack, { tree := tree2, weights := w }) : SResp V n × SumTreeState V n)
          (opFee hCost))
      rw [stAboveLevel_eq n] at hb
      simpa using hb
    have hb := (stBuildLeaves_within n w hCost (fun _ _ => (default : V)) (STLeafStart n)).bind
      (m := STLeafStart n - 1) hcont
    exact hb.mono (by have := stLoad_bound n; omega)
  | set i x =>
    simp only [sumTree, samplerFee]
    have hb := (stRebuild_within (stUpdateNode a.tree (STLevels n) i.val x) hCost
      (STLevels n - 1) (i.val / 2)).bind
      (m := 0) (fun tree2 => within_pure (n := 0)
        ((SResp.ack, { tree := tree2, weights := Function.update a.weights i x }) :
          SResp V n × SumTreeState V n) (opFee hCost))
    refine hb.mono ?_
    simp only [STLevels]
    omega
  | draw u =>
    simp only [sumTree, samplerFee]
    have hcont : ∀ r : ℕ × V, (let pos := r.1; let u' := r.2;
        ((do
          let leafVal := a.tree (STLevels n) pos
          let z ← askConst 0
          let bLow ← askLe u' z
          if bLow then
            pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)
          else do
            let bHigh ← askLe u' leafVal
            if bHigh then
              if h : pos < n then
                pure ((SResp.pick (some ⟨pos, h⟩), a) : SResp V n × SumTreeState V n)
              else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)
            else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)) :
          Method (OpRet V) (SResp V n × SumTreeState V n))).Within (opFee hCost) 3 := by
      rintro ⟨pos, u'⟩
      have hcontHigh : ∀ bHigh : Bool,
          ((if bHigh then
                (if h : pos < n then
                  pure ((SResp.pick (some ⟨pos, h⟩), a) : SResp V n × SumTreeState V n)
                else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n))
              else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)) :
            Method (OpRet V) (SResp V n × SumTreeState V n)).Within (opFee hCost) 0 := by
        intro bHigh
        cases bHigh
        · simp only [Bool.false_eq_true, if_false]
          exact within_pure (n := 0) _ _
        · simp only [if_true]
          split_ifs with hp
          · exact within_pure (n := 0) _ _
          · exact within_pure (n := 0) _ _
      have hcontLow : ∀ bLow : Bool,
          ((if bLow then
                pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)
              else do
                let bHigh ← askLe u' (a.tree (STLevels n) pos)
                if bHigh then
                  (if h : pos < n then
                    pure ((SResp.pick (some ⟨pos, h⟩), a) : SResp V n × SumTreeState V n)
                  else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n))
                else pure ((SResp.pick none, a) : SResp V n × SumTreeState V n)) :
            Method (OpRet V) (SResp V n × SumTreeState V n)).Within (opFee hCost) 1 := by
        intro bLow
        cases bLow
        · simp only [Bool.false_eq_true, if_false]
          have hb2 := (within_askLe hCost u' (a.tree (STLevels n) pos)).bind
            (m := 0) hcontHigh
          simpa using hb2
        · simp only [if_true]
          exact (within_pure (n := 0)
            ((SResp.pick none, a) : SResp V n × SumTreeState V n) (opFee hCost)).mono (Nat.zero_le 1)
      have hb1 := (within_askConst (V := V) hCost 0).bind (m := 2) (fun z =>
        (within_askLe hCost u' z).bind (m := 1) (fun bLow => hcontLow bLow))
      simpa using hb1
    have hb := (stDescend_within a.tree (STLevels n) hCost (STLevels n) 0 u).bind
      (m := 3) hcont
    refine hb.mono ?_
    simp only [STLevels]
    omega
  | total =>
    simp only [sumTree, samplerFee]
    exact (within_pure (n := 0) _ _).mono (Nat.zero_le _)

/-! ### Semantic model at `ℝ` -/

def STLeafVal (n : ℕ) (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then w ⟨j, h⟩ else 0

def STPrefix (n : ℕ) (w : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range m, STLeafVal n w t

def STNodeSum (n : ℕ) (w : Fin n → ℝ) (d j : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (2 ^ (STLevels n - d)),
    STLeafVal n w (j * 2 ^ (STLevels n - d) + t)

def STTreeInv (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ) : Prop :=
  ∀ d ≤ STLevels n, ∀ j < 2 ^ d, tree d j = STNodeSum n w d j

noncomputable def modelBuildLevel (tree : ℕ → ℕ → ℝ) (d : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0 => tree
  | m + 1 =>
      modelBuildLevel
        (stUpdateNode tree d m (tree (d + 1) (2 * m) + tree (d + 1) (2 * m + 1))) d m

noncomputable def modelBuildAbove (tree : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => modelBuildLevel tree 0 1
  | d + 1 => modelBuildAbove (modelBuildLevel tree (d + 1) (2 ^ (d + 1))) d

noncomputable def modelBuildLeaves (n : ℕ) (w : Fin n → ℝ) :
    (ℕ → ℕ → ℝ) → ℕ → ℕ → ℕ → ℝ
  | tree, 0 => tree
  | tree, j + 1 =>
      let v := if h : j < n then w ⟨j, h⟩ else 0
      modelBuildLeaves n w (stUpdateNode tree (STLevels n) j v) j

noncomputable def modelRebuild (tree : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, j =>
      stUpdateNode tree 0 j (tree 1 (2 * j) + tree 1 (2 * j + 1))
  | d + 1, j =>
      let tree' := stUpdateNode tree (d + 1) j
        (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1))
      modelRebuild tree' d (j / 2)

noncomputable def modelDescend (tree : ℕ → ℕ → ℝ) (L : ℕ) :
    ℕ → ℕ → ℝ → ℕ × ℝ
  | 0, pos, u => (pos, u)
  | k + 1, pos, u =>
      let left := tree (L - k) (2 * pos)
      if u ≤ left then modelDescend tree L k (2 * pos) u
      else modelDescend tree L k (2 * pos + 1) (u - left)

lemma link_askAdd_ensures_iff (a b : ℝ) (P : ℝ → Prop) :
    ((askAdd a b).link exact).Ensures P ↔ P (a + b) := by
  unfold askAdd
  change ((Method.ask (OpQ.add a b) : Method (OpRet ℝ) ℝ).link exact).Ensures P ↔ P (a + b)
  rw [Method.link_ask]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  constructor
  · intro h
    exact h ⟨a + b, rfl⟩
  · intro h z
    rw [z.property]
    exact h

lemma link_askSub_ensures_iff (a b : ℝ) (P : ℝ → Prop) :
    ((askSub a b).link exact).Ensures P ↔ P (a - b) := by
  unfold askSub
  change ((Method.ask (OpQ.sub a b) : Method (OpRet ℝ) ℝ).link exact).Ensures P ↔ P (a - b)
  rw [Method.link_ask]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  constructor
  · intro h
    exact h ⟨a - b, rfl⟩
  · intro h z
    rw [z.property]
    exact h

lemma link_askLe_ensures_iff (a b : ℝ) (P : Bool → Prop) :
    ((askLe a b).link exact).Ensures P ↔ P (decide (a ≤ b)) := by
  unfold askLe
  change ((Method.ask (OpQ.le a b) : Method (OpRet ℝ) Bool).link exact).Ensures P ↔
    P (decide (a ≤ b))
  rw [Method.link_ask]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  constructor
  · intro h
    exact h ⟨decide (a ≤ b), rfl⟩
  · intro h z
    rw [z.property]
    exact h

lemma link_askConst_ensures_iff (c : ℚ) (P : ℝ → Prop) :
    ((askConst (V := ℝ) c).link exact).Ensures P ↔ P (c : ℝ) := by
  unfold askConst
  change ((Method.ask (OpQ.const c) : Method (OpRet ℝ) ℝ).link exact).Ensures P ↔ P (c : ℝ)
  rw [Method.link_ask]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  constructor
  · intro h
    exact h ⟨(c : ℝ), rfl⟩
  · intro h z
    rw [z.property]
    exact h

lemma link_pure_ensures {Q J A : Type} {Rf : Q → Type} {Tf : J → Type}
    (impl : Method.Reduction Rf Tf) (a : A) (P : A → Prop) :
    (((pure a : Method Rf A).link impl).Ensures P) ↔ P a := Iff.rfl

lemma link_buildLevel (n : ℕ) (tree : ℕ → ℕ → ℝ) (d m : ℕ) :
    ((stBuildLevel tree d m).link exact).Ensures
      (fun tree' => tree' = modelBuildLevel tree d m) := by
  induction m generalizing tree with
  | zero =>
    simp only [stBuildLevel, modelBuildLevel]
    change tree = tree
    rfl
  | succ m ih =>
    simp only [stBuildLevel, modelBuildLevel]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_askAdd_ensures_iff (tree (d + 1) (2 * m))
      (tree (d + 1) (2 * m + 1)) _).mpr ?_
    simpa using ih (stUpdateNode tree d m
      (tree (d + 1) (2 * m) + tree (d + 1) (2 * m + 1)))

lemma link_buildAbove (n : ℕ) (tree : ℕ → ℕ → ℝ) (d : ℕ) :
    ((stBuildAbove tree d).link exact).Ensures
      (fun tree' => tree' = modelBuildAbove tree d) := by
  induction d generalizing tree with
  | zero =>
    simp only [stBuildAbove, modelBuildAbove]
    exact link_buildLevel n tree 0 1
  | succ d ih =>
    simp only [stBuildAbove, modelBuildAbove]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_buildLevel n tree (d + 1) (2 ^ (d + 1))).weaken ?_
    intro tree' hEq
    rw [hEq]
    exact ih (modelBuildLevel tree (d + 1) (2 ^ (d + 1)))

lemma link_buildLeaves (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ) (m : ℕ) :
    ((stBuildLeaves n w tree m).link exact).Ensures
      (fun tree' => tree' = modelBuildLeaves n w tree m) := by
  induction m generalizing tree with
  | zero =>
    simp only [stBuildLeaves, modelBuildLeaves]
    change tree = tree
    rfl
  | succ m ih =>
    simp only [stBuildLeaves, modelBuildLeaves]
    by_cases h : m < n
    · simp only [h, dif_pos]
      rw [Method.link_bind, Method.ensures_bind, link_pure_ensures]
      exact ih (stUpdateNode tree (STLevels n) m (w ⟨m, h⟩))
    · simp only [h, dif_neg, not_false_eq_true]
      rw [Method.link_bind, Method.ensures_bind]
      refine (link_askConst_ensures_iff 0 _).mpr ?_
      rw [Method.link_bind, Method.ensures_bind, link_pure_ensures]
      simpa using ih (stUpdateNode tree (STLevels n) m (0 : ℝ))

lemma link_rebuild (n : ℕ) (tree : ℕ → ℕ → ℝ) (d j : ℕ) :
    ((stRebuild tree d j).link exact).Ensures
      (fun tree' => tree' = modelRebuild tree d j) := by
  induction d generalizing tree j with
  | zero =>
    simp only [stRebuild, modelRebuild]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_askAdd_ensures_iff (tree 1 (2 * j)) (tree 1 (2 * j + 1)) _).mpr ?_
    change stUpdateNode tree 0 j (tree 1 (2 * j) + tree 1 (2 * j + 1)) = modelRebuild tree 0 j
    rfl
  | succ d ih =>
    simp only [stRebuild, modelRebuild]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_askAdd_ensures_iff (tree (d + 2) (2 * j))
      (tree (d + 2) (2 * j + 1)) _).mpr ?_
    simpa using ih (stUpdateNode tree (d + 1) j
      (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1))) (j / 2)

lemma link_descend (tree : ℕ → ℕ → ℝ) (L : ℕ) (k pos : ℕ) (u : ℝ) :
    ((stDescend tree L k pos u).link exact).Ensures
      (fun r => r = modelDescend tree L k pos u) := by
  induction k generalizing pos u with
  | zero =>
    simp only [stDescend, modelDescend]
    change (pos, u) = (pos, u)
    rfl
  | succ k ih =>
    simp only [stDescend, modelDescend]
    rw [Method.link_bind, Method.ensures_bind]
    refine (link_askLe_ensures_iff u (tree (L - k) (2 * pos)) _).mpr ?_
    by_cases hle : u ≤ tree (L - k) (2 * pos)
    · have hdec : decide (u ≤ tree (L - k) (2 * pos)) = true := decide_eq_true hle
      simp [hdec, hle, Method.link_bind, Method.ensures_bind]
      simpa using ih (2 * pos) u
    · have hdec : decide (u ≤ tree (L - k) (2 * pos)) = false := decide_eq_false hle
      simp [hdec, hle, Method.link_bind, Method.ensures_bind]
      refine (link_askSub_ensures_iff u (tree (L - k) (2 * pos)) _).mpr ?_
      simpa using ih (2 * pos + 1) (u - tree (L - k) (2 * pos))

/-! ### Tree invariant and semantic lemmas -/

lemma STLeafVal_lt {n : ℕ} {w : Fin n → ℝ} {j : ℕ} (h : j < n) :
    STLeafVal n w j = w ⟨j, h⟩ := by
  simp [STLeafVal, h]

lemma STLeafVal_ge {n : ℕ} {w : Fin n → ℝ} {j : ℕ} (h : ¬ j < n) :
    STLeafVal n w j = 0 := by
  simp [STLeafVal, h]

lemma STPrefix_zero (n : ℕ) (w : Fin n → ℝ) : STPrefix n w 0 = 0 := by
  simp [STPrefix]

lemma STPrefix_succ (n : ℕ) (w : Fin n → ℝ) (m : ℕ) :
    STPrefix n w (m + 1) = STPrefix n w m + STLeafVal n w m := by
  simp [STPrefix, Finset.sum_range_succ]

lemma STPrefix_add (n : ℕ) (w : Fin n → ℝ) (m r : ℕ) :
    STPrefix n w (m + r) =
      STPrefix n w m + ∑ t ∈ Finset.range r, STLeafVal n w (m + t) := by
  unfold STPrefix
  exact Finset.sum_range_add (fun t => STLeafVal n w t) m r

lemma STPrefix_eq_prefixSum (n : ℕ) (w : Fin n → ℝ) (m : ℕ) :
    STPrefix n w m = prefixSum w m := by
  unfold STPrefix prefixSum
  have hfilt : (∑ t ∈ Finset.range m, STLeafVal n w t) =
      ∑ t ∈ (Finset.range m).filter (fun t => t < n), STLeafVal n w t := by
    rw [Finset.sum_filter_of_ne]
    intro x hx hne
    by_contra hxn
    exact hne (by simp [STLeafVal, hxn])
  rw [hfilt]
  refine Finset.sum_bij
    (fun (t : ℕ) (ht : t ∈ (Finset.range m).filter (fun t => t < n)) =>
      (⟨t, (Finset.mem_filter.mp ht).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_range.mp ht'.1
  · intro a ha b hb heq
    exact congrArg Fin.val heq
  · intro b hb
    have hbm : b.val < m := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb
    refine ⟨b.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hbm, b.isLt⟩
    · exact Fin.ext rfl
  · intro t ht
    have hlt : t < n := (Finset.mem_filter.mp ht).2
    simp [STLeafVal, hlt]

lemma n_lt_STLeafStart (n : ℕ) : n < STLeafStart n := by
  unfold STLeafStart STLevels
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  simpa [Nat.succ_eq_add_one] using h

lemma STPrefix_leafStart (n : ℕ) (w : Fin n → ℝ) :
    STPrefix n w (STLeafStart n) = ∑ i : Fin n, w i := by
  rw [STPrefix_eq_prefixSum]
  unfold prefixSum
  have h : (Finset.univ.filter fun i : Fin n => i.val < STLeafStart n) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    exact lt_of_lt_of_le i.isLt (le_of_lt (n_lt_STLeafStart n))
  rw [h]

lemma STNodeSum_leaf (n : ℕ) (w : Fin n → ℝ) (j : ℕ) :
    STNodeSum n w (STLevels n) j = STLeafVal n w j := by
  unfold STNodeSum
  simp

lemma STNodeSum_root (n : ℕ) (w : Fin n → ℝ) :
    STNodeSum n w 0 0 = ∑ i : Fin n, w i := by
  unfold STNodeSum
  rw [show STLevels n - 0 = STLevels n by omega]
  simpa [STPrefix, STLeafStart] using STPrefix_leafStart n w

lemma STNodeSum_split (n : ℕ) (w : Fin n → ℝ) {d j : ℕ}
    (hd : d < STLevels n) (hj : j < 2 ^ d) :
    STNodeSum n w d j =
      STNodeSum n w (d + 1) (2 * j) + STNodeSum n w (d + 1) (2 * j + 1) := by
  unfold STNodeSum
  let k := STLevels n - (d + 1)
  let H := 2 ^ k
  have hexp : STLevels n - d = k + 1 := by omega
  have hpow : 2 ^ (STLevels n - d) = H + H := by
    rw [hexp, pow_succ]
    omega
  rw [hpow]
  change (∑ t ∈ Finset.range (H + H),
      STLeafVal n w (j * (H + H) + t)) =
    (∑ t ∈ Finset.range (2 ^ k), STLeafVal n w (2 * j * 2 ^ k + t)) +
      (∑ t ∈ Finset.range (2 ^ k), STLeafVal n w ((2 * j + 1) * 2 ^ k + t))
  rw [Finset.sum_range_add]
  have h1 : (∑ t ∈ Finset.range H, STLeafVal n w (j * (H + H) + t)) =
      ∑ t ∈ Finset.range (2 ^ k), STLeafVal n w (2 * j * 2 ^ k + t) := by
    apply Finset.sum_congr (by simp [H])
    intro t ht
    congr 1
    ring
  have h2 : (∑ t ∈ Finset.range H, STLeafVal n w (j * (H + H) + (H + t))) =
      ∑ t ∈ Finset.range (2 ^ k), STLeafVal n w ((2 * j + 1) * 2 ^ k + t) := by
    apply Finset.sum_congr (by simp [H])
    intro t ht
    congr 1
    ring
  rw [h1, h2]

lemma STNodeSum_child_add (n : ℕ) (w : Fin n → ℝ) {tree : ℕ → ℕ → ℝ}
    (hinv : STTreeInv n w tree) {d j : ℕ}
    (hd : d < STLevels n) (hj : j < 2 ^ d) :
    tree (d + 1) (2 * j) + tree (d + 1) (2 * j + 1) = STNodeSum n w d j := by
  have hd1 : d + 1 ≤ STLevels n := by omega
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  have hj0 : 2 * j < 2 ^ (d + 1) := by omega
  have hj1 : 2 * j + 1 < 2 ^ (d + 1) := by omega
  rw [hinv (d + 1) hd1 (2 * j) hj0, hinv (d + 1) hd1 (2 * j + 1) hj1]
  rw [STNodeSum_split n w hd hj]

lemma STTreeInv_update_node (n : ℕ) (w : Fin n → ℝ) {tree : ℕ → ℕ → ℝ}
    (hinv : STTreeInv n w tree) {d j : ℕ}
    (hd : d < STLevels n) (hj : j < 2 ^ d) :
    STTreeInv n w (stUpdateNode tree d j (tree (d + 1) (2 * j) + tree (d + 1) (2 * j + 1))) := by
  intro e he pos hpos
  unfold stUpdateNode
  by_cases hed : e = d
  · subst e
    by_cases hpj : pos = j
    · subst pos
      have hcond : d = d ∧ j = j := ⟨rfl, rfl⟩
      rw [if_pos hcond]
      exact STNodeSum_child_add n w hinv hd hpos
    · have hcond : ¬ (d = d ∧ pos = j) := by tauto
      rw [if_neg hcond]
      exact hinv d (le_of_lt hd) pos hpos
  · have hcond : ¬ (e = d ∧ pos = j) := by tauto
    rw [if_neg hcond]
    exact hinv e he pos hpos

lemma STLeafVal_update_eq (n : ℕ) (w : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    STLeafVal n (Function.update w i x) i.val = x := by
  have hi : i.val < n := i.isLt
  unfold STLeafVal
  rw [dif_pos hi]
  have hfin : (⟨i.val, hi⟩ : Fin n) = i := Fin.ext rfl
  rw [hfin]
  simp [Function.update]

lemma STLeafVal_update_ne (n : ℕ) (w : Fin n → ℝ) (i : Fin n) (x : ℝ)
    {t : ℕ} (ht : t ≠ i.val) :
    STLeafVal n (Function.update w i x) t = STLeafVal n w t := by
  by_cases htn : t < n
  · unfold STLeafVal
    rw [dif_pos htn, dif_pos htn]
    have hne : (⟨t, htn⟩ : Fin n) ≠ i := by
      intro heq
      exact ht (congrArg Fin.val heq)
    rw [Function.update_of_ne hne]
  · unfold STLeafVal
    rw [dif_neg htn, dif_neg htn]

lemma STNodeSum_update_of_not_contains (n : ℕ) (w : Fin n → ℝ) (i : Fin n) (x : ℝ)
    {d pos : ℕ} (h : pos ≠ i.val / 2 ^ (STLevels n - d)) :
    STNodeSum n (Function.update w i x) d pos = STNodeSum n w d pos := by
  unfold STNodeSum
  let S := 2 ^ (STLevels n - d)
  have hS : 0 < S := Nat.pow_pos (by norm_num)
  change (∑ t ∈ Finset.range S,
      STLeafVal n (Function.update w i x) (pos * S + t)) =
    ∑ t ∈ Finset.range S, STLeafVal n w (pos * S + t)
  apply Finset.sum_congr rfl
  intro t ht
  have hlt : t < S := Finset.mem_range.mp ht
  have hneq : pos * S + t ≠ i.val := by
    intro heq
    apply h
    have lo : pos * S ≤ i.val := by omega
    have hsucc : (pos + 1) * S = pos * S + S := by ring
    have hi : i.val < (pos + 1) * S := by omega
    exact (Nat.div_eq_of_lt_le lo hi).symm
  exact STLeafVal_update_ne n w i x hneq

def STRebuildInv (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ) (d j : ℕ) : Prop :=
  (∀ e, d < e → e ≤ STLevels n → ∀ pos < 2 ^ e, tree e pos = STNodeSum n w e pos) ∧
  (∀ e, e ≤ d → ∀ pos < 2 ^ e, pos ≠ j / 2 ^ (d - e) →
    tree e pos = STNodeSum n w e pos)

lemma STRebuildInv_child_sum (n : ℕ) (w : Fin n → ℝ) {tree : ℕ → ℕ → ℝ}
    {d j : ℕ} (hinv : STRebuildInv n w tree d j)
    (hd : d < STLevels n) (hj : j < 2 ^ d) :
    tree (d + 1) (2 * j) + tree (d + 1) (2 * j + 1) = STNodeSum n w d j := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  have hj0 : 2 * j < 2 ^ (d + 1) := by omega
  have hj1 : 2 * j + 1 < 2 ^ (d + 1) := by omega
  have h1 : tree (d + 1) (2 * j) = STNodeSum n w (d + 1) (2 * j) :=
    hinv.1 (d + 1) (by omega) (by omega) (2 * j) hj0
  have h2 : tree (d + 1) (2 * j + 1) = STNodeSum n w (d + 1) (2 * j + 1) :=
    hinv.1 (d + 1) (by omega) (by omega) (2 * j + 1) hj1
  rw [h1, h2, STNodeSum_split n w hd hj]

lemma STRebuildInv_node_canon (n : ℕ) (w : Fin n → ℝ) {tree : ℕ → ℕ → ℝ}
    {d j : ℕ} (hinv : STRebuildInv n w tree d j)
    (hd : d < STLevels n) (hj : j < 2 ^ d) :
    ∀ pos < 2 ^ d,
      stUpdateNode tree d j (tree (d + 1) (2 * j) + tree (d + 1) (2 * j + 1)) d pos =
        STNodeSum n w d pos := by
  intro pos hpos
  unfold stUpdateNode
  by_cases hpj : pos = j
  · subst pos
    have hcond : d = d ∧ j = j := ⟨rfl, rfl⟩
    rw [if_pos hcond]
    exact STRebuildInv_child_sum n w hinv hd hpos
  · have hcond : ¬ (d = d ∧ pos = j) := by tauto
    rw [if_neg hcond]
    have hnot : pos ≠ j / 2 ^ (d - d) := by
      simpa using hpj
    exact hinv.2 d le_rfl pos hpos hnot

lemma modelRebuild_inv (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ)
    (d j : ℕ) (hd : d < STLevels n) (hj : j < 2 ^ d)
    (hinv : STRebuildInv n w tree d j) :
    STTreeInv n w (modelRebuild tree d j) := by
  revert tree j
  induction d with
  | zero =>
    intro tree j hj hSRI
    unfold STRebuildInv at hSRI
    obtain ⟨hdeep, hshallow⟩ := hSRI
    have hchild := STRebuildInv_child_sum n w ⟨hdeep, hshallow⟩ hd hj
    simp only [modelRebuild]
    intro e he pos hpos
    unfold stUpdateNode
    by_cases he0 : e = 0
    · subst e
      have hj0 : j = 0 := by omega
      subst j
      have hp0 : pos = 0 := by omega
      subst pos
      rw [if_pos ⟨rfl, rfl⟩]
      exact hchild
    · have hcond : ¬ (e = 0 ∧ pos = j) := by tauto
      rw [if_neg hcond]
      exact hdeep e (by omega) he pos hpos
  | succ d ih =>
    intro tree j hj hSRI
    unfold STRebuildInv at hSRI
    obtain ⟨hdeep, hshallow⟩ := hSRI
    have hcanon := STRebuildInv_node_canon n w ⟨hdeep, hshallow⟩ hd hj
    let tree' := stUpdateNode tree (d + 1) j
      (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1))
    have hd' : d < STLevels n := by omega
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have hj' : j / 2 < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      omega
    have hinv' : STRebuildInv n w tree' d (j / 2) := by
      constructor
      · intro e he heL pos hpos
        by_cases hed : e = d + 1
        · subst e
          change stUpdateNode tree (d + 1) j
            (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1)) (d + 1) pos =
            STNodeSum n w (d + 1) pos
          exact hcanon pos hpos
        · have hgt : d + 1 < e := by omega
          change stUpdateNode tree (d + 1) j
            (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1)) e pos =
            STNodeSum n w e pos
          unfold stUpdateNode
          have hcond : ¬ (e = d + 1 ∧ pos = j) := by tauto
          rw [if_neg hcond]
          exact hdeep e hgt heL pos hpos
      · intro e he pos hpos hnot
        have hed : e ≤ d + 1 := by omega
        have hnot' : pos ≠ j / 2 ^ ((d + 1) - e) := by
          intro heq
          have hpow2 : 2 ^ ((d + 1) - e) = 2 * 2 ^ (d - e) := by
            have hk : (d + 1) - e = (d - e) + 1 := by omega
            rw [hk, pow_succ, mul_comm]
          apply hnot
          rw [Nat.div_div_eq_div_mul]
          rw [← hpow2]
          exact heq
        change stUpdateNode tree (d + 1) j
          (tree (d + 2) (2 * j) + tree (d + 2) (2 * j + 1)) e pos =
          STNodeSum n w e pos
        unfold stUpdateNode
        have hcond : ¬ (e = d + 1 ∧ pos = j) := by
          intro h
          have : e = d + 1 := h.1
          omega
        rw [if_neg hcond]
        exact hshallow e hed pos hpos hnot'
    simp only [modelRebuild]
    exact ih hd' tree' (j / 2) hj' hinv'

lemma STLeafVal_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    0 ≤ STLeafVal n w j := by
  unfold STLeafVal
  split_ifs with h
  · exact hw ⟨j, h⟩
  · simp

lemma STPrefix_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {a b : ℕ} (hab : a ≤ b) :
    STPrefix n w a ≤ STPrefix n w b := by
  have h := STPrefix_add n w a (b - a)
  rw [Nat.add_sub_cancel' hab] at h
  rw [h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => STLeafVal_nonneg hw _)

lemma STNodeSum_eq_prefix_sub (n : ℕ) (w : Fin n → ℝ) (d j : ℕ) :
    STNodeSum n w d j =
      STPrefix n w ((j + 1) * 2 ^ (STLevels n - d)) -
        STPrefix n w (j * 2 ^ (STLevels n - d)) := by
  let r := 2 ^ (STLevels n - d)
  have h := STPrefix_add n w (j * r) r
  have heq : j * r + r = (j + 1) * r := by ring
  rw [heq] at h
  change STNodeSum n w d j = STPrefix n w ((j + 1) * r) - STPrefix n w (j * r)
  rw [h]
  unfold STNodeSum
  ring

lemma modelBuildLevel_canon_aux {n : ℕ} (w : Fin n → ℝ) (d : ℕ)
    (hd : d < STLevels n) {tree : ℕ → ℕ → ℝ}
    (hs : ∀ j < 2 ^ (d + 1), tree (d + 1) j = STNodeSum n w (d + 1) j)
    (m : ℕ) (hm : m ≤ 2 ^ d) :
    (∀ j < m, modelBuildLevel tree d m d j = STNodeSum n w d j) ∧
    (∀ j, m ≤ j → modelBuildLevel tree d m d j = tree d j) ∧
    (∀ e ≠ d, ∀ j, modelBuildLevel tree d m e j = tree e j) := by
  induction m generalizing tree with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj; omega
    · intro j _; rfl
    · intro e _ j; rfl
  | succ m ih =>
    have hm' : m < 2 ^ d := by omega
    let tree' := stUpdateNode tree d m (tree (d + 1) (2 * m) + tree (d + 1) (2 * m + 1))
    have hs' : ∀ j < 2 ^ (d + 1), tree' (d + 1) j = STNodeSum n w (d + 1) j := by
      intro j hj
      dsimp [tree']
      unfold stUpdateNode
      rw [if_neg (by omega)]
      exact hs j hj
    have hih := ih hs' (by omega : m ≤ 2 ^ d)
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    have hcanon_m : tree' d m = STNodeSum n w d m := by
      dsimp [tree']
      unfold stUpdateNode
      rw [if_pos ⟨rfl, rfl⟩]
      have h0 := hs (2 * m) (by omega)
      have h1 := hs (2 * m + 1) (by omega)
      rw [h0, h1, STNodeSum_split n w hd hm']
    change (∀ j < m + 1, modelBuildLevel tree' d m d j = STNodeSum n w d j) ∧
      (∀ j, m + 1 ≤ j → modelBuildLevel tree' d m d j = tree d j) ∧
      (∀ e ≠ d, ∀ j, modelBuildLevel tree' d m e j = tree e j)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j m with hlt | hge
      · exact hih.1 j hlt
      · have hjEq : j = m := by omega
        subst j
        rw [hih.2.1 m le_rfl, hcanon_m]
    · intro j hj
      have hjm : m ≤ j := by omega
      rw [hih.2.1 j hjm]
      dsimp [tree']
      unfold stUpdateNode
      rw [if_neg (by omega)]
    · intro e he j
      rw [hih.2.2 e he j]
      dsimp [tree']
      unfold stUpdateNode
      rw [if_neg (by omega)]

lemma modelBuildLevel_canon {n : ℕ} (w : Fin n → ℝ) (d : ℕ)
    (hd : d < STLevels n) {tree : ℕ → ℕ → ℝ}
    (hs : ∀ j < 2 ^ (d + 1), tree (d + 1) j = STNodeSum n w (d + 1) j) :
    (∀ j < 2 ^ d, modelBuildLevel tree d (2 ^ d) d j = STNodeSum n w d j) ∧
    (∀ e ≠ d, ∀ j, modelBuildLevel tree d (2 ^ d) e j = tree e j) := by
  have h := modelBuildLevel_canon_aux w d hd hs (2 ^ d) le_rfl
  exact ⟨h.1, h.2.2⟩

def STCanonFrom (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ e, d ≤ e → e ≤ STLevels n → ∀ j < 2 ^ e, tree e j = STNodeSum n w e j

lemma modelBuildAbove_canon {n : ℕ} (w : Fin n → ℝ) (d : ℕ)
    (hd : d < STLevels n) {tree : ℕ → ℕ → ℝ}
    (hstart : STCanonFrom n w tree (d + 1)) :
    STCanonFrom n w (modelBuildAbove tree d) 0 := by
  induction d generalizing tree with
  | zero =>
    have hd0 : (0 : ℕ) < STLevels n := hd
    have hs : ∀ j < 2 ^ (0 + 1), tree (0 + 1) j = STNodeSum n w (0 + 1) j := by
      intro j hj
      exact hstart (0 + 1) (by omega) (by omega) j (by simpa using hj)
    have hc := modelBuildLevel_canon w 0 hd0 hs
    intro e he heL j hj
    by_cases he0 : e = 0
    · subst e
      simpa [modelBuildAbove] using hc.1 j (by simpa using hj)
    · have hne : e ≠ 0 := he0
      have hle : 1 ≤ e := by omega
      rw [show modelBuildAbove tree 0 = modelBuildLevel tree 0 (2 ^ 0) by simp [modelBuildAbove]]
      rw [hc.2 e hne j]
      exact hstart e (by omega) heL j hj
  | succ d ih =>
    have hd' : d + 1 < STLevels n := hd
    have hstart' : STCanonFrom n w tree (d + 2) := by
      intro e he heL j hj
      exact hstart e (by omega) heL j hj
    have hs : ∀ j < 2 ^ ((d + 1) + 1), tree ((d + 1) + 1) j =
        STNodeSum n w ((d + 1) + 1) j := by
      intro j hj
      exact hstart' ((d + 1) + 1) le_rfl (by omega) j hj
    have hc := modelBuildLevel_canon w (d + 1) hd' hs
    let tree' := modelBuildLevel tree (d + 1) (2 ^ (d + 1))
    have hcanon' : STCanonFrom n w tree' (d + 1) := by
      intro e he heL j hj
      by_cases hed : e = d + 1
      · subst e
        exact hc.1 j hj
      · have hge : d + 2 ≤ e := by omega
        dsimp [tree']
        rw [hc.2 e hed j]
        exact hstart' e hge heL j hj
    have hih := ih (by omega : d < STLevels n) hcanon'
    simpa [modelBuildAbove, tree'] using hih

lemma modelBuildLeaves_canon_aux {n : ℕ} (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ)
    (m : ℕ) :
    (∀ j < m, modelBuildLeaves n w tree m (STLevels n) j = STLeafVal n w j) ∧
    (∀ j, m ≤ j → modelBuildLeaves n w tree m (STLevels n) j = tree (STLevels n) j) ∧
    (∀ e ≠ STLevels n, ∀ j, modelBuildLeaves n w tree m e j = tree e j) := by
  induction m generalizing tree with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj; omega
    · intro j _; rfl
    · intro e _ j; rfl
  | succ m ih =>
    let v : ℝ := if h : m < n then w ⟨m, h⟩ else 0
    have hv : v = STLeafVal n w m := by
      unfold v STLeafVal
      split_ifs with h <;> rfl
    let tree' := stUpdateNode tree (STLevels n) m v
    have hih := ih tree'
    have htgt : modelBuildLeaves n w tree (m + 1) =
        modelBuildLeaves n w tree' m := by
      simp only [modelBuildLeaves, tree', v]
    rw [htgt]
    change (∀ j < m + 1, modelBuildLeaves n w tree' m (STLevels n) j = STLeafVal n w j) ∧
      (∀ j, m + 1 ≤ j →
        modelBuildLeaves n w tree' m (STLevels n) j = tree (STLevels n) j) ∧
      (∀ e ≠ STLevels n, ∀ j, modelBuildLeaves n w tree' m e j = tree e j)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j m with hlt | hge
      · exact hih.1 j hlt
      · have hjEq : j = m := by omega
        subst j
        rw [hih.2.1 m le_rfl]
        dsimp [tree']
        unfold stUpdateNode
        rw [if_pos ⟨rfl, rfl⟩]
        exact hv.symm
    · intro j hj
      have hjm : m ≤ j := by omega
      rw [hih.2.1 j hjm]
      dsimp [tree']
      unfold stUpdateNode
      rw [if_neg (by omega)]
    · intro e he j
      rw [hih.2.2 e he j]
      dsimp [tree']
      unfold stUpdateNode
      rw [if_neg (by omega)]

lemma modelBuildLeaves_leaf_canon {n : ℕ} (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ) :
    STCanonFrom n w (modelBuildLeaves n w tree (STLeafStart n)) (STLevels n) := by
  intro e he heL j hj
  have hee : e = STLevels n := by omega
  subst e
  have h := modelBuildLeaves_canon_aux w tree (STLeafStart n)
  have hlt : j < STLeafStart n := by
    exact hj
  rw [h.1 j hlt, STNodeSum_leaf]

lemma STTreeInv_zero (n : ℕ) :
    STTreeInv n (fun _ : Fin n => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
  intro d hd j hj
  unfold STNodeSum
  dsimp
  symm
  apply Finset.sum_eq_zero
  intro t ht
  unfold STLeafVal
  split_ifs <;> simp

lemma STTreeInv_modelRebuild_set (n : ℕ) (w : Fin n → ℝ) (tree : ℕ → ℕ → ℝ)
    (hinv : STTreeInv n w tree) (i : Fin n) (x : ℝ) :
    STTreeInv n (Function.update w i x)
      (modelRebuild (stUpdateNode tree (STLevels n) i.val x)
        (STLevels n - 1) (i.val / 2)) := by
  have hL : 0 < STLevels n := by unfold STLevels; omega
  have hd : STLevels n - 1 < STLevels n := by omega
  have hj : i.val / 2 < 2 ^ (STLevels n - 1) := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    have hn := n_lt_STLeafStart n
    have hpow : 2 ^ (STLevels n - 1) * 2 = 2 ^ STLevels n := by
      rw [← pow_succ]
      rw [show STLevels n - 1 + 1 = STLevels n by omega]
    rw [hpow]
    exact lt_trans i.isLt hn
  have hSRI : STRebuildInv n (Function.update w i x)
      (stUpdateNode tree (STLevels n) i.val x) (STLevels n - 1) (i.val / 2) := by
    constructor
    · intro e he heL pos hpos
      have hee : e = STLevels n := by omega
      subst e
      unfold stUpdateNode
      by_cases hpi : pos = i.val
      · subst pos
        rw [if_pos ⟨rfl, rfl⟩]
        rw [STNodeSum_leaf, STLeafVal_update_eq]
      · rw [if_neg (by intro h; exact hpi h.2)]
        rw [hinv (STLevels n) le_rfl pos hpos]
        rw [STNodeSum_leaf, STNodeSum_leaf]
        exact (STLeafVal_update_ne n w i x hpi).symm
    · intro e he pos hpos hnot
      have heL : e ≤ STLevels n := by omega
      have hene : e ≠ STLevels n := by omega
      have htree : stUpdateNode tree (STLevels n) i.val x e pos = tree e pos := by
        unfold stUpdateNode
        rw [if_neg (by intro h; exact hene h.1)]
      rw [htree, hinv e heL pos hpos]
      have hdiv : i.val / 2 ^ (STLevels n - e) =
          (i.val / 2) / 2 ^ (STLevels n - 1 - e) := by
        have hk : STLevels n - e = (STLevels n - 1 - e) + 1 := by omega
        calc
          i.val / 2 ^ (STLevels n - e)
              = i.val / (2 * 2 ^ (STLevels n - 1 - e)) := by
                  rw [hk, pow_succ, mul_comm]
          _ = (i.val / 2) / 2 ^ (STLevels n - 1 - e) := by
                  rw [Nat.div_div_eq_div_mul]
      have hneq : pos ≠ i.val / 2 ^ (STLevels n - e) := by
        intro h
        apply hnot
        exact h.trans hdiv
      rw [STNodeSum_update_of_not_contains n w i x hneq]
  exact modelRebuild_inv n (Function.update w i x)
    (stUpdateNode tree (STLevels n) i.val x) (STLevels n - 1) (i.val / 2)
    hd hj hSRI


lemma modelDescend_spec {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {tree : ℕ → ℕ → ℝ} (hinv : STTreeInv n w tree) :
    ∀ (k pos : ℕ) (t : ℝ), k ≤ STLevels n → pos < 2 ^ (STLevels n - k) →
      let r := modelDescend tree (STLevels n) k pos t
      (pos * 2 ^ k ≤ r.1 ∧ r.1 < pos * 2 ^ k + 2 ^ k) ∧
      (r.2 = t + STPrefix n w (pos * 2 ^ k) - STPrefix n w r.1) ∧
      (t + STPrefix n w (pos * 2 ^ k) ≤ STPrefix n w (pos * 2 ^ k) →
        r.1 = pos * 2 ^ k) ∧
      (STPrefix n w (pos * 2 ^ k + 2 ^ k) < t + STPrefix n w (pos * 2 ^ k) →
        r.1 = pos * 2 ^ k + 2 ^ k - 1) ∧
      (STPrefix n w (pos * 2 ^ k) < t + STPrefix n w (pos * 2 ^ k) →
        t + STPrefix n w (pos * 2 ^ k) ≤ STPrefix n w (pos * 2 ^ k + 2 ^ k) →
        STPrefix n w r.1 < t + STPrefix n w (pos * 2 ^ k) ∧
        t + STPrefix n w (pos * 2 ^ k) ≤ STPrefix n w (r.1 + 1)) := by
  intro k
  induction k with
  | zero =>
    intro pos t hk hpos
    simp only [modelDescend, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · ring
    · intro _; trivial
    · intro _; omega
    · intro h1 h2; exact ⟨h1, h2⟩
  | succ K ih =>
    intro pos t hk hpos
    have hKle : K ≤ STLevels n := by omega
    let s := pos * 2 ^ (K + 1)
    let mid := s + 2 ^ K
    let eend := s + 2 ^ (K + 1)
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have hs : 2 * pos * 2 ^ K = s := by
      dsimp [s]; rw [hpow]; ring
    have hmid : (2 * pos + 1) * 2 ^ K = mid := by
      dsimp [mid, s]; rw [hpow]; ring
    have heend : mid + 2 ^ K = eend := by
      dsimp [mid, eend, s]; rw [hpow]; ring
    have hpos0 : 2 * pos < 2 ^ (STLevels n - K) := by
      have hpowL : 2 ^ (STLevels n - K) = 2 * 2 ^ (STLevels n - (K + 1)) := by
        rw [show STLevels n - K = (STLevels n - (K + 1)) + 1 by omega, pow_succ]; ring
      rw [hpowL]
      omega
    have hpos1 : 2 * pos + 1 < 2 ^ (STLevels n - K) := by
      have hpowL : 2 ^ (STLevels n - K) = 2 * 2 ^ (STLevels n - (K + 1)) := by
        rw [show STLevels n - K = (STLevels n - (K + 1)) + 1 by omega, pow_succ]; ring
      rw [hpowL]
      omega
    have hleft_eq : tree (STLevels n - K) (2 * pos) =
        STPrefix n w mid - STPrefix n w s := by
      have hsum := STNodeSum_eq_prefix_sub n w (STLevels n - K) (2 * pos)
      have hsub : STLevels n - (STLevels n - K) = K := by omega
      rw [hsub] at hsum
      have hn := hinv (STLevels n - K) (Nat.sub_le _ _) (2 * pos) hpos0
      rw [hn, hsum, hmid, hs]
    by_cases hle : t ≤ tree (STLevels n - K) (2 * pos)
    · have hm : modelDescend tree (STLevels n) (K + 1) pos t =
          modelDescend tree (STLevels n) K (2 * pos) t := by
        simp [modelDescend, hle]
      rw [hm]
      dsimp only
      set r := modelDescend tree (STLevels n) K (2 * pos) t with hr
      have hc := ih (2 * pos) t hKle hpos0
      dsimp only at hc
      rw [← hr] at hc
      rw [hs] at hc
      have hmid_end_le : mid ≤ eend := by omega
      have hU : t + STPrefix n w s ≤ STPrefix n w mid := by
        rw [hleft_eq] at hle
        linarith
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · exact h1.1
        · have hlt : r.1 < mid := by simpa [mid] using h1.2
          have hmidlt : mid < eend := by omega
          omega
      · exact h2
      · intro hUle
        exact h3 hUle
      · intro hbig
        exfalso
        have hmono := STPrefix_mono hw hmid_end_le
        linarith
      · intro hlow hhigh
        exact h5 hlow hU
    · have hm : modelDescend tree (STLevels n) (K + 1) pos t =
          modelDescend tree (STLevels n) K (2 * pos + 1)
            (t - tree (STLevels n - K) (2 * pos)) := by
        simp [modelDescend, hle]
      rw [hm]
      dsimp only
      set r := modelDescend tree (STLevels n) K (2 * pos + 1)
        (t - tree (STLevels n - K) (2 * pos)) with hr
      have hc := ih (2 * pos + 1) (t - tree (STLevels n - K) (2 * pos)) hKle hpos1
      dsimp only at hc
      rw [← hr] at hc
      have hUgt : STPrefix n w mid < t + STPrefix n w s := by
        rw [hleft_eq] at hle
        have hlt : ¬ t ≤ STPrefix n w mid - STPrefix n w s := hle
        linarith
      have hUeq : (t - tree (STLevels n - K) (2 * pos)) + STPrefix n w mid =
          t + STPrefix n w s := by
        rw [hleft_eq]
        ring
      rw [hmid, heend, hUeq] at hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      have hsle : s ≤ mid := by dsimp [mid]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · omega
        · exact h1.2
      · exact h2
      · intro hcon
        exfalso
        have hmono := STPrefix_mono hw hsle
        linarith
      · exact h4
      · intro _ hhigh
        exact h5 hUgt hhigh

lemma drawSpec_eq_some_iff {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : ℝ) (p : Fin n) :
    drawSpec w u = some p ↔
      prefixSum w p.val < u ∧ u ≤ prefixSum w (p.val + 1) := by
  let s : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
    prefixSum w k.val < u ∧ u ≤ prefixSum w (k.val + 1)
  have hmono : ∀ a b : ℕ, a ≤ b → prefixSum w a ≤ prefixSum w b := by
    intro a b hab
    rw [← STPrefix_eq_prefixSum n w a, ← STPrefix_eq_prefixSum n w b]
    exact STPrefix_mono hw hab
  constructor
  · intro hsel
    have hmin : s.min = (p : WithTop (Fin n)) := by
      unfold drawSpec at hsel
      exact hsel
    have hmem : p ∈ s := Finset.mem_of_min hmin
    simpa [s] using hmem
  · intro hx
    have hmem : p ∈ s := by simp [s, hx]
    have hmin : s.min = (p : WithTop (Fin n)) := by
      apply le_antisymm
      · exact Finset.min_le hmem
      · apply Finset.le_min
        intro j hj
        rw [WithTop.coe_le_coe]
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hj1, hj2⟩ := hj
        by_contra hle
        have hjp : j < p := lt_of_not_ge hle
        have hval : j.val + 1 ≤ p.val := by
          have : j.val < p.val := hjp
          omega
        have hle2 := hmono (j.val + 1) p.val hval
        linarith
    unfold drawSpec
    exact hmin

lemma drawSpec_eq_none_iff {n : ℕ} (w : Fin n → ℝ) (u : ℝ) :
    drawSpec w u = none ↔
      ∀ k : Fin n, ¬ (prefixSum w k.val < u ∧ u ≤ prefixSum w (k.val + 1)) := by
  unfold drawSpec
  change (Finset.univ.filter fun k : Fin n =>
      prefixSum w k.val < u ∧ u ≤ prefixSum w (k.val + 1)).min =
      (⊤ : WithTop (Fin n)) ↔
    ∀ k : Fin n, ¬ (prefixSum w k.val < u ∧ u ≤ prefixSum w (k.val + 1))
  rw [Finset.min_eq_top]
  simp

lemma prefixSum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    0 ≤ prefixSum w m := by
  rw [← STPrefix_eq_prefixSum n w m]
  exact STPrefix_mono hw (Nat.zero_le m) |> fun h => by
    simpa [STPrefix_zero] using h

lemma modelDescend_draw_eq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {tree : ℕ → ℕ → ℝ} (hinv : STTreeInv n w tree) (u : ℝ) :
    drawSpec w u =
      (let r := modelDescend tree (STLevels n) (STLevels n) 0 u
       let leafVal := tree (STLevels n) r.1
       if decide (r.2 ≤ 0) then none
       else if decide (r.2 ≤ leafVal) then
         if h : r.1 < n then some ⟨r.1, h⟩ else none
       else none) := by
  let r := modelDescend tree (STLevels n) (STLevels n) 0 u
  have hspec := modelDescend_spec w hw hinv (STLevels n) 0 u le_rfl (by norm_num)
  dsimp only at hspec
  have hr : modelDescend tree (STLevels n) (STLevels n) 0 u = r := rfl
  rw [hr] at hspec
  obtain ⟨h1, h2, h3, h4, h5⟩ := hspec
  have hbounds := h1
  simp only [zero_mul, Nat.zero_add, STPrefix_zero, add_zero] at hbounds h2 h3 h4 h5
  have hbounds' : r.1 < STLeafStart n := by
    have hlt : r.1 < 2 ^ STLevels n := by
      have := hbounds.2; simpa using this
    simpa [STLeafStart] using hlt
  have hres : r.2 = u - STPrefix n w r.1 := by
    simpa using h2
  have htree_at : ∀ p < 2 ^ STLevels n, tree (STLevels n) p = STLeafVal n w p := by
    intro p hp
    have hp' : p < 2 ^ STLevels n := hp
    rw [hinv (STLevels n) le_rfl p hp', STNodeSum_leaf]
  have htotal : STPrefix n w (STLeafStart n) = ∑ i : Fin n, w i :=
    STPrefix_leafStart n w
  have hprefix_leafStart : STPrefix n w (2 ^ STLevels n) = STPrefix n w (STLeafStart n) := by
    rfl
  change drawSpec w u =
    (let leafVal := tree (STLevels n) r.1
     if decide (r.2 ≤ 0) then none
     else if decide (r.2 ≤ leafVal) then
       if h : r.1 < n then some ⟨r.1, h⟩ else none
     else none)
  by_cases hu0 : u ≤ 0
  · have hp0 : r.1 = 0 := by
      have hle : u + STPrefix n w 0 ≤ STPrefix n w 0 := by
        simp only [STPrefix_zero]; linarith
      exact h3 hu0
    have hnone : drawSpec w u = none := by
      rw [drawSpec_eq_none_iff]
      intro k
      have hk0 : 0 ≤ prefixSum w k.val := prefixSum_nonneg hw k.val
      intro hc
      linarith [hc.1]
    rw [hnone]
    have hru : r.2 ≤ 0 := by
      rw [hres, hp0, STPrefix_zero]; simpa using hu0
    have hdec : decide (r.2 ≤ 0) = true := decide_eq_true hru
    simp [hdec]
  · push Not at hu0
    by_cases huT : u ≤ STPrefix n w (STLeafStart n)
    · have hmid := h5 (by simpa using hu0) (by simpa [hprefix_leafStart] using huT)
      obtain ⟨hplow, hphigh⟩ := hmid
      have hp_lt_n : r.1 < n := by
        by_contra h
        have h0 : STLeafVal n w r.1 = 0 := STLeafVal_ge h
        have hnext : STPrefix n w (r.1 + 1) = STPrefix n w r.1 := by
          rw [STPrefix_succ, h0, add_zero]
        linarith
      have hleaf : tree (STLevels n) r.1 = w ⟨r.1, hp_lt_n⟩ := by
        rw [htree_at r.1 (by simpa [STLeafStart] using hbounds'), STLeafVal_lt hp_lt_n]
      have hres_pos : 0 < r.2 := by
        rw [hres]; linarith
      have hleaf_ge : STLeafVal n w r.1 = w ⟨r.1, hp_lt_n⟩ := STLeafVal_lt hp_lt_n
      have hnext : STPrefix n w (r.1 + 1) = STPrefix n w r.1 + w ⟨r.1, hp_lt_n⟩ := by
        rw [STPrefix_succ, hleaf_ge]
      have hle_leaf : r.2 ≤ tree (STLevels n) r.1 := by
        rw [hleaf, hres]; linarith
      have hsome : drawSpec w u = some ⟨r.1, hp_lt_n⟩ := by
        rw [drawSpec_eq_some_iff w hw u ⟨r.1, hp_lt_n⟩]
        rw [← STPrefix_eq_prefixSum n w r.1, ← STPrefix_eq_prefixSum n w (r.1 + 1)]
        exact ⟨hplow, hphigh⟩
      rw [hsome]
      have hdecLow : decide (r.2 ≤ 0) = false := decide_eq_false (by linarith)
      have hdecHigh : decide (r.2 ≤ tree (STLevels n) r.1) = true := decide_eq_true hle_leaf
      simp [hdecLow, hdecHigh, hp_lt_n]
    · push Not at huT
      have hp_last : r.1 = 2 ^ STLevels n - 1 := by
        have hbig : STPrefix n w (2 ^ STLevels n) < u := by
          rw [hprefix_leafStart]; linarith
        have hres := h4 hbig
        simpa using hres
      have hp_not_lt_n : ¬ r.1 < n := by
        have hn := n_lt_STLeafStart n
        have hn' : n < 2 ^ STLevels n := by simpa [STLeafStart] using hn
        omega
      have hleaf0 : tree (STLevels n) r.1 = 0 := by
        rw [htree_at r.1 (by omega), STLeafVal_ge hp_not_lt_n]
      have hp_end : r.1 + 1 = 2 ^ STLevels n := by
        have hL : 0 < STLevels n := by unfold STLevels; omega
        have hpow : 0 < 2 ^ STLevels n := Nat.pow_pos (by norm_num)
        omega
      have hpref_last : STPrefix n w r.1 = STPrefix n w (STLeafStart n) := by
        have hnext := STPrefix_succ n w r.1
        rw [hp_end] at hnext
        have hleafval : STLeafVal n w r.1 = 0 := STLeafVal_ge hp_not_lt_n
        rw [hleafval, add_zero] at hnext
        rw [hprefix_leafStart] at hnext
        exact hnext.symm
      have hres_pos : 0 < r.2 := by
        rw [hres, hpref_last]; linarith
      have hnone : drawSpec w u = none := by
        rw [drawSpec_eq_none_iff]
        intro k
        have hk_le : k.val + 1 ≤ 2 ^ STLevels n := by
          have hk : k.val < n := k.isLt
          have hn := n_lt_STLeafStart n
          have hn' : n < 2 ^ STLevels n := by simpa [STLeafStart] using hn
          omega
        have hmono : STPrefix n w (k.val + 1) ≤ STPrefix n w (STLeafStart n) := by
          have : STPrefix n w (STLeafStart n) = STPrefix n w (2 ^ STLevels n) := rfl
          rw [this]
          exact STPrefix_mono hw hk_le
        have h1 : ¬ (prefixSum w k.val < u ∧ u ≤ prefixSum w (k.val + 1)) := by
          intro hc
          have hc2 : u ≤ STPrefix n w (k.val + 1) :=
            (STPrefix_eq_prefixSum n w (k.val + 1)).symm ▸ hc.2
          linarith
        exact h1
      rw [hnone]
      have hdecLow : decide (r.2 ≤ 0) = false := decide_eq_false (by linarith)
      have hdecHigh : decide (r.2 ≤ tree (STLevels n) r.1) = false := by
        rw [hleaf0]; exact decide_eq_false (by linarith)
      simp [hdecLow, hdecHigh]

lemma modelBuildTree_inv (n : ℕ) (w : Fin n → ℝ) (tree0 : ℕ → ℕ → ℝ) :
    STTreeInv n w (modelBuildAbove
      (modelBuildLeaves n w tree0 (STLeafStart n)) (STLevels n - 1)) := by
  have hL : 0 < STLevels n := by unfold STLevels; omega
  have hd : STLevels n - 1 < STLevels n := by omega
  have hstart : STCanonFrom n w
      (modelBuildLeaves n w tree0 (STLeafStart n)) ((STLevels n - 1) + 1) := by
    have heq : (STLevels n - 1) + 1 = STLevels n := by omega
    rw [heq]
    exact modelBuildLeaves_leaf_canon w tree0
  have hcanon := modelBuildAbove_canon w (STLevels n - 1) hd hstart
  intro d hdL j hj
  exact hcanon d (Nat.zero_le d) hdL j hj

/-- **Correctness**: at `ℝ`, with exact scalar replies, the tree implements the sampler. -/
theorem sumTree_realizes (n : ℕ) : ((sumTree ℝ n).link exact).Realizes (samplerSpec n) := by
  refine Object.via (p := (sumTree ℝ n).link exact) (s := samplerSpec n)
    (fun a w => a.weights = w ∧ STTreeInv n w a.tree) ?_ ?_
  · constructor
    · funext i
      rfl
    · have htree : (((sumTree ℝ n).link exact).initial).tree = fun _ _ => (0 : ℝ) := by
        funext d j
        rfl
      have hw : (samplerSpec n).initial = fun _ : Fin n => (0 : ℝ) := by
        funext i
        rfl
      rw [htree, hw]
      exact STTreeInv_zero n
  · intro q a w hrep
    obtain ⟨hweights, hinv⟩ := hrep
    cases q with
    | load w0 =>
      change ((sumTree ℝ n).update (.load w0) a).link exact |>.Ensures _
      simp only [sumTree]
      rw [Method.link_bind, Method.ensures_bind]
      refine (link_buildLeaves n w0 (fun _ _ => (default : ℝ)) (STLeafStart n)).weaken ?_
      intro tree1 htree1
      rw [htree1]
      rw [Method.link_bind, Method.ensures_bind]
      refine (link_buildAbove n
        (modelBuildLeaves n w0 (fun _ _ => (default : ℝ)) (STLeafStart n))
        (STLevels n - 1)).weaken ?_
      intro tree2 htree2
      rw [link_pure_ensures]
      refine ⟨w0, ?_, rfl, ?_⟩
      · simp [samplerSpec]
      · rw [htree2]
        exact modelBuildTree_inv n w0 (fun _ _ => (default : ℝ))
    | set i x =>
      change ((sumTree ℝ n).update (.set i x) a).link exact |>.Ensures _
      simp only [sumTree]
      rw [Method.link_bind, Method.ensures_bind]
      refine (link_rebuild n
        (stUpdateNode a.tree (STLevels n) i.val x)
        (STLevels n - 1) (i.val / 2)).weaken ?_
      intro tree2 htree2
      rw [htree2]
      rw [link_pure_ensures]
      refine ⟨Function.update w i x, ?_, ?_, ?_⟩
      · simp [samplerSpec]
      · rw [hweights]
      · exact STTreeInv_modelRebuild_set n w a.tree hinv i x
    | draw u =>
      change ((sumTree ℝ n).update (.draw u) a).link exact |>.Ensures _
      simp only [sumTree]
      rw [Method.link_bind, Method.ensures_bind]
      refine (link_descend a.tree (STLevels n) (STLevels n) 0 u).weaken ?_
      intro res hres
      rw [hres]
      set r := modelDescend a.tree (STLevels n) (STLevels n) 0 u with hr
      have hfinal : ∀ o : SResp ℝ n,
          ((∀ i, 0 ≤ w i) → o = SResp.pick (drawSpec w u)) →
          ∃ b', (samplerSpec n).step (.draw u) w o b' ∧ a.weights = b' ∧
            STTreeInv n b' a.tree := by
        intro o ho
        refine ⟨w, ⟨rfl, ho⟩, hweights, hinv⟩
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
        have hd := modelDescend_draw_eq w hw hinv u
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
            have hd := modelDescend_draw_eq w hw hinv u
            rw [← hr] at hd
            simp only [hdec, hdech, if_true, Bool.false_eq_true, if_false,
              hp, dif_pos] at hd
            rw [hd]
          · simp only [hp, dif_neg, not_false_eq_true]
            rw [link_pure_ensures]
            apply hfinal
            intro hw
            have hd := modelDescend_draw_eq w hw hinv u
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
          have hd := modelDescend_draw_eq w hw hinv u
          rw [← hr] at hd
          simp only [hdec, hdech, Bool.false_eq_true, if_false] at hd
          rw [hd]
    | total =>
      change ((sumTree ℝ n).update .total a).link exact |>.Ensures _
      simp only [sumTree]
      rw [link_pure_ensures]
      refine ⟨w, ?_, hweights, hinv⟩
      constructor
      · rfl
      · have hroot := hinv 0 (Nat.zero_le (STLevels n)) 0 (by norm_num)
        rw [hroot, STNodeSum_root]

end BlockFlow.Impl
