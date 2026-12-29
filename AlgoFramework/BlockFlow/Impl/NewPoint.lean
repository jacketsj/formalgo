import BlockFlow.Impl.BuildData

/-!
# A2(d): the new point (task L3d)

From the IPM input and a solution `(r, v)` of the (explicitly numbered) saddle system,
`newPointM` (yours) computes `X' = moved X h r` (coordinatewise `X_c · fac(h, r_c)`) and the
new prices `y' = movedPrices X 𝒞 y α h v` (`y + αh Σ_k v_k colQ_k`), reading `r` through
`numC` and `v` through `numP`. Cut columns touch the vertex rows in `C_k` and the capacity rows
of edges whose split edge head→mid crosses `C_k` (`priceOf`); recompute `W_k` as in
`buildDataM`. Load columns touch load rows only. Generic over the opaque scalar type (D12).

Frozen statements; `newPointM` is yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep

/-- New IPM arrays: flows, slacks, loads, balance prices, capacity prices, load prices. -/
abbrev IpmPoint (V : Type) (n m J : ℕ) :=
  (Fin m → V) × (Fin m → V) × (Fin J → V) × (Fin n → V) × (Fin m → V) × (Fin J → V)

/-! ### Generic scalar-operation helpers -/

private def constM {V : Type} (c : ℚ) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (OpQ.const c)

private def addM {V : Type} (a b : V) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (OpQ.add a b)

private def subM {V : Type} (a b : V) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (OpQ.sub a b)

private def mulM {V : Type} (a b : V) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (OpQ.mul a b)

private def divM {V : Type} (a b : V) : Method (OpRet V) V :=
  Method.ask (R := OpRet V) (OpQ.div a b)

private def leM {V : Type} (a b : V) : Method (OpRet V) Bool :=
  Method.ask (R := OpRet V) (OpQ.le a b)

/-- `fac(h, t) = 1 + h t` if positive, else `1`. -/
private def facM {V : Type} (h t : V) : Method (OpRet V) V := do
  let ht ← mulM h t
  let one ← constM (V := V) 1
  let s ← addM one ht
  let zero ← constM (V := V) 0
  let nonpos ← leM s zero
  if nonpos then pure one else pure s

/-- Sum a list of scalars starting from `0`. -/
private def sumListM {V : Type} (xs : List V) : Method (OpRet V) V := do
  let z ← constM (V := V) 0
  xs.foldlM (fun acc x => addM acc x) z

/-- Build a function on `Fin N` by iterating a scalar method on all indices. -/
private def buildFinM {V : Type} [Inhabited V] {N : ℕ}
    (f : Fin N → Method (OpRet V) V) : Method (OpRet V) (Fin N → V) :=
  (List.finRange N).foldlM
    (fun acc i => do
      let x ← f i
      pure (Function.update acc i x))
    (fun _ => default)

/-- Explicit coordinate numbering, matching `numC`. -/
private def coordIndex (m J : ℕ) : (Fin m ⊕ Fin m ⊕ Fin J) ≃ Fin (m + (m + J)) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv).trans finSumFinEquiv

/-- Explicit price numbering, matching `numP`. -/
private def priceIndex (L J : ℕ) : (Fin L ⊕ Fin J) ≃ Fin (L + J) := finSumFinEquiv

private lemma numC_eq_coordIndex (I : BlockInstance) :
    numC I = coordIndex I.m I.J := rfl

private lemma numP_eq_priceIndex (I : BlockInstance) (L : ℕ) :
    numP I L = priceIndex L I.J := rfl

/-! ### Pure auxiliary functions for the cut computation -/

/-- Underlying original edge of a split half-edge. -/
private def halfEdge {m : ℕ} (e : Fin (m + m)) : Fin m :=
  if h : e.val < m then ⟨e.val, h⟩ else ⟨e.val - m, by omega⟩

/-- Tail vertex of a split half-edge in the split graph. -/
private def splitTail {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin (m + m)) : Fin (n + m) :=
  if h : e.val < m then
    Fin.castAdd m (x.tail ⟨e.val, h⟩)
  else
    Fin.castAdd m (x.head ⟨e.val - m, by omega⟩)

/-- Head vertex of a split half-edge in the split graph (the midpoint). -/
private def splitHead {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin (m + m)) : Fin (n + m) :=
  Fin.natAdd n (halfEdge e)

/-- Membership in the `k`-th cut vertex list. -/
private def memCut {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) (k : Fin L)
    (u : Fin (n + m)) : Bool :=
  decide (u ∈ x.cuts k)

/-- Whether a split half-edge crosses the `k`-th cut. -/
private def splitCrosses {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (e : Fin (m + m)) : Bool :=
  memCut x k (splitTail x e) != memCut x k (splitHead x e)

/-- Weight of a split half-edge `(flow, slack)`. -/
private def weightHalf {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin (m + m)) : V :=
  if h : e.val < m then x.flow ⟨e.val, h⟩ else x.slack ⟨e.val - m, by omega⟩

/-- Candidate incident split half-edges generated from the cut vertices and `inc`. -/
private def vertexCandidates {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : List (Fin (m + m)) :=
  (x.cuts k).flatMap fun u =>
    if h : u.val < n then
      let v : Fin n := ⟨u.val, h⟩
      (x.inc v).flatMap fun e =>
        (if x.tail e = v then [Fin.castAdd m e] else []) ++
        (if x.head e = v then [Fin.natAdd m e] else [])
    else
      let e : Fin m := ⟨u.val - n, by omega⟩
      [Fin.castAdd m e, Fin.natAdd m e]

/-- Crossing split half-edges of the `k`-th cut (deduplicated by scanning all halves). -/
private def cutEvents {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : List (Fin (m + m)) :=
  (List.finRange (m + m)).filter fun e =>
    splitCrosses x k e && decide (e ∈ vertexCandidates x k)

/-- Original vertices in the `k`-th cut vertex list. -/
private def origMembers {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : List (Fin n) :=
  (x.cuts k).filterMap fun u =>
    if h : u.val < n then some ⟨u.val, h⟩ else none

/-- Pairs `(v, k)` with original vertex `v` in cut `k`. -/
private def balancePairs {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) :
    List (Fin n × Fin L) :=
  (List.finRange L).flatMap fun k => (origMembers x k).map fun v => (v, k)

/-- Positive capacity-price edges (midpoint in cut, head out) for cut `k`. -/
private def slackPosEdges {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : List (Fin m) :=
  (cutEvents x k).filterMap fun e =>
    if h : e.val < m then none
    else
      let e' : Fin m := ⟨e.val - m, by omega⟩
      if memCut x k (Fin.natAdd n e') then some e' else none

/-- Negative capacity-price edges (head in cut, midpoint out) for cut `k`. -/
private def slackNegEdges {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : List (Fin m) :=
  (cutEvents x k).filterMap fun e =>
    if h : e.val < m then none
    else
      let e' : Fin m := ⟨e.val - m, by omega⟩
      if memCut x k (Fin.natAdd n e') then none else some e'

/-- Pairs `(e, k)` for positive capacity-price contributions. -/
private def capPairsPos {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) :
    List (Fin m × Fin L) :=
  (List.finRange L).flatMap fun k => (slackPosEdges x k).map fun e => (e, k)

/-- Pairs `(e, k)` for negative capacity-price contributions. -/
private def capPairsNeg {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) :
    List (Fin m × Fin L) :=
  (List.finRange L).flatMap fun k => (slackNegEdges x k).map fun e => (e, k)

/-- Scalar terms from pairs matching index `a`. -/
private def termsFor {V : Type} {α : Type} {L : ℕ} [DecidableEq α]
    (pairs : List (α × Fin L)) (q : Fin L → V) (a : α) : List V :=
  pairs.filterMap fun p => if p.1 = a then some (q p.2) else none

/-- Compute `v_k / W_k` for cut `k`. -/
private def processCut {V : Type} [Inhabited V] {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (v : Fin (L + J) → V) (k : Fin L) :
    Method (OpRet V) V :=
  match h : x.cuts k with
  | [] => pure default
  | _ :: _ =>
      let ws := (cutEvents x k).map (weightHalf x)
      do
        let W ← sumListM ws
        let vcut := v (priceIndex L J (.inl k))
        divM vcut W

/-- Compute a new coordinate `val · fac(x.h, r_idx)`. -/
private def newCoordM {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (r : Fin (m + (m + J)) → V) (idx : Fin (m + (m + J))) (val : V) :
    Method (OpRet V) V := do
  let fac ← facM x.h (r idx)
  mulM val fac

/-- The new point (yours). -/
def newPointM {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) : Method (OpRet V) (IpmPoint V n m J) := do
  let f' ← buildFinM (fun e => newCoordM x r (coordIndex m J (.inl e)) (x.flow e))
  let s' ← buildFinM (fun e => newCoordM x r (coordIndex m J (.inr (.inl e))) (x.slack e))
  let z' ← buildFinM (fun j => newCoordM x r (coordIndex m J (.inr (.inr j))) (x.load j))
  let q ← buildFinM (fun k => processCut x v k)
  let ah ← mulM x.alpha x.h
  let yBal' ← buildFinM (fun w => do
    let s ← sumListM (termsFor (balancePairs x) q w)
    let t ← mulM ah s
    addM (x.yBal w) t)
  let yCap' ← buildFinM (fun e => do
    let sp ← sumListM (termsFor (capPairsPos x) q e)
    let sn ← sumListM (termsFor (capPairsNeg x) q e)
    let diff ← subM sp sn
    let t ← mulM ah diff
    addM (x.yCap e) t)
  let four ← constM (V := V) 4
  let yLoad' ← buildFinM (fun j => do
    let vload := v (priceIndex L J (.inr j))
    let den ← mulM four (x.load j)
    let ql ← divM vload den
    let t ← mulM ah ql
    addM (x.yLoad j) t)
  pure (f', s', z', yBal', yCap', yLoad')

/-! ### Scalar helper semantics -/

private def opRval' : (q : OpQ ℝ) → OpR q → OpRet ℝ q
  | .const _, z => z.val
  | .add _ _, z => z.val
  | .sub _ _, z => z.val
  | .mul _ _, z => z.val
  | .div _ _, z => z.val
  | .abs _, z => z.val
  | .le _ _, z => z.val
  | .H _, z => z.val
  | .Hinv _, z => z.val

private lemma exact_ensures' (q : OpQ ℝ) (P : OpRet ℝ q → Prop) :
    (exact q).Ensures P ↔ ∀ z : OpR q, P (opRval' q z) := by
  cases q <;>
    simp [exact, opRval', OpRet, Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]

private lemma link_ask_exact_ensures (q : OpQ ℝ) (P : OpRet ℝ q → Prop) :
    ((Method.ask q : Method (OpRet ℝ) (OpRet ℝ q)).link exact).Ensures P ↔
      ∀ z : OpR q, P (opRval' q z) := by
  rw [Method.link_ask]
  exact exact_ensures' q P

private lemma constM_spec (c : ℚ) :
    ((constM (V := ℝ) c).link exact).Ensures (fun z => z = (c : ℝ)) := by
  unfold constM
  change (exact (OpQ.const c)).Ensures (fun z => z = (c : ℝ))
  rw [exact_ensures']
  intro z
  exact z.property

private lemma addM_spec (a b : ℝ) :
    ((addM a b).link exact).Ensures (fun z => z = a + b) := by
  unfold addM
  change (exact (OpQ.add a b)).Ensures (fun z => z = a + b)
  rw [exact_ensures']
  intro z
  exact z.property

private lemma subM_spec (a b : ℝ) :
    ((subM a b).link exact).Ensures (fun z => z = a - b) := by
  unfold subM
  change (exact (OpQ.sub a b)).Ensures (fun z => z = a - b)
  rw [exact_ensures']
  intro z
  exact z.property

private lemma mulM_spec (a b : ℝ) :
    ((mulM a b).link exact).Ensures (fun z => z = a * b) := by
  unfold mulM
  change (exact (OpQ.mul a b)).Ensures (fun z => z = a * b)
  rw [exact_ensures']
  intro z
  exact z.property

private lemma divM_spec (a b : ℝ) :
    ((divM a b).link exact).Ensures (fun z => z = a / b) := by
  unfold divM
  change (exact (OpQ.div a b)).Ensures (fun z => z = a / b)
  rw [exact_ensures']
  intro z
  exact z.property

private lemma leM_spec (a b : ℝ) :
    ((leM a b).link exact).Ensures (fun z => z = decide (a ≤ b)) := by
  unfold leM
  change (exact (OpQ.le a b)).Ensures (fun z => z = decide (a ≤ b))
  rw [exact_ensures']
  intro z
  exact z.property

private lemma constM_within {V : Type} (c : ℚ) (hCost : ℕ) :
    (constM (V := V) c).Within (opFee hCost) 1 := by
  unfold constM
  have := Method.within_ask (R := OpRet V) (OpQ.const c) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma addM_within {V : Type} (a b : V) (hCost : ℕ) :
    (addM a b).Within (opFee hCost) 1 := by
  unfold addM
  have := Method.within_ask (R := OpRet V) (OpQ.add a b) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma subM_within {V : Type} (a b : V) (hCost : ℕ) :
    (subM a b).Within (opFee hCost) 1 := by
  unfold subM
  have := Method.within_ask (R := OpRet V) (OpQ.sub a b) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma mulM_within {V : Type} (a b : V) (hCost : ℕ) :
    (mulM a b).Within (opFee hCost) 1 := by
  unfold mulM
  have := Method.within_ask (R := OpRet V) (OpQ.mul a b) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma divM_within {V : Type} (a b : V) (hCost : ℕ) :
    (divM a b).Within (opFee hCost) 1 := by
  unfold divM
  have := Method.within_ask (R := OpRet V) (OpQ.div a b) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma leM_within {V : Type} (a b : V) (hCost : ℕ) :
    (leM a b).Within (opFee hCost) 1 := by
  unfold leM
  have := Method.within_ask (R := OpRet V) (OpQ.le a b) (opFee hCost)
  simpa [opFee, OpRet] using this

private lemma foldlM_link_ensures {α M B : Type} (xs : List α) (init : B) (initM : M)
    (step : B → α → Method (OpRet ℝ) B)
    (update : M → α → M) (inv : M → B → Prop)
    (hstep : ∀ m b a, inv m b →
      ((step b a).link exact).Ensures (fun b' => inv (update m a) b'))
    (hinit : inv initM init) :
    (((xs.foldlM step init).link exact).Ensures
      (fun b' => inv (xs.foldl update initM) b')) := by
  induction xs generalizing init initM with
  | nil =>
      simp only [List.foldlM_nil, List.foldl_nil]
      change inv initM init
      exact hinit
  | cons a xs ih =>
      rw [List.foldlM_cons, List.foldl_cons, Method.link_bind, Method.ensures_bind]
      refine (hstep initM init a hinit).weaken ?_
      intro b hb
      exact ih b (update initM a) hb

private lemma foldl_add_eq (xs : List ℝ) (z : ℝ) :
    xs.foldl (fun m a => m + a) z = z + xs.sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, List.sum_cons]
      rw [ih (z + a)]
      ring

private lemma sumListM_spec (xs : List ℝ) :
    ((sumListM xs).link exact).Ensures (fun z => z = xs.sum) := by
  unfold sumListM
  rw [Method.link_bind, Method.ensures_bind]
  refine (constM_spec 0).weaken ?_
  intro z hz
  have hfold := foldlM_link_ensures (xs := xs) (init := z) (initM := z)
    (step := fun (b a : ℝ) => addM b a)
    (update := fun (m a : ℝ) => m + a)
    (inv := fun (m b : ℝ) => b = m)
    (hstep := by
      intro m b a hmb
      refine (addM_spec b a).weaken ?_
      intro b' hb'
      change b' = m + a
      rw [hb', hmb])
    (hinit := rfl)
  refine hfold.weaken ?_
  intro r hr
  rw [hr, foldl_add_eq, hz]
  ring

private lemma sumListM_within {V : Type} (xs : List V) (hCost : ℕ) :
    (sumListM xs).Within (opFee hCost) (xs.length + 1) := by
  unfold sumListM
  have hcont : ∀ z : V, (xs.foldlM (fun acc x => addM acc x) z).Within
      (opFee hCost) xs.length := by
    intro z
    have hfold := Method.Within.foldlM (R := OpRet V)
      (step := fun acc x => addM acc x) (cost := fun _ : V => 1)
      (fun acc x => addM_within acc x hCost) z xs
    have hlen : (xs.map (fun _ : V => (1 : ℕ))).sum = xs.length := by
      induction xs with
      | nil => simp
      | cons a t ih => simp [ih, Nat.add_comm]
    rw [hlen] at hfold
    exact hfold
  have h := (constM_within (V := V) 0 hCost).bind (m := xs.length) hcont
  exact h.mono (by omega)

private lemma sum_finRange_map {N : ℕ} (c : Fin N → ℕ) :
    ((List.finRange N).map c).sum = ∑ i : Fin N, c i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange N)]
  simp

private lemma mem_foldl_insert_of_mem {α : Type} [DecidableEq α] (xs : List α) (s0 : Finset α)
    {a : α} (ha : a ∈ s0) : a ∈ xs.foldl (fun s x => insert x s) s0 := by
  induction xs generalizing s0 with
  | nil => simpa using ha
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih (s0 := insert x s0) (Finset.mem_insert_of_mem ha)

private lemma mem_foldl_insert {α : Type} [DecidableEq α] (xs : List α) (s0 : Finset α)
    {a : α} (ha : a ∈ xs) : a ∈ xs.foldl (fun s x => insert x s) s0 := by
  induction xs generalizing s0 with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp ha with hxa | ha'
      · subst a
        exact mem_foldl_insert_of_mem xs (insert x s0) (Finset.mem_insert_self x s0)
      · exact ih (s0 := insert x s0) ha'

private lemma buildFinM_spec {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) ℝ) (g : Fin N → ℝ)
    (hf : ∀ i, ((f i).link exact).Ensures (fun z => z = g i)) :
    ((buildFinM f).link exact).Ensures (fun out => out = g) := by
  unfold buildFinM
  let step : (Fin N → ℝ) → Fin N → Method (OpRet ℝ) (Fin N → ℝ) :=
    fun acc i => do
      let x ← f i
      pure (Function.update acc i x)
  have hfold := foldlM_link_ensures (xs := List.finRange N)
    (init := (fun _ : Fin N => (default : ℝ)))
    (initM := (∅ : Finset (Fin N)))
    (step := step)
    (update := fun (s : Finset (Fin N)) (i : Fin N) => insert i s)
    (inv := fun (s : Finset (Fin N)) (b : Fin N → ℝ) => ∀ j ∈ s, b j = g j)
    (hstep := by
      intro s b i hb
      change (((f i >>= fun x => (pure (Function.update b i x) : Method (OpRet ℝ) (Fin N → ℝ))).link exact).Ensures
        (fun b' => ∀ j ∈ insert i s, b' j = g j))
      rw [Method.link_bind, Method.ensures_bind]
      refine (hf i).weaken ?_
      intro x hx
      change ∀ j ∈ insert i s, Function.update b i x j = g j
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · simp [hx]
      · by_cases hji : j = i
        · subst j
          simp [hx]
        · rw [Function.update_of_ne hji]
          exact hb j hj)
    (hinit := by simp)
  refine hfold.weaken ?_
  intro b hb
  funext i
  exact hb i (mem_foldl_insert (List.finRange N) ∅ (by simp))

private lemma buildFinM_within {V : Type} [Inhabited V] {N : ℕ}
    (f : Fin N → Method (OpRet V) V) (c : Fin N → ℕ) (hCost : ℕ)
    (hc : ∀ i, (f i).Within (opFee hCost) (c i)) :
    (buildFinM f).Within (opFee hCost) (∑ i : Fin N, c i) := by
  unfold buildFinM
  refine (Method.Within.foldlM (R := OpRet V)
    (step := fun acc i => do
      let x ← f i
      pure (Function.update acc i x))
    (cost := c) ?_ (fun _ => default) (List.finRange N)).mono ?_
  · intro acc i
    refine (hc i).bind (m := 0) ?_
    intro x
    exact Method.within_pure _ _
  · rw [sum_finRange_map]

private lemma facM_spec (h t : ℝ) :
    ((facM h t).link exact).Ensures (fun z => z = fac h t) := by
  unfold facM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (mulM_spec h t).weaken ?_
  intro ht hht
  refine (constM_spec 1).weaken ?_
  intro one hone
  refine (addM_spec one ht).weaken ?_
  intro s hs
  refine (constM_spec 0).weaken ?_
  intro zero hzero
  refine (leM_spec s zero).weaken ?_
  intro nonpos hnonpos
  have hsval : s = 1 + h * t := by rw [hs, hone, hht]; norm_num
  by_cases hpos : 0 < 1 + h * t
  · have hle : ¬ (1 + h * t ≤ 0) := by linarith
    have hdec : decide (s ≤ zero) = false := by
      rw [hsval, hzero]; simp [hle]
    have hfac : fac h t = 1 + h * t := by unfold fac; rw [if_pos hpos]
    rw [hnonpos, hdec]
    simp only [Bool.false_eq_true, if_false]
    change s = fac h t
    rw [hsval, hfac]
  · have hle : 1 + h * t ≤ 0 := by linarith
    have hdec : decide (s ≤ zero) = true := by
      rw [hsval, hzero]; simp [hle]
    have hfac : fac h t = 1 := by unfold fac; rw [if_neg hpos]
    rw [hnonpos, hdec]
    simp only [if_true]
    change one = fac h t
    rw [hone, hfac]
    norm_num

private lemma facM_within {V : Type} (h t : V) (hCost : ℕ) :
    (facM h t).Within (opFee hCost) 5 := by
  unfold facM
  refine (mulM_within h t hCost).bind (m := 4) ?_
  intro ht
  refine (constM_within (V := V) 1 hCost).bind (m := 3) ?_
  intro one
  refine (addM_within one ht hCost).bind (m := 2) ?_
  intro s
  refine (constM_within (V := V) 0 hCost).bind (m := 1) ?_
  intro zero
  refine (leM_within s zero hCost).bind (m := 0) ?_
  intro nonpos
  split_ifs <;> exact Method.within_pure _ _

private lemma newCoordM_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (r : Fin (m + (m + J)) → ℝ) (idx : Fin (m + (m + J))) (val : ℝ) :
    ((newCoordM x r idx val).link exact).Ensures
      (fun z => z = val * fac x.h (r idx)) := by
  unfold newCoordM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (facM_spec x.h (r idx)).weaken ?_
  intro f hf
  refine (mulM_spec val f).weaken ?_
  intro z hz
  rw [hz, hf]

private lemma newCoordM_within {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (r : Fin (m + (m + J)) → V) (idx : Fin (m + (m + J))) (val : V) (hCost : ℕ) :
    (newCoordM x r idx val).Within (opFee hCost) 6 := by
  unfold newCoordM
  refine (facM_within x.h (r idx) hCost).bind (m := 1) ?_
  intro f
  exact (mulM_within val f hCost).mono (by omega)

private lemma mem_vertexCandidates_flow {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (k : Fin L) (e : Fin m) :
    (Fin.castAdd m e) ∈ vertexCandidates x k ↔
      (Fin.castAdd m (x.tail e) ∈ x.cuts k ∨ Fin.natAdd n e ∈ x.cuts k) := by
  constructor
  · intro h
    simp only [vertexCandidates, List.mem_flatMap] at h
    rcases h with ⟨u, hu, h'⟩
    by_cases hlt : u.val < n
    · simp only [hlt, dif_pos] at h'
      simp only [List.mem_flatMap] at h'
      rcases h' with ⟨e0, he0, hmem⟩
      have hparts : (Fin.castAdd m e) ∈
          ((if x.tail e0 = (⟨u.val, hlt⟩ : Fin n) then [Fin.castAdd m e0] else []) ++
           (if x.head e0 = (⟨u.val, hlt⟩ : Fin n) then [Fin.natAdd m e0] else [])) := hmem
      rw [List.mem_append] at hparts
      rcases hparts with hf | hs
      · split_ifs at hf with htail
        · simp only [List.mem_singleton] at hf
          have heq : e0 = e := by
            apply Fin.ext
            have := congrArg Fin.val hf
            simpa using this.symm
          subst e0
          left
          have htail' : x.tail e = (⟨u.val, hlt⟩ : Fin n) := htail
          have hu_eq : (Fin.castAdd m (⟨u.val, hlt⟩ : Fin n) : Fin (n + m)) = u := by
            apply Fin.ext; rfl
          rw [htail', hu_eq]
          exact hu
        · simp at hf
      · split_ifs at hs
        · simp only [List.mem_singleton] at hs
          have hv := congrArg Fin.val hs
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        · simp at hs
    · simp only [hlt, dif_neg, not_false_eq_true, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h'
      rcases h' with h1 | h2
      · have heval : e.val = u.val - n := by
          have := congrArg Fin.val h1
          simp only [Fin.val_castAdd] at this
          omega
        right
        have huval : u = Fin.natAdd n e := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          have hlt2 := u.isLt
          omega
        rw [← huval]
        exact hu
      · have := congrArg Fin.val h2
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
  · intro h
    rcases h with htail | hmid
    · simp only [vertexCandidates, List.mem_flatMap]
      refine ⟨Fin.castAdd m (x.tail e), htail, ?_⟩
      have hlt : (Fin.castAdd m (x.tail e) : Fin (n + m)).val < n := by
        simp only [Fin.val_castAdd]
        exact (x.tail e).isLt
      simp only [hlt, dif_pos]
      let v : Fin n := ⟨(x.tail e).val, hlt⟩
      have hv : v = x.tail e := by apply Fin.ext; rfl
      have heinc : e ∈ x.inc v := (hinc v e).mpr (by left; exact hv.symm)
      simp only [List.mem_flatMap]
      refine ⟨e, heinc, ?_⟩
      have htailv : x.tail e = v := hv.symm
      simp [htailv]
    · simp only [vertexCandidates, List.mem_flatMap]
      refine ⟨Fin.natAdd n e, hmid, ?_⟩
      have hnot : ¬ (Fin.natAdd n e : Fin (n + m)).val < n := by
        simp only [Fin.val_natAdd]
        omega
      simp only [hnot, dif_neg, not_false_eq_true]
      simp [List.mem_cons]

private lemma mem_vertexCandidates_slack {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (k : Fin L) (e : Fin m) :
    (Fin.natAdd m e) ∈ vertexCandidates x k ↔
      (Fin.castAdd m (x.head e) ∈ x.cuts k ∨ Fin.natAdd n e ∈ x.cuts k) := by
  constructor
  · intro h
    simp only [vertexCandidates, List.mem_flatMap] at h
    rcases h with ⟨u, hu, h'⟩
    by_cases hlt : u.val < n
    · simp only [hlt, dif_pos] at h'
      simp only [List.mem_flatMap] at h'
      rcases h' with ⟨e0, he0, hmem⟩
      have hparts : (Fin.natAdd m e) ∈
          ((if x.tail e0 = (⟨u.val, hlt⟩ : Fin n) then [Fin.castAdd m e0] else []) ++
           (if x.head e0 = (⟨u.val, hlt⟩ : Fin n) then [Fin.natAdd m e0] else [])) := hmem
      rw [List.mem_append] at hparts
      rcases hparts with hf | hs
      · split_ifs at hf
        · simp only [List.mem_singleton] at hf
          have hv := congrArg Fin.val hf
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        · simp at hf
      · split_ifs at hs with hhead
        · simp only [List.mem_singleton] at hs
          have heq : e0 = e := by
            apply Fin.ext
            have := congrArg Fin.val hs
            simpa using this.symm
          subst e0
          left
          have hhead' : x.head e = (⟨u.val, hlt⟩ : Fin n) := hhead
          have hu_eq : (Fin.castAdd m (⟨u.val, hlt⟩ : Fin n) : Fin (n + m)) = u := by
            apply Fin.ext; rfl
          rw [hhead', hu_eq]
          exact hu
        · simp at hs
    · simp only [hlt, dif_neg, not_false_eq_true, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at h'
      rcases h' with h1 | h2
      · have := congrArg Fin.val h1
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · have heval : e.val = u.val - n := by
          have := congrArg Fin.val h2
          simp only [Fin.val_natAdd] at this
          omega
        right
        have huval : u = Fin.natAdd n e := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          have hlt2 := u.isLt
          omega
        rw [← huval]
        exact hu
  · intro h
    rcases h with hhead | hmid
    · simp only [vertexCandidates, List.mem_flatMap]
      refine ⟨Fin.castAdd m (x.head e), hhead, ?_⟩
      have hlt : (Fin.castAdd m (x.head e) : Fin (n + m)).val < n := by
        simp only [Fin.val_castAdd]
        exact (x.head e).isLt
      simp only [hlt, dif_pos]
      let v : Fin n := ⟨(x.head e).val, hlt⟩
      have hv : v = x.head e := by apply Fin.ext; rfl
      have heinc : e ∈ x.inc v := (hinc v e).mpr (by right; exact hv.symm)
      simp only [List.mem_flatMap]
      refine ⟨e, heinc, ?_⟩
      have hheadv : x.head e = v := hv.symm
      simp [hheadv, List.mem_append]
    · simp only [vertexCandidates, List.mem_flatMap]
      refine ⟨Fin.natAdd n e, hmid, ?_⟩
      have hnot : ¬ (Fin.natAdd n e : Fin (n + m)).val < n := by
        simp only [Fin.val_natAdd]
        omega
      simp only [hnot, dif_neg, not_false_eq_true]
      simp [List.mem_cons]

private lemma splitTail_flow {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin m) : splitTail x (Fin.castAdd m e) = Fin.castAdd m (x.tail e) := by
  unfold splitTail
  have h : (Fin.castAdd m e : Fin (m + m)).val < m := by simp
  simp [h]

private lemma splitTail_slack {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin m) : splitTail x (Fin.natAdd m e) = Fin.castAdd m (x.head e) := by
  unfold splitTail
  have h : ¬ (Fin.natAdd m e : Fin (m + m)).val < m := by simp
  simp [h]

private lemma halfEdge_flow {m : ℕ} (e : Fin m) : halfEdge (Fin.castAdd m e) = e := by
  unfold halfEdge
  have h : (Fin.castAdd m e : Fin (m + m)).val < m := by simp
  simp [h]

private lemma halfEdge_slack {m : ℕ} (e : Fin m) : halfEdge (Fin.natAdd m e) = e := by
  unfold halfEdge
  have h : ¬ (Fin.natAdd m e : Fin (m + m)).val < m := by simp
  simp [h, Fin.ext_iff]

private lemma splitHead_flow {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin m) : splitHead x (Fin.castAdd m e) = Fin.natAdd n e := by
  unfold splitHead
  rw [halfEdge_flow]

private lemma splitHead_slack {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin m) : splitHead x (Fin.natAdd m e) = Fin.natAdd n e := by
  unfold splitHead
  rw [halfEdge_slack]

private lemma mem_cutEvents {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (k : Fin L) (e : Fin (m + m)) :
    e ∈ cutEvents x k ↔ splitCrosses x k e = true := by
  induction e using Fin.addCases with
  | left e =>
      have hcand := mem_vertexCandidates_flow x hinc k e
      have ht := splitTail_flow x e
      have hh := splitHead_flow x e
      have hsc : splitCrosses x k (Fin.castAdd m e) =
          (decide (Fin.castAdd m (x.tail e) ∈ x.cuts k) !=
           decide (Fin.natAdd n e ∈ x.cuts k)) := by
        unfold splitCrosses memCut
        rw [ht, hh]
      rw [hsc]
      by_cases hA : Fin.castAdd m (x.tail e) ∈ x.cuts k <;>
        by_cases hB : Fin.natAdd n e ∈ x.cuts k <;>
        simp_all [cutEvents, List.mem_filter, splitCrosses, memCut, ht, hh]
  | right e =>
      have hcand := mem_vertexCandidates_slack x hinc k e
      have ht := splitTail_slack x e
      have hh := splitHead_slack x e
      have hsc : splitCrosses x k (Fin.natAdd m e) =
          (decide (Fin.castAdd m (x.head e) ∈ x.cuts k) !=
           decide (Fin.natAdd n e ∈ x.cuts k)) := by
        unfold splitCrosses memCut
        rw [ht, hh]
      rw [hsc]
      by_cases hA : Fin.castAdd m (x.head e) ∈ x.cuts k <;>
        by_cases hB : Fin.natAdd n e ∈ x.cuts k <;>
        simp_all [cutEvents, List.mem_filter, splitCrosses, memCut, ht, hh]

private lemma cutEvents_nodup {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : (cutEvents x k).Nodup :=
  (List.nodup_finRange (m + m)).filter _

private lemma weightHalf_eq_splitWeights (I : BlockInstance) {L K : ℕ}
    (X : I.Coord → ℝ) (x : IpmIn ℝ I.n I.m I.J L K)
    (hflow : x.flow = I.flowOf X) (hslack : x.slack = I.slackOf X)
    (e : Fin (I.m + I.m)) :
    weightHalf x e = splitWeights I X e := by
  induction e using Fin.addCases with
  | left e =>
      have h : (Fin.castAdd I.m e : Fin (I.m + I.m)).val < I.m := by simp
      unfold weightHalf splitWeights
      simp only [h, dif_pos, Fin.addCases_left, Fin.eta]
      exact congrFun hflow e
  | right e =>
      have h : ¬ (Fin.natAdd I.m e : Fin (I.m + I.m)).val < I.m := by simp
      unfold weightHalf splitWeights
      simp only [h, dif_neg, not_false_eq_true, Fin.addCases_right]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta]
      exact congrFun hslack e

private lemma splitTail_eq_splitGraph (I : BlockInstance) {L K : ℕ}
    (X : I.Coord → ℝ) (x : IpmIn ℝ I.n I.m I.J L K)
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (e : Fin (I.m + I.m)) :
    splitTail x e = (splitGraph I.G).tail e := by
  induction e using Fin.addCases with
  | left e =>
      have h := splitTail_flow x e
      rw [h]
      simp [splitGraph, htail]
  | right e =>
      have h := splitTail_slack x e
      rw [h, hhead]
      simp only [splitGraph, Fin.addCases_right]

private lemma splitHead_eq_splitGraph (I : BlockInstance) {L K : ℕ}
    (X : I.Coord → ℝ) (x : IpmIn ℝ I.n I.m I.J L K)
    (e : Fin (I.m + I.m)) :
    splitHead x e = (splitGraph I.G).head e := by
  induction e using Fin.addCases with
  | left e =>
      have h := splitHead_flow x e
      rw [h]
      simp [splitGraph]
  | right e =>
      have h := splitHead_slack x e
      rw [h]
      simp only [splitGraph, Fin.addCases_right]

private lemma splitCrosses_iff_crosses (I : BlockInstance)
    (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length K)
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ k : Fin 𝒞.length, (x.cuts k).toFinset = 𝒞[k])
    (k : Fin 𝒞.length) (e : Fin (I.m + I.m)) :
    splitCrosses x k e = true ↔ (splitGraph I.G).Crosses (𝒞[k]) e := by
  have hsT := splitTail_eq_splitGraph I X x htail hhead e
  have hsH := splitHead_eq_splitGraph I X x e
  have hmem : ∀ u : Fin (I.n + I.m), u ∈ x.cuts k ↔ u ∈ 𝒞[k] := by
    intro u
    have h := List.mem_toFinset (l := x.cuts k) (a := u)
    rw [hcuts k] at h
    exact h.symm
  have hdec : ∀ u : Fin (I.n + I.m),
      decide (u ∈ x.cuts k) = decide (u ∈ 𝒞[k]) := by
    intro u
    by_cases hu : u ∈ x.cuts k
    · have hu' : u ∈ 𝒞[k] := (hmem u).mp hu
      rw [decide_eq_true hu, decide_eq_true hu']
    · have hu' : u ∉ 𝒞[k] := fun h => hu ((hmem u).mpr h)
      rw [decide_eq_false hu, decide_eq_false hu']
  unfold splitCrosses memCut
  rw [hsT, hsH, hdec ((splitGraph I.G).tail e), hdec ((splitGraph I.G).head e)]
  by_cases ht : (splitGraph I.G).tail e ∈ 𝒞[k] <;>
    by_cases hh : (splitGraph I.G).head e ∈ 𝒞[k]
  · rw [decide_eq_true ht, decide_eq_true hh]
    simp only [Digraph.Crosses, ht, hh, not_true_eq_false, and_false, or_false]
    simp
  · rw [decide_eq_true ht, decide_eq_false hh]
    simp only [Digraph.Crosses, ht, hh, not_false_eq_true, not_true_eq_false, and_true,
      false_and, true_and, and_false, or_false]
    simp
  · rw [decide_eq_false ht, decide_eq_true hh]
    simp only [Digraph.Crosses, ht, hh, not_false_eq_true, not_true_eq_false, and_true,
      false_and, true_and, and_false, or_false, false_or]
    simp
  · rw [decide_eq_false ht, decide_eq_false hh]
    simp only [Digraph.Crosses, ht, hh, not_false_eq_true, not_true_eq_false, and_true,
      false_and, true_and, and_false, or_false, false_or]
    simp

private lemma sum_cutEvents_weight (I : BlockInstance)
    (X : I.Coord → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hflow : x.flow = I.flowOf X) (hslack : x.slack = I.slackOf X)
    (hcuts : ∀ k : Fin 𝒞.length, (x.cuts k).toFinset = 𝒞[k])
    (k : Fin 𝒞.length) :
    ((cutEvents x k).map (weightHalf x)).sum =
      ∑ e : Fin (I.m + I.m),
        if (splitGraph I.G).Crosses (𝒞[k]) e then splitWeights I X e else 0 := by
  have hnod := cutEvents_nodup x k
  have hto : (cutEvents x k).toFinset =
      Finset.univ.filter (fun e : Fin (I.m + I.m) =>
        (splitGraph I.G).Crosses (𝒞[k]) e) := by
    ext e
    rw [List.mem_toFinset, mem_cutEvents x hinc k e,
      splitCrosses_iff_crosses I X 𝒞 x htail hhead hcuts k e]
    simp
  rw [← List.sum_toFinset _ hnod, hto]
  simp_rw [weightHalf_eq_splitWeights I X x hflow hslack]
  rw [Finset.sum_filter]

private lemma termsFor_append {V α : Type} [DecidableEq α] {L : ℕ}
    (l₁ l₂ : List (α × Fin L)) (q : Fin L → V) (a : α) :
    termsFor (l₁ ++ l₂) q a = termsFor l₁ q a ++ termsFor l₂ q a := by
  induction l₁ with
  | nil => simp [termsFor]
  | cons p ps ih =>
      simp only [List.cons_append, termsFor, List.filterMap_cons]
      split_ifs <;> simp [ih]

private lemma sum_termsFor_flatMap {α β : Type} [DecidableEq α] {L : ℕ}
    (ks : List β) (f : β → List α) (idx : β → Fin L) (q : Fin L → ℝ) (a : α) :
    (termsFor (ks.flatMap fun b => (f b).map fun x => (x, idx b)) q a).sum
      = (ks.map fun b => (termsFor ((f b).map fun x => (x, idx b)) q a).sum).sum := by
  induction ks with
  | nil => simp [termsFor]
  | cons b bs ih =>
      rw [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [termsFor_append, List.sum_append, ih]

private lemma sum_termsFor_map_fin {α : Type} [DecidableEq α] {L : ℕ}
    (l : List α) (hnd : l.Nodup) (idx : Fin L) (q : Fin L → ℝ) (a : α) :
    (termsFor (l.map fun x => (x, idx)) q a).sum = if a ∈ l then q idx else 0 := by
  induction l with
  | nil => simp [termsFor]
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      change (List.filterMap (fun p : α × Fin L => if p.1 = a then some (q p.2) else none)
        ((x, idx) :: (xs.map fun y => (y, idx)))).sum = _
      rw [List.filterMap_cons]
      by_cases hxa : x = a
      · subst hxa
        have hxnot : x ∉ xs := hnd.1
        have hzero : (termsFor (xs.map fun y => (y, idx)) q x).sum = 0 := by
          rw [ih']
          simp [hxnot]
        simp only [if_pos rfl, List.sum_cons, List.mem_cons, true_or, if_true]
        rw [show List.filterMap (fun p : α × Fin L => if p.1 = x then some (q p.2) else none)
              (xs.map fun y => (y, idx)) = termsFor (xs.map fun y => (y, idx)) q x from rfl,
            hzero, add_zero]
      · have hne : ¬ ((x, idx) : α × Fin L).1 = a := hxa
        have hax : a ≠ x := fun h => hxa h.symm
        simp only [hne, if_false, List.mem_cons, hxa, hax, false_or]
        rw [show List.filterMap (fun p : α × Fin L => if p.1 = a then some (q p.2) else none)
              (xs.map fun y => (y, idx)) = termsFor (xs.map fun y => (y, idx)) q a from rfl, ih']

private lemma sum_termsFor_flatMap_finRange {α : Type} [DecidableEq α] {L : ℕ}
    (f : Fin L → List α) (hf : ∀ k, (f k).Nodup) (q : Fin L → ℝ) (a : α) :
    (termsFor ((List.finRange L).flatMap fun k => (f k).map fun x => (x, k)) q a).sum
      = ∑ k : Fin L, if a ∈ f k then q k else 0 := by
  rw [sum_termsFor_flatMap]
  have hmap : (List.finRange L).map
      (fun k => (termsFor ((f k).map fun x => (x, k)) q a).sum)
      = (List.finRange L).map (fun k => if a ∈ f k then q k else 0) := by
    apply List.map_congr_left
    intro k _
    exact sum_termsFor_map_fin (f k) (hf k) k q a
  rw [hmap]
  rw [← List.sum_toFinset _ (List.nodup_finRange L)]
  simp

private lemma origMembers_mem {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (w : Fin n) :
    w ∈ origMembers x k ↔ Fin.castAdd m w ∈ x.cuts k := by
  unfold origMembers
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, hsome⟩
    by_cases h : u.val < n
    · simp only [h, dif_pos] at hsome
      have heq : (⟨u.val, h⟩ : Fin n) = w := Option.some.inj hsome
      have hval : u.val = w.val := by
        have := congrArg Fin.val heq
        simpa using this
      have huw : u = Fin.castAdd m w := by
        apply Fin.ext
        simp only [Fin.val_castAdd]
        exact hval
      rw [← huw]
      exact hu
    · simp [h] at hsome
  · intro hu
    refine ⟨Fin.castAdd m w, hu, ?_⟩
    have h : (Fin.castAdd m w : Fin (n + m)).val < n := by simp
    simp [h]

private lemma origMembers_nodup {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (hnd : (x.cuts k).Nodup) : (origMembers x k).Nodup := by
  unfold origMembers
  refine List.Nodup.filterMap ?_ hnd
  intro a a' b hb hb'
  by_cases ha : a.val < n
  · by_cases ha' : a'.val < n
    · simp only [ha, dif_pos] at hb
      simp only [ha', dif_pos] at hb'
      have h1 : (⟨a.val, ha⟩ : Fin n) = b := Option.some.inj hb
      have h2 : (⟨a'.val, ha'⟩ : Fin n) = b := Option.some.inj hb'
      have hval : a.val = a'.val := by
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp only [Fin.val_mk] at hv1 hv2
        omega
      exact Fin.ext hval
    · simp only [ha', dif_neg, not_false_eq_true] at hb'
      simp at hb'
  · simp only [ha, dif_neg, not_false_eq_true] at hb
    simp at hb

private lemma slackPosEdges_nodup {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : (slackPosEdges x k).Nodup := by
  unfold slackPosEdges
  refine List.Nodup.filterMap ?_ (cutEvents_nodup x k)
  intro a a' e ha ha'
  by_cases ha_m : a.val < m
  · simp [ha_m] at ha
  · by_cases ha'_m : a'.val < m
    · simp [ha'_m] at ha'
    · simp only [ha_m, dif_neg, not_false_eq_true] at ha
      simp only [ha'_m, dif_neg, not_false_eq_true] at ha'
      by_cases hm : memCut x k (Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m))
      · simp only [hm, if_true] at ha
        by_cases hm' : memCut x k (Fin.natAdd n (⟨a'.val - m, by omega⟩ : Fin m))
        · simp only [hm', if_true] at ha'
          have h1 : a.val - m = e.val := by
            have := congrArg Fin.val (Option.some.inj ha)
            simpa using this
          have h2 : a'.val - m = e.val := by
            have := congrArg Fin.val (Option.some.inj ha')
            simpa using this
          have hval : a.val = a'.val := by omega
          exact Fin.ext hval
        · simp only [hm', if_false] at ha'
          simp at ha'
      · simp only [hm, if_false] at ha
        simp at ha

private lemma slackNegEdges_nodup {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) : (slackNegEdges x k).Nodup := by
  unfold slackNegEdges
  refine List.Nodup.filterMap ?_ (cutEvents_nodup x k)
  intro a a' e ha ha'
  by_cases ha_m : a.val < m
  · simp [ha_m] at ha
  · by_cases ha'_m : a'.val < m
    · simp [ha'_m] at ha'
    · simp only [ha_m, dif_neg, not_false_eq_true] at ha
      simp only [ha'_m, dif_neg, not_false_eq_true] at ha'
      by_cases hm : memCut x k (Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m))
      · simp only [hm, if_true] at ha
        simp at ha
      · simp only [hm, if_false] at ha
        by_cases hm' : memCut x k (Fin.natAdd n (⟨a'.val - m, by omega⟩ : Fin m))
        · simp only [hm', if_true] at ha'
          simp at ha'
        · simp only [hm', if_false] at ha'
          have h1 : a.val - m = e.val := by
            have := congrArg Fin.val (Option.some.inj ha)
            simpa using this
          have h2 : a'.val - m = e.val := by
            have := congrArg Fin.val (Option.some.inj ha')
            simpa using this
          have hval : a.val = a'.val := by omega
          exact Fin.ext hval

private lemma mem_cuts_iff_get {V : Type} {n m J K : ℕ}
    (𝒞 : List (Finset (Fin (n + m))))
    (x : IpmIn V n m J 𝒞.length K)
    (hcuts : ∀ k : Fin 𝒞.length, (x.cuts k).toFinset = 𝒞[k])
    (k : Fin 𝒞.length) (u : Fin (n + m)) :
    u ∈ x.cuts k ↔ u ∈ 𝒞[k] := by
  have h := List.mem_toFinset (l := x.cuts k) (a := u)
  rw [hcuts k] at h
  exact h.symm

private lemma mem_slackPosEdges {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (e : Fin m) :
    e ∈ slackPosEdges x k ↔
      Fin.natAdd m e ∈ cutEvents x k ∧ Fin.natAdd n e ∈ x.cuts k := by
  unfold slackPosEdges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hsome⟩
    by_cases ha_m : a.val < m
    · simp [ha_m] at hsome
    · simp only [ha_m, dif_neg, not_false_eq_true] at hsome
      by_cases hm : memCut x k (Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m))
      · simp only [hm, if_true] at hsome
        have heq : (⟨a.val - m, by omega⟩ : Fin m) = e := Option.some.inj hsome
        have hval : a.val = (Fin.natAdd m e).val := by
          have := congrArg Fin.val heq
          simp only [Fin.val_mk] at this
          simp only [Fin.val_natAdd]
          omega
        have hae : a = Fin.natAdd m e := Fin.ext hval
        rw [hae] at ha
        have hmid' : Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m) ∈ x.cuts k := by
          simpa [memCut] using hm
        have hmid_eq : Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m) = Fin.natAdd n e := by
          rw [heq]
        refine ⟨ha, ?_⟩
        rw [← hmid_eq]
        exact hmid'
      · simp only [hm, if_false] at hsome
        simp at hsome
  · rintro ⟨hce, hmid⟩
    refine ⟨Fin.natAdd m e, hce, ?_⟩
    have hnot : ¬ (Fin.natAdd m e : Fin (m + m)).val < m := by simp
    simp only [hnot, dif_neg, not_false_eq_true]
    have he' : (⟨(Fin.natAdd m e).val - m, by omega⟩ : Fin m) = e := by
      apply Fin.ext
      simp only [Fin.val_mk, Fin.val_natAdd]
      omega
    have hm : memCut x k (Fin.natAdd n (⟨(Fin.natAdd m e).val - m, by omega⟩ : Fin m)) =
        true := by
      simpa [memCut, he'] using hmid
    rw [he'] at hm
    simp [hm]

private lemma mem_slackNegEdges {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (e : Fin m) :
    e ∈ slackNegEdges x k ↔
      Fin.natAdd m e ∈ cutEvents x k ∧ Fin.natAdd n e ∉ x.cuts k := by
  unfold slackNegEdges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hsome⟩
    by_cases ha_m : a.val < m
    · simp [ha_m] at hsome
    · simp only [ha_m, dif_neg, not_false_eq_true] at hsome
      by_cases hm : memCut x k (Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m))
      · simp only [hm, if_true] at hsome
        simp at hsome
      · simp only [hm, if_false] at hsome
        have heq : (⟨a.val - m, by omega⟩ : Fin m) = e := Option.some.inj hsome
        have hval : a.val = (Fin.natAdd m e).val := by
          have := congrArg Fin.val heq
          simp only [Fin.val_mk] at this
          simp only [Fin.val_natAdd]
          omega
        have hae : a = Fin.natAdd m e := Fin.ext hval
        rw [hae] at ha
        have hmid' : Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m) ∉ x.cuts k := by
          simpa [memCut] using hm
        have hmid_eq : Fin.natAdd n (⟨a.val - m, by omega⟩ : Fin m) = Fin.natAdd n e := by
          rw [heq]
        refine ⟨ha, ?_⟩
        rwa [← hmid_eq]
  · rintro ⟨hce, hmid⟩
    refine ⟨Fin.natAdd m e, hce, ?_⟩
    have hnot : ¬ (Fin.natAdd m e : Fin (m + m)).val < m := by simp
    simp only [hnot, dif_neg, not_false_eq_true]
    have he' : (⟨(Fin.natAdd m e).val - m, by omega⟩ : Fin m) = e := by
      apply Fin.ext
      simp only [Fin.val_mk, Fin.val_natAdd]
      omega
    have hm : memCut x k (Fin.natAdd n (⟨(Fin.natAdd m e).val - m, by omega⟩ : Fin m)) =
        false := by
      have hnc : Fin.natAdd n e ∉ x.cuts k := hmid
      have : Fin.natAdd n (⟨(Fin.natAdd m e).val - m, by omega⟩ : Fin m) =
          Fin.natAdd n e := by rw [he']
      rw [this]
      simp [memCut, hnc]
    rw [he'] at hm
    simp [hm]

private lemma slackPosEdges_iff_contrib (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (k : Fin 𝒞.length) (e : Fin I.m) :
    e ∈ slackPosEdges x k ↔
      (Fin.castAdd I.m (I.G.head e) ∉ 𝒞[k] ∧ Fin.natAdd I.n e ∈ 𝒞[k]) := by
  rw [mem_slackPosEdges]
  have hmem := mem_cuts_iff_get 𝒞 x hcuts
  constructor
  · rintro ⟨hce, hmid⟩
    have hsc := (mem_cutEvents x hinc k (Fin.natAdd I.m e)).mp hce
    have hcr :=
      (splitCrosses_iff_crosses I X 𝒞 x htail hhead hcuts k (Fin.natAdd I.m e)).mp hsc
    have hmidS := (hmem k (Fin.natAdd I.n e)).mp hmid
    simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right] at hcr
    rcases hcr with ⟨hheadS, hmidNot⟩ | ⟨hheadNot, _⟩
    · exact absurd hmidS hmidNot
    · exact ⟨hheadNot, hmidS⟩
  · rintro ⟨hheadNot, hmidS⟩
    refine ⟨?_, (hmem k (Fin.natAdd I.n e)).mpr hmidS⟩
    exact (mem_cutEvents x hinc k (Fin.natAdd I.m e)).mpr
      ((splitCrosses_iff_crosses I X 𝒞 x htail hhead hcuts k (Fin.natAdd I.m e)).mpr (by
        simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
        exact Or.inr ⟨hheadNot, hmidS⟩))

private lemma slackNegEdges_iff_contrib (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (k : Fin 𝒞.length) (e : Fin I.m) :
    e ∈ slackNegEdges x k ↔
      (Fin.castAdd I.m (I.G.head e) ∈ 𝒞[k] ∧ Fin.natAdd I.n e ∉ 𝒞[k]) := by
  rw [mem_slackNegEdges]
  have hmem := mem_cuts_iff_get 𝒞 x hcuts
  constructor
  · rintro ⟨hce, hmid⟩
    have hsc := (mem_cutEvents x hinc k (Fin.natAdd I.m e)).mp hce
    have hcr :=
      (splitCrosses_iff_crosses I X 𝒞 x htail hhead hcuts k (Fin.natAdd I.m e)).mp hsc
    have hmidNotCuts : Fin.natAdd I.n e ∉ x.cuts k := hmid
    simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right] at hcr
    rcases hcr with ⟨hheadS, hmidNot⟩ | ⟨_, hmidS⟩
    · exact ⟨hheadS, hmidNot⟩
    · exact absurd ((hmem k (Fin.natAdd I.n e)).mpr hmidS) hmidNotCuts
  · rintro ⟨hheadS, hmidNotS⟩
    have hmidNot : Fin.natAdd I.n e ∉ x.cuts k := by
      intro h
      exact hmidNotS ((hmem k (Fin.natAdd I.n e)).mp h)
    refine ⟨?_, hmidNot⟩
    exact (mem_cutEvents x hinc k (Fin.natAdd I.m e)).mpr
      ((splitCrosses_iff_crosses I X 𝒞 x htail hhead hcuts k (Fin.natAdd I.m e)).mpr (by
        simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
        exact Or.inl ⟨hheadS, hmidNotS⟩))

private lemma sum_termsFor_balancePairs (I : BlockInstance)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hnod : ∀ k, (x.cuts k).Nodup)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (q : Fin 𝒞.length → ℝ) (w : Fin I.n) :
    (termsFor (balancePairs x) q w).sum =
      ∑ k : Fin 𝒞.length, if Fin.castAdd I.m w ∈ 𝒞[k] then q k else 0 := by
  unfold balancePairs
  rw [sum_termsFor_flatMap_finRange (f := fun k => origMembers x k)
      (hf := fun k => origMembers_nodup x k (hnod k))]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hw : Fin.castAdd I.m w ∈ 𝒞[k]
  · have hw' : Fin.castAdd I.m w ∈ x.cuts k := (mem_cuts_iff_get 𝒞 x hcuts k _).mpr hw
    have hwm : w ∈ origMembers x k := (origMembers_mem x k w).mpr hw'
    rw [if_pos hwm, if_pos hw]
  · have hw' : Fin.castAdd I.m w ∉ x.cuts k := by
      intro h
      exact hw ((mem_cuts_iff_get 𝒞 x hcuts k _).mp h)
    have hwm : w ∉ origMembers x k := by
      intro h
      exact hw' ((origMembers_mem x k w).mp h)
    rw [if_neg hwm, if_neg hw]

private lemma sum_termsFor_capPairsPos (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (q : Fin 𝒞.length → ℝ) (e : Fin I.m) :
    (termsFor (capPairsPos x) q e).sum =
      ∑ k : Fin 𝒞.length,
        if (Fin.castAdd I.m (I.G.head e) ∉ 𝒞[k] ∧ Fin.natAdd I.n e ∈ 𝒞[k])
        then q k else 0 := by
  unfold capPairsPos
  rw [sum_termsFor_flatMap_finRange (f := fun k => slackPosEdges x k)
      (hf := fun k => slackPosEdges_nodup x k)]
  apply Finset.sum_congr rfl
  intro k _
  have hiff := slackPosEdges_iff_contrib I X 𝒞 x hinc htail hhead hcuts k e
  by_cases hc : (Fin.castAdd I.m (I.G.head e) ∉ 𝒞[k] ∧ Fin.natAdd I.n e ∈ 𝒞[k])
  · have hm : e ∈ slackPosEdges x k := hiff.mpr hc
    rw [if_pos hm, if_pos hc]
  · have hm : e ∉ slackPosEdges x k := fun h => hc (hiff.mp h)
    rw [if_neg hm, if_neg hc]

private lemma sum_termsFor_capPairsNeg (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (q : Fin 𝒞.length → ℝ) (e : Fin I.m) :
    (termsFor (capPairsNeg x) q e).sum =
      ∑ k : Fin 𝒞.length,
        if (Fin.castAdd I.m (I.G.head e) ∈ 𝒞[k] ∧ Fin.natAdd I.n e ∉ 𝒞[k])
        then q k else 0 := by
  unfold capPairsNeg
  rw [sum_termsFor_flatMap_finRange (f := fun k => slackNegEdges x k)
      (hf := fun k => slackNegEdges_nodup x k)]
  apply Finset.sum_congr rfl
  intro k _
  have hiff := slackNegEdges_iff_contrib I X 𝒞 x hinc htail hhead hcuts k e
  by_cases hc : (Fin.castAdd I.m (I.G.head e) ∈ 𝒞[k] ∧ Fin.natAdd I.n e ∉ 𝒞[k])
  · have hm : e ∈ slackNegEdges x k := hiff.mpr hc
    rw [if_pos hm, if_pos hc]
  · have hm : e ∉ slackNegEdges x k := fun h => hc (hiff.mp h)
    rw [if_neg hm, if_neg hc]

private lemma movedPrices_balance_row (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (v : Fin (𝒞.length + I.J) → ℝ) (q : Fin 𝒞.length → ℝ)
    (hq : ∀ k, q k = v (priceIndex 𝒞.length I.J (.inl k)) /
      (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k))
    (w : Fin I.n) :
    (∑ k : Fin 𝒞.length ⊕ Fin I.J,
        v (numP I 𝒞.length k) * colQ I X 𝒞 k (.inl w)) =
      ∑ k : Fin 𝒞.length, if Fin.castAdd I.m w ∈ 𝒞.get k then q k else 0 := by
  rw [Fintype.sum_sum_type]
  have hload : (∑ j : Fin I.J,
      v (numP I 𝒞.length (.inr j)) * colQ I X 𝒞 (.inr j) (.inl w)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [colQ, priceOf, loadPrice]
  rw [hload, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [numP_eq_priceIndex]
  have hqk := hq k
  by_cases hw : Fin.castAdd I.m w ∈ 𝒞.get k
  · simp only [colQ, priceOf, ind, hw, if_true]
    rw [hqk]
    ring
  · simp only [colQ, priceOf, ind, hw, if_false, zero_div, mul_zero]

private lemma movedPrices_cap_row (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (v : Fin (𝒞.length + I.J) → ℝ) (q : Fin 𝒞.length → ℝ)
    (hq : ∀ k, q k = v (priceIndex 𝒞.length I.J (.inl k)) /
      (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k))
    (e : Fin I.m) :
    (∑ k : Fin 𝒞.length ⊕ Fin I.J,
        v (numP I 𝒞.length k) * colQ I X 𝒞 k (.inr (.inl e))) =
      ∑ k : Fin 𝒞.length,
        ((if (Fin.castAdd I.m (I.G.head e) ∉ 𝒞.get k ∧
              Fin.natAdd I.n e ∈ 𝒞.get k) then q k else 0) -
          (if (Fin.castAdd I.m (I.G.head e) ∈ 𝒞.get k ∧
              Fin.natAdd I.n e ∉ 𝒞.get k) then q k else 0)) := by
  rw [Fintype.sum_sum_type]
  have hload : (∑ j : Fin I.J,
      v (numP I 𝒞.length (.inr j)) * colQ I X 𝒞 (.inr j) (.inr (.inl e))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [colQ, priceOf, loadPrice]
  rw [hload, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [numP_eq_priceIndex]
  have hqk := hq k
  by_cases hm : Fin.natAdd I.n e ∈ 𝒞.get k <;>
    by_cases hh : Fin.castAdd I.m (I.G.head e) ∈ 𝒞.get k
  · simp only [colQ, priceOf, ind, hm, hh, if_true, if_false,
      not_true_eq_false, not_false_eq_true, and_false, false_and, and_true, true_and,
      zero_div, sub_zero]
    ring
  · simp only [colQ, priceOf, ind, hm, hh, if_true, if_false,
      not_true_eq_false, not_false_eq_true, and_false, false_and, and_true, true_and,
      zero_div, sub_zero]
    ring_nf
    rw [← div_eq_mul_inv, ← hqk]
  · simp only [colQ, priceOf, ind, hm, hh, if_true, if_false,
      not_true_eq_false, not_false_eq_true, and_false, false_and, and_true, true_and,
      zero_div, sub_zero]
    ring_nf
    rw [← div_eq_mul_inv, ← hqk]
  · simp only [colQ, priceOf, ind, hm, hh, if_true, if_false,
      not_true_eq_false, not_false_eq_true, and_false, false_and, and_true, true_and,
      zero_div, sub_zero]
    ring

private lemma movedPrices_load_row (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (v : Fin (𝒞.length + I.J) → ℝ) (j : Fin I.J) :
    (∑ k : Fin 𝒞.length ⊕ Fin I.J,
        v (numP I 𝒞.length k) * colQ I X 𝒞 k (.inr (.inr j))) =
      v (numP I 𝒞.length (.inr j)) / (4 * I.loadOf X j) := by
  rw [Fintype.sum_sum_type]
  have hcut : (∑ k : Fin 𝒞.length,
      v (numP I 𝒞.length (.inl k)) * colQ I X 𝒞 (.inl k) (.inr (.inr j))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [colQ, priceOf]
  rw [hcut, zero_add]
  rw [Finset.sum_eq_single j]
  · rw [numP_eq_priceIndex]
    simp only [colQ, loadPrice, if_true]
    ring
  · intro j' _ hbj
    have hne : j ≠ j' := fun h => hbj h.symm
    simp only [colQ, loadPrice, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h


private lemma processCut_spec (I : BlockInstance) (X : I.Coord → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m))))
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (htail : x.tail = I.G.tail) (hhead : x.head = I.G.head)
    (hflow : x.flow = I.flowOf X) (hslack : x.slack = I.slackOf X)
    (hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k])
    (v : Fin (𝒞.length + I.J) → ℝ) (k : Fin 𝒞.length) :
    ((processCut x v k).link exact).Ensures
      (fun z => z = v (priceIndex 𝒞.length I.J (.inl k)) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞[k])) := by
  by_cases hnil : x.cuts k = []
  · have hCempty : 𝒞[k] = ∅ := by
      have h := hcuts k
      rw [hnil] at h
      simpa using h.symm
    have hb0 : (splitGraph I.G).boundary (splitWeights I X) (𝒞[k]) = 0 := by
      rw [hCempty]
      unfold Digraph.boundary
      simp [Digraph.Crosses]
    have hpc : processCut x v k = pure (default : ℝ) := by
      unfold processCut
      rw [hnil]
    rw [hpc]
    change (default : ℝ) = v (priceIndex 𝒞.length I.J (.inl k)) /
      (splitGraph I.G).boundary (splitWeights I X) (𝒞[k])
    have hdefault : (default : ℝ) = 0 := rfl
    rw [hdefault, hb0]
    simp
  · cases hcl : x.cuts k with
    | nil => exact absurd hcl hnil
    | cons u us =>
      unfold processCut
      rw [hcl]
      simp only [Method.link_bind, Method.ensures_bind]
      refine (sumListM_spec ((cutEvents x k).map (weightHalf x))).weaken ?_
      intro W hW
      refine (divM_spec (v (priceIndex 𝒞.length I.J (.inl k))) W).weaken ?_
      intro z hz
      rw [hz, hW, sum_cutEvents_weight I X 𝒞 x hinc htail hhead hflow hslack hcuts k]
      rfl

private lemma yBalEntry_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (q : Fin L → ℝ) (ah : ℝ) (w : Fin n) :
    ((do
        let s ← sumListM (termsFor (balancePairs x) q w)
        let t ← mulM ah s
        addM (x.yBal w) t).link exact).Ensures
      (fun z => z = x.yBal w + ah * (termsFor (balancePairs x) q w).sum) := by
  simp only [Method.link_bind, Method.ensures_bind]
  refine (sumListM_spec (termsFor (balancePairs x) q w)).weaken ?_
  intro s hs
  refine (mulM_spec ah s).weaken ?_
  intro t ht
  refine (addM_spec (x.yBal w) t).weaken ?_
  intro z hz
  rw [hz, ht, hs]

private lemma yCapEntry_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (q : Fin L → ℝ) (ah : ℝ) (e : Fin m) :
    ((do
        let sp ← sumListM (termsFor (capPairsPos x) q e)
        let sn ← sumListM (termsFor (capPairsNeg x) q e)
        let diff ← subM sp sn
        let t ← mulM ah diff
        addM (x.yCap e) t).link exact).Ensures
      (fun z => z = x.yCap e + ah *
        ((termsFor (capPairsPos x) q e).sum - (termsFor (capPairsNeg x) q e).sum)) := by
  simp only [Method.link_bind, Method.ensures_bind]
  refine (sumListM_spec (termsFor (capPairsPos x) q e)).weaken ?_
  intro sp hsp
  refine (sumListM_spec (termsFor (capPairsNeg x) q e)).weaken ?_
  intro sn hsn
  refine (subM_spec sp sn).weaken ?_
  intro diff hdiff
  refine (mulM_spec ah diff).weaken ?_
  intro t ht
  refine (addM_spec (x.yCap e) t).weaken ?_
  intro z hz
  rw [hz, ht, hdiff, hsp, hsn]

private lemma yLoadEntry_spec {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (v : Fin (L + J) → ℝ) (ah four : ℝ) (j : Fin J) :
    ((do
        let vload := v (priceIndex L J (.inr j))
        let den ← mulM four (x.load j)
        let ql ← divM vload den
        let t ← mulM ah ql
        addM (x.yLoad j) t).link exact).Ensures
      (fun z => z = x.yLoad j +
        ah * (v (priceIndex L J (.inr j)) / (four * x.load j))) := by
  simp only [Method.link_bind, Method.ensures_bind]
  refine (mulM_spec four (x.load j)).weaken ?_
  intro den hden
  refine (divM_spec (v (priceIndex L J (.inr j))) den).weaken ?_
  intro ql hql
  refine (mulM_spec ah ql).weaken ?_
  intro t ht
  refine (addM_spec (x.yLoad j) t).weaken ?_
  intro z hz
  rw [hz, ht, hql, hden]

theorem newPointM_spec (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hpos : I.Pos X) (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) (hx : x.Rep I X y st w 𝒞 α h mu)
    (r : Fin (I.m + (I.m + I.J)) → ℝ) (v : Fin (𝒞.length + I.J) → ℝ) :
    let X' := moved I X h (fun d => r (numC I d))
    let y' := movedPrices I X 𝒞 y α h (fun k => v (numP I 𝒞.length k))
    ((newPointM x r v).link exact).Ensures (fun out =>
      out = (I.flowOf X', I.slackOf X', I.loadOf X', fun u => y' (.inl u),
        fun e => y' (.inr (.inl e)), fun j => y' (.inr (.inr j)))) := by
  rcases hx with ⟨htail, hhead, hgroup, hgroupSize, hblockOf, hblockInv, hinvBlock,
    hincI, hincNodup, hmemGroup, hmemNodup, hcutsNodup, hcoeff, hflow, hslack,
    hload, hyBal, hyCap, hyLoad, hcFlow, hcSlack, hcLoad, htau, hw, halpha, hh,
    hmu, hsDemand, hcap⟩
  have hcuts : ∀ k, (x.cuts k).toFinset = 𝒞[k] := fun k => (hcutsNodup k).1
  have hnod : ∀ k, (x.cuts k).Nodup := fun k => (hcutsNodup k).2
  have hinc : ∀ v e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v) := by
    intro v e
    rw [hincI v e]
    simp only [← htail, ← hhead]
  let X' : I.Coord → ℝ := moved I X h (fun d => r (numC I d))
  let y' : I.Row → ℝ :=
    movedPrices I X 𝒞 y α h (fun k => v (numP I 𝒞.length k))
  change ((newPointM x r v).link exact).Ensures (fun out =>
    out = (I.flowOf X', I.slackOf X', I.loadOf X', fun u => y' (.inl u),
      fun e => y' (.inr (.inl e)), fun j => y' (.inr (.inr j))))
  unfold newPointM
  simp only [Method.link_bind, Method.ensures_bind]
  refine (buildFinM_spec
    (f := fun e : Fin I.m =>
      newCoordM x r (coordIndex I.m I.J (.inl e)) (x.flow e))
    (g := fun e : Fin I.m => I.flowOf X' e) ?_).weaken ?_
  · intro e
    refine (newCoordM_spec x r (coordIndex I.m I.J (.inl e)) (x.flow e)).weaken ?_
    intro z hz
    rw [hz, hflow, hh]
    simp [X', moved, fac, BlockInstance.flowOf, numC_eq_coordIndex I]
  intro f' hf'
  refine (buildFinM_spec
    (f := fun e : Fin I.m =>
      newCoordM x r (coordIndex I.m I.J (.inr (.inl e))) (x.slack e))
    (g := fun e : Fin I.m => I.slackOf X' e) ?_).weaken ?_
  · intro e
    refine (newCoordM_spec x r (coordIndex I.m I.J (.inr (.inl e))) (x.slack e)).weaken ?_
    intro z hz
    rw [hz, hslack, hh]
    simp [X', moved, fac, BlockInstance.slackOf, numC_eq_coordIndex I]
  intro s' hs'
  refine (buildFinM_spec
    (f := fun j : Fin I.J =>
      newCoordM x r (coordIndex I.m I.J (.inr (.inr j))) (x.load j))
    (g := fun j : Fin I.J => I.loadOf X' j) ?_).weaken ?_
  · intro j
    refine (newCoordM_spec x r (coordIndex I.m I.J (.inr (.inr j))) (x.load j)).weaken ?_
    intro z hz
    rw [hz, hload, hh]
    simp [X', moved, fac, BlockInstance.loadOf, numC_eq_coordIndex I]
  intro z' hz'
  refine (buildFinM_spec
    (f := fun k : Fin 𝒞.length => processCut x v k)
    (g := fun k : Fin 𝒞.length =>
      v (priceIndex 𝒞.length I.J (.inl k)) /
        (splitGraph I.G).boundary (splitWeights I X) (𝒞[k])) ?_).weaken ?_
  · intro k
    exact processCut_spec I X 𝒞 x hinc htail hhead hflow hslack hcuts v k
  intro q hq
  refine (mulM_spec x.alpha x.h).weaken ?_
  intro ah hah
  refine (buildFinM_spec
    (f := fun wv : Fin I.n => do
      let s ← sumListM (termsFor (balancePairs x) q wv)
      let t ← mulM ah s
      addM (x.yBal wv) t)
    (g := fun wv : Fin I.n => y' (.inl wv)) ?_).weaken ?_
  · intro wv
    refine (yBalEntry_spec x q ah wv).weaken ?_
    intro z hz
    rw [hz, hyBal, hah, halpha, hh]
    rw [sum_termsFor_balancePairs I 𝒞 x hnod hcuts q wv]
    unfold y'
    simp only [movedPrices]
    rw [movedPrices_balance_row I X 𝒞 v q (fun k => congrFun hq k) wv]
    rfl
  intro yBal' hyBal'
  refine (buildFinM_spec
    (f := fun e : Fin I.m => do
      let sp ← sumListM (termsFor (capPairsPos x) q e)
      let sn ← sumListM (termsFor (capPairsNeg x) q e)
      let diff ← subM sp sn
      let t ← mulM ah diff
      addM (x.yCap e) t)
    (g := fun e : Fin I.m => y' (.inr (.inl e))) ?_).weaken ?_
  · intro e
    refine (yCapEntry_spec x q ah e).weaken ?_
    intro z hz
    rw [hz, hyCap, hah, halpha, hh]
    rw [sum_termsFor_capPairsPos I X 𝒞 x hinc htail hhead hcuts q e,
        sum_termsFor_capPairsNeg I X 𝒞 x hinc htail hhead hcuts q e]
    unfold y'
    simp only [movedPrices]
    rw [movedPrices_cap_row I X 𝒞 v q (fun k => congrFun hq k) e]
    rw [← Finset.sum_sub_distrib]
    rfl
  intro yCap' hyCap'
  refine (constM_spec 4).weaken ?_
  intro four hfour
  refine (buildFinM_spec
    (f := fun j : Fin I.J => do
      let vload := v (priceIndex 𝒞.length I.J (.inr j))
      let den ← mulM four (x.load j)
      let ql ← divM vload den
      let t ← mulM ah ql
      addM (x.yLoad j) t)
    (g := fun j : Fin I.J => y' (.inr (.inr j))) ?_).weaken ?_
  · intro j
    refine (yLoadEntry_spec x v ah four j).weaken ?_
    intro z hz
    rw [hz, hyLoad, hah, halpha, hh, hload, hfour]
    unfold y'
    simp only [movedPrices]
    rw [movedPrices_load_row I X 𝒞 v j, numP_eq_priceIndex]
    norm_num
  intro yLoad' hyLoad'
  change (f', s', z', yBal', yCap', yLoad') =
    (I.flowOf X', I.slackOf X', I.loadOf X', fun u => y' (.inl u),
      fun e => y' (.inr (.inl e)), fun j => y' (.inr (.inr j)))
  rw [hf', hs', hz', hyBal', hyCap', hyLoad']

private lemma length_le_of_nodup_subset {α : Type} [DecidableEq α]
    (l s : List α) (hnd : l.Nodup) (hsub : ∀ a ∈ l, a ∈ s) :
    l.length ≤ s.length := by
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ s.toFinset.card := by
      apply Finset.card_le_card
      intro a ha
      rw [List.mem_toFinset] at ha ⊢
      exact hsub a ha
    _ ≤ s.length := List.toFinset_card_le s

private lemma length_flatMap_le_of_le {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hf a (by simp)
      have has : ∀ b ∈ as, (f b).length ≤ c := by
        intro b hb
        exact hf b (by simp [hb])
      have h := ih has
      calc (f a).length + (as.flatMap f).length
          ≤ c + as.length * c := Nat.add_le_add ha h
        _ = (as.length + 1) * c := by rw [Nat.add_mul, one_mul, Nat.add_comm]

private lemma candidateBranch_length_le_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (u : Fin (n + m)) :
    ((if h : u.val < n then
        let v : Fin n := ⟨u.val, h⟩
        (x.inc v).flatMap fun e =>
          (if x.tail e = v then [Fin.castAdd m e] else []) ++
          (if x.head e = v then [Fin.natAdd m e] else [])
      else
        let e : Fin m := ⟨u.val - n, by omega⟩
        [Fin.castAdd m e, Fin.natAdd m e]) : List (Fin (m + m))).length ≤
      2 * ((vinc x u).length + 2) := by
  by_cases hu : u.val < n
  · simp only [hu, dif_pos]
    let v : Fin n := ⟨u.val, hu⟩
    change ((x.inc v).flatMap fun e =>
      (if x.tail e = v then [Fin.castAdd m e] else []) ++
      (if x.head e = v then [Fin.natAdd m e] else [])).length ≤
      2 * ((vinc x u).length + 2)
    have hinner : ∀ e ∈ x.inc v,
        (((if x.tail e = v then [Fin.castAdd m e] else []) ++
          (if x.head e = v then [Fin.natAdd m e] else []) : List (Fin (m + m))).length ≤ 2) := by
      intro e he
      by_cases ht : x.tail e = v <;> by_cases hh : x.head e = v <;> simp [ht, hh]
    have h := length_flatMap_le_of_le (x.inc v) _ 2 hinner
    have hvinc : (vinc x u).length = (x.inc v).length := by
      unfold vinc
      have hu_eq : u = Fin.castAdd m v := by apply Fin.ext; rfl
      rw [hu_eq]
      simp [Fin.addCases_left]
    rw [hvinc]
    calc ((x.inc v).flatMap fun e =>
          (if x.tail e = v then [Fin.castAdd m e] else []) ++
          (if x.head e = v then [Fin.natAdd m e] else [])).length
        ≤ (x.inc v).length * 2 := h
      _ ≤ 2 * ((x.inc v).length + 2) := by omega
  · simp only [hu, dif_neg, not_false_eq_true]
    have hu_eq : u = Fin.natAdd n (⟨u.val - n, by omega⟩ : Fin m) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      have := u.isLt
      omega
    have hvinc : (vinc x u).length = 1 := by
      unfold vinc
      rw [hu_eq]
      simp [Fin.addCases]
    rw [hvinc]
    simp

private lemma map_two_mul_sum (l : List ℕ) :
    (l.map fun z => 2 * z).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private lemma vertexCandidates_length_le_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) :
    (vertexCandidates x k).length ≤
      2 * ((x.cuts k).map fun u => (vinc x u).length + 2).sum := by
  unfold vertexCandidates
  rw [List.length_flatMap]
  have hle : (List.map (fun u : Fin (n + m) =>
      ((if h : u.val < n then
        let v : Fin n := ⟨u.val, h⟩
        (x.inc v).flatMap fun e =>
          (if x.tail e = v then [Fin.castAdd m e] else []) ++
          (if x.head e = v then [Fin.natAdd m e] else [])
      else
        let e : Fin m := ⟨u.val - n, by omega⟩
        [Fin.castAdd m e, Fin.natAdd m e]) : List (Fin (m + m))).length) (x.cuts k)).sum
      ≤ (List.map (fun u : Fin (n + m) =>
          2 * ((vinc x u).length + 2)) (x.cuts k)).sum := by
    apply List.sum_le_sum
    intro u hu
    exact candidateBranch_length_le_vinc x u
  refine le_trans hle ?_
  rw [show (List.map (fun u : Fin (n + m) => 2 * ((vinc x u).length + 2)) (x.cuts k))
      = List.map (fun z => 2 * z)
          (List.map (fun u : Fin (n + m) => (vinc x u).length + 2) (x.cuts k)) by
    rw [List.map_map]; rfl]
  rw [map_two_mul_sum]

private lemma cutEvents_length_le_candidates {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) :
    (cutEvents x k).length ≤ (vertexCandidates x k).length := by
  apply length_le_of_nodup_subset _ _ (cutEvents_nodup x k)
  intro e he
  have hmem := (List.mem_filter.mp he).2
  rw [Bool.and_eq_true] at hmem
  exact of_decide_eq_true hmem.2

private lemma cutEvents_length_le_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) :
    (cutEvents x k).length ≤
      2 * ((x.cuts k).map fun u => (vinc x u).length + 2).sum :=
  le_trans (cutEvents_length_le_candidates x k) (vertexCandidates_length_le_vinc x k)

private lemma processCut_within_le {V : Type} [Inhabited V] {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (v : Fin (L + J) → V) (k : Fin L) (hCost : ℕ) :
    (processCut x v k).Within (opFee hCost)
      (4 * ((x.cuts k).map fun u => (vinc x u).length + 2).sum) := by
  by_cases hnil : x.cuts k = []
  · have hlen0 : (x.cuts k).length = 0 := by rw [hnil]; rfl
    have hmap0 : ((x.cuts k).map fun u => (vinc x u).length + 2).sum = 0 := by
      rw [hnil]; simp
    rw [hmap0]
    have hpc : processCut x v k = pure (default : V) := by
      unfold processCut
      rw [hnil]
    rw [hpc]
    have hpure : (pure (default : V) : Method (OpRet V) V).Within (opFee hCost) 0 :=
      Method.within_pure _ _
    exact hpure.mono (by omega)
  · cases hcl : x.cuts k with
    | nil => exact absurd hcl hnil
    | cons u us =>
      have hpc : (processCut x v k).Within (opFee hCost)
          ((cutEvents x k).length + 2) := by
        unfold processCut
        rw [hcl]
        simp only [Method.link_bind, Method.ensures_bind]
        refine ((sumListM_within ((cutEvents x k).map (weightHalf x)) hCost).bind
          (m := 1) ?_).mono (by simp [List.length_map])
        intro W
        have hdiv := divM_within (v (priceIndex L J (.inl k))) W hCost
        simpa [List.length_map] using hdiv
      have hcut := cutEvents_length_le_vinc x k
      let Sk := ((x.cuts k).map fun u => (vinc x u).length + 2).sum
      have hS2 : 2 ≤ Sk := by
        dsimp only [Sk]
        rw [hcl]
        simp only [List.map_cons, List.sum_cons]
        omega
      have hgoal : (cutEvents x k).length + 2 ≤ 4 * Sk := by
        have : Sk = ((x.cuts k).map fun u => (vinc x u).length + 2).sum := rfl
        omega
      have hSku : Sk = ((u :: us).map fun u => (vinc x u).length + 2).sum := by
        dsimp only [Sk]
        rw [hcl]
      rw [← hSku]
      exact hpc.mono hgoal

private lemma sum_length_termsFor {V α : Type} [Fintype α] [DecidableEq α] {L : ℕ}
    (pairs : List (α × Fin L)) (q : Fin L → V) :
    (∑ a : α, (termsFor pairs q a).length) = pairs.length := by
  induction pairs with
  | nil => simp [termsFor]
  | cons p ps ih =>
      have hlen : ∀ a : α, (termsFor (p :: ps) q a).length =
          (termsFor ps q a).length + (if a = p.1 then 1 else 0) := by
        intro a
        by_cases h : p.1 = a
        · simp only [termsFor, List.filterMap_cons, h, if_true, List.length_cons]
        · have hne : a ≠ p.1 := fun ha => h ha.symm
          simp [termsFor, h, hne]
      calc (∑ a : α, (termsFor (p :: ps) q a).length)
          = ∑ a : α, ((termsFor ps q a).length + (if a = p.1 then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hlen a
        _ = (∑ a : α, (termsFor ps q a).length) +
              ∑ a : α, (if a = p.1 then 1 else 0) := by rw [Finset.sum_add_distrib]
        _ = ps.length + 1 := by rw [ih]; simp
        _ = (p :: ps).length := by simp

private lemma length_balancePairs_le {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    (balancePairs x).length ≤ ∑ k : Fin L, (x.cuts k).length := by
  unfold balancePairs
  rw [List.length_flatMap, sum_finRange_map]
  apply Finset.sum_le_sum
  intro k _
  simp only [List.length_map]
  unfold origMembers
  exact List.length_filterMap_le _ _

private lemma length_capPairsPos_le {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    (capPairsPos x).length ≤ ∑ k : Fin L, (cutEvents x k).length := by
  unfold capPairsPos
  rw [List.length_flatMap, sum_finRange_map]
  apply Finset.sum_le_sum
  intro k _
  simp only [List.length_map]
  unfold slackPosEdges
  exact List.length_filterMap_le _ _

private lemma length_capPairsNeg_le {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    (capPairsNeg x).length ≤ ∑ k : Fin L, (cutEvents x k).length := by
  unfold capPairsNeg
  rw [List.length_flatMap, sum_finRange_map]
  apply Finset.sum_le_sum
  intro k _
  simp only [List.length_map]
  unfold slackNegEdges
  exact List.length_filterMap_le _ _

private lemma sum_cutEvents_length_le_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    (∑ k : Fin L, (cutEvents x k).length) ≤
      2 * ∑ k : Fin L, ((x.cuts k).map fun u => (vinc x u).length + 2).sum := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact cutEvents_length_le_vinc x k

private lemma length_cuts_le_sum_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) :
    (x.cuts k).length ≤ ((x.cuts k).map fun u => (vinc x u).length + 2).sum := by
  induction (x.cuts k) with
  | nil => simp
  | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have : 1 ≤ (vinc x a).length + 2 := by omega
      omega

private lemma sum_cuts_length_le_sum_vinc {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    (∑ k : Fin L, (x.cuts k).length) ≤
      ∑ k : Fin L, ((x.cuts k).map fun u => (vinc x u).length + 2).sum := by
  apply Finset.sum_le_sum
  intro k _
  exact length_cuts_le_sum_vinc x k

theorem newPointM_within {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) (hCost : ℕ) :
    (newPointM x r v).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * ∑ k, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum) := by
  let S : ℕ := ∑ k : Fin L, ((x.cuts k).map fun u => (vinc x u).length + 2).sum
  let C : ℕ := ∑ k : Fin L, (x.cuts k).length
  let E : ℕ := ∑ k : Fin L, (cutEvents x k).length
  let B9 : ℕ := 4 * J
  let B8 : ℕ := 1 + B9
  let B7 : ℕ := (4 * S + 5 * m) + B8
  let B6 : ℕ := (C + 3 * n) + B7
  let B5 : ℕ := 1 + B6
  let B4 : ℕ := 4 * S + B5
  let B3 : ℕ := 6 * J + B4
  let B2 : ℕ := 6 * m + B3
  let B1 : ℕ := 6 * m + B2
  suffices hmain : (newPointM x r v).Within (opFee hCost) B1 by
    refine hmain.mono ?_
    have hCS : C ≤ S := sum_cuts_length_le_sum_vinc x
    have hsum : B1 = 17 * m + 3 * n + 10 * J + 2 + C + 8 * S := by
      dsimp only [B1, B2, B3, B4, B5, B6, B7, B8, B9]
      ring
    rw [hsum]
    have hlin : 17 * m + 3 * n + 10 * J + 2 ≤ 100 * (n + m + J + K + 1) := by omega
    have hquad : C + 8 * S ≤ 20 * S := by omega
    omega
  unfold newPointM
  dsimp only
  have h1 : (buildFinM (fun e : Fin m =>
      newCoordM x r (coordIndex m J (.inl e)) (x.flow e))).Within (opFee hCost)
      (6 * m) := by
    have h := buildFinM_within
      (f := fun e : Fin m => newCoordM x r (coordIndex m J (.inl e)) (x.flow e))
      (c := fun _ : Fin m => 6) hCost
      (fun e => newCoordM_within x r (coordIndex m J (.inl e)) (x.flow e) hCost)
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h
  refine h1.bind (m := B2) ?_
  intro f'
  have h2 : (buildFinM (fun e : Fin m =>
      newCoordM x r (coordIndex m J (.inr (.inl e))) (x.slack e))).Within (opFee hCost)
      (6 * m) := by
    have h := buildFinM_within
      (f := fun e : Fin m =>
        newCoordM x r (coordIndex m J (.inr (.inl e))) (x.slack e))
      (c := fun _ : Fin m => 6) hCost
      (fun e => newCoordM_within x r (coordIndex m J (.inr (.inl e))) (x.slack e) hCost)
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h
  refine h2.bind (m := B3) ?_
  intro s'
  have h3 : (buildFinM (fun j : Fin J =>
      newCoordM x r (coordIndex m J (.inr (.inr j))) (x.load j))).Within (opFee hCost)
      (6 * J) := by
    have h := buildFinM_within
      (f := fun j : Fin J =>
        newCoordM x r (coordIndex m J (.inr (.inr j))) (x.load j))
      (c := fun _ : Fin J => 6) hCost
      (fun j => newCoordM_within x r (coordIndex m J (.inr (.inr j))) (x.load j) hCost)
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h
  refine h3.bind (m := B4) ?_
  intro z'
  have h4 : (buildFinM (fun k : Fin L => processCut x v k)).Within (opFee hCost)
      (4 * S) := by
    have h := buildFinM_within
      (f := fun k : Fin L => processCut x v k)
      (c := fun k : Fin L => 4 * ((x.cuts k).map fun u => (vinc x u).length + 2).sum) hCost
      (fun k => processCut_within_le x v k hCost)
    refine h.mono ?_
    rw [Finset.mul_sum]
  refine h4.bind (m := B5) ?_
  intro q
  have h5 : (mulM x.alpha x.h).Within (opFee hCost) 1 :=
    mulM_within x.alpha x.h hCost
  refine h5.bind (m := B6) ?_
  intro ah
  have h6 : (buildFinM (fun wv : Fin n => do
      let s ← sumListM (termsFor (balancePairs x) q wv)
      let t ← mulM ah s
      addM (x.yBal wv) t)).Within (opFee hCost) (C + 3 * n) := by
    have h := buildFinM_within
      (f := fun wv : Fin n => do
        let s ← sumListM (termsFor (balancePairs x) q wv)
        let t ← mulM ah s
        addM (x.yBal wv) t)
      (c := fun wv : Fin n => (termsFor (balancePairs x) q wv).length + 3)
      hCost (fun wv => by
        refine (sumListM_within (termsFor (balancePairs x) q wv) hCost).bind (m := 2) ?_
        intro s
        refine (mulM_within ah s hCost).bind (m := 1) ?_
        intro t
        exact addM_within (x.yBal wv) t hCost)
    refine h.mono ?_
    have hsplit : (∑ wv : Fin n,
        ((termsFor (balancePairs x) q wv).length + 3)) =
        (∑ wv : Fin n, (termsFor (balancePairs x) q wv).length) + 3 * n := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, Finset.card_univ, mul_comm]
    rw [hsplit, sum_length_termsFor]
    exact Nat.add_le_add_right (length_balancePairs_le x) (3 * n)
  refine h6.bind (m := B7) ?_
  intro yBal'
  have h7 : (buildFinM (fun e : Fin m => do
      let sp ← sumListM (termsFor (capPairsPos x) q e)
      let sn ← sumListM (termsFor (capPairsNeg x) q e)
      let diff ← subM sp sn
      let t ← mulM ah diff
      addM (x.yCap e) t)).Within (opFee hCost)
      (4 * S + 5 * m) := by
    have h := buildFinM_within
      (f := fun e : Fin m => do
        let sp ← sumListM (termsFor (capPairsPos x) q e)
        let sn ← sumListM (termsFor (capPairsNeg x) q e)
        let diff ← subM sp sn
        let t ← mulM ah diff
        addM (x.yCap e) t)
      (c := fun e : Fin m =>
        (termsFor (capPairsPos x) q e).length +
          (termsFor (capPairsNeg x) q e).length + 5)
      hCost (fun e => by
        refine ((sumListM_within (termsFor (capPairsPos x) q e) hCost).bind
          (m := (termsFor (capPairsNeg x) q e).length + 4) ?_).mono (by omega)
        intro sp
        refine ((sumListM_within (termsFor (capPairsNeg x) q e) hCost).bind
          (m := 3) ?_).mono (by omega)
        intro sn
        refine (subM_within sp sn hCost).bind (m := 2) ?_
        intro diff
        refine (mulM_within ah diff hCost).bind (m := 1) ?_
        intro t
        exact addM_within (x.yCap e) t hCost)
    refine h.mono ?_
    have hsplit : (∑ e : Fin m,
        ((termsFor (capPairsPos x) q e).length +
          (termsFor (capPairsNeg x) q e).length + 5)) =
        (∑ e : Fin m, (termsFor (capPairsPos x) q e).length) +
          (∑ e : Fin m, (termsFor (capPairsNeg x) q e).length) + 5 * m := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_const, Finset.card_univ, mul_comm, add_assoc]
    rw [hsplit, sum_length_termsFor, sum_length_termsFor]
    have hE : E ≤ 2 * S := sum_cutEvents_length_le_vinc x
    have hp := length_capPairsPos_le x
    have hn := length_capPairsNeg_le x
    have hfin : (capPairsPos x).length + (capPairsNeg x).length + 5 * m ≤ 4 * S + 5 * m := by
      dsimp only [E] at hE
      omega
    exact hfin
  refine h7.bind (m := B8) ?_
  intro yCap'
  have h8 : (constM (V := V) 4).Within (opFee hCost) 1 :=
    constM_within 4 hCost
  refine h8.bind (m := B9) ?_
  intro four
  have h9 : (buildFinM (fun j : Fin J => do
      let vload := v (priceIndex L J (.inr j))
      let den ← mulM four (x.load j)
      let ql ← divM vload den
      let t ← mulM ah ql
      addM (x.yLoad j) t)).Within (opFee hCost) (4 * J) := by
    have h := buildFinM_within
      (f := fun j : Fin J => do
        let vload := v (priceIndex L J (.inr j))
        let den ← mulM four (x.load j)
        let ql ← divM vload den
        let t ← mulM ah ql
        addM (x.yLoad j) t)
      (c := fun _ : Fin J => 4) hCost (fun j => by
        refine (mulM_within four (x.load j) hCost).bind (m := 3) ?_
        intro den
        refine (divM_within (v (priceIndex L J (.inr j))) den hCost).bind (m := 2) ?_
        intro ql
        refine (mulM_within ah ql hCost).bind (m := 1) ?_
        intro t
        exact addM_within (x.yLoad j) t hCost)
    simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h
  refine (h9.bind (m := 0) ?_).mono ?_
  · intro yLoad'
    exact Method.within_pure _ _
  · simp [B9]

end BlockFlow.Impl
