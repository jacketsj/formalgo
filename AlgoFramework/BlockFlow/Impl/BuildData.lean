import BlockFlow.Impl.SolverData
import BlockFlow.Ipm.FClosed
import BlockFlow.Rbcd.ReindexE

/-!
# A2(a): building the solver data from the IPM state and cut lists (task L3a)

Input (`IpmIn V n m J`): the graph and groups (natural-number structure), the cut family as
vertex lists of the split graph, and the numerical state over the opaque scalar type `V`
(flows, slacks, loads, prices, stage costs, `τ`, linear cost `w`, `α`, `h`, demands and
capacities). `IpmIn.Rep` ties it, at `ℝ`, to an instance `I` with bijective `block` (one-coordinate
blocks; the inverse is part of the input), a point `X`, prices `y`, a stage, `w`, `𝒞`, `α`, `h`, `µ`.

Output: `SysData` for the system `reindexE (system X y st (fun _ => w) 𝒞 hyp hτ) eN ep eq` under
the explicit numbering `numC`/`numP`/`numB` (flows, slacks, loads; cuts then loads; blocks as
coordinates), and coefficient arrays for the `F` evaluator (`Impl.evalF`, `Ipm.Saddle.F_closed`).

Entries (from the definitions of `colQ`, `priceOf`, `loadPrice`, `AT`; `P = 1_{C_k}/W_k`,
`W_k` the split-graph boundary of `C_k` under weights (flow, slack)):
flow `e`: `X·(P(mid e) − P(tail e))` on cut columns crossing split edge tail→mid, and
`−X·coeff e/(4 z_j)` on load column `j = group e`; slack `e`: `X·(P(mid e) − P(head e))` on cut
columns crossing head→mid; load `j`: `X/(4 z_j)` on load column `j`.
`g_k = Σ_r colQ_k r (A X − rhs)_r / h`. Cost must be `O(n + m + J + Σ_k |C_k| · deg)`:
compute `W_k` and the crossing edges by scanning the vertices of `C_k` and their incident
split edges (use the adjacency lists in the input), with a membership mark array.

Frozen statements (manager-written); `buildDataM` and its cost bound's proof are yours.
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

/-- Input: IPM state, instance structure and `L` cut lists, `K` blocks. -/
structure IpmIn (V : Type) (n m J L K : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n
  group : Fin m → Fin J
  groupSize : Fin J → ℕ
  blockOf : Fin J → Fin K
  blockInv : Fin K → Fin J
  inc : Fin n → List (Fin m)            -- edges incident to each vertex
  members : Fin J → List (Fin m)        -- edges of each group
  cuts : Fin L → List (Fin (n + m))
  coeff : Fin m → V
  flow : Fin m → V
  slack : Fin m → V
  load : Fin J → V
  yBal : Fin n → V
  yCap : Fin m → V
  yLoad : Fin J → V
  cFlow : Fin m → V
  cSlack : Fin m → V
  cLoad : Fin J → V
  tau : V
  w : Fin J → V
  alpha : V
  h : V
  mu : V
  sDemand : Fin n → V                   -- shifted demands
  cap : Fin m → V

/-- Explicit coordinate numbering: flows, slacks, loads. -/
def numC (I : BlockInstance) : I.Coord ≃ Fin (I.m + (I.m + I.J)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- Explicit column numbering: cuts, then loads. -/
def numP (I : BlockInstance) (L : ℕ) : (Fin L ⊕ Fin I.J) ≃ Fin (L + I.J) := finSumFinEquiv

/-- Explicit block numbering. -/
def numB (I : BlockInstance) : (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) ≃ Fin (I.m + (I.m + I.K)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The input represents `(I, X, y, st, w, 𝒞, α, h, µ)`. -/
def IpmIn.Rep (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ)
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K) : Prop :=
  x.tail = I.G.tail ∧ x.head = I.G.head ∧ x.group = I.group ∧ x.groupSize = I.groupSize ∧
  x.blockOf = I.block ∧ (∀ k, I.block (x.blockInv k) = k) ∧ (∀ j, x.blockInv (I.block j) = j) ∧
  (∀ v e, e ∈ x.inc v ↔ (I.G.tail e = v ∨ I.G.head e = v)) ∧ (∀ v, (x.inc v).Nodup) ∧
  (∀ j e, e ∈ x.members j ↔ I.group e = j) ∧ (∀ j, (x.members j).Nodup) ∧
  (∀ k, (x.cuts k).toFinset = 𝒞.get k ∧ (x.cuts k).Nodup) ∧
  x.coeff = I.coeff ∧ x.flow = I.flowOf X ∧ x.slack = I.slackOf X ∧ x.load = I.loadOf X ∧
  x.yBal = (fun v => y (.inl v)) ∧ x.yCap = (fun e => y (.inr (.inl e))) ∧
  x.yLoad = (fun j => y (.inr (.inr j))) ∧
  x.cFlow = (fun e => st.c (.inl e)) ∧ x.cSlack = (fun e => st.c (.inr (.inl e))) ∧
  x.cLoad = (fun j => st.c (.inr (.inr j))) ∧ x.tau = st.tau ∧ x.w = w ∧ x.alpha = α ∧
  x.h = h ∧ x.mu = mu ∧ x.sDemand = I.shiftedDemand ∧ x.cap = I.cap

/-- Coefficients for the `F` evaluator: `a`, `b`, `κ` (indexed by explicit coordinates). -/
abbrev FCoefs (V : Type) (N : ℕ) := (Fin N → V) × (Fin N → V) × (Fin N → V)

/-! ### Helper scalar operations and generic loops (task L3a) -/

def l3a_const {V : Type} (q : ℚ) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.const q)
  pure z

def l3a_add {V : Type} (a b : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.add a b)
  pure z

def l3a_sub {V : Type} (a b : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.sub a b)
  pure z

def l3a_mul {V : Type} (a b : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.mul a b)
  pure z

def l3a_div {V : Type} (a b : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.div a b)
  pure z

def l3a_abs {V : Type} (a : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (OpQ.abs a)
  pure z

def l3a_le {V : Type} (a b : V) : Method (OpRet V) Bool := do
  let z ← Method.ask (R := OpRet V) (OpQ.le a b)
  pure z

def l3a_cond {V A : Type} (b : Bool) (p : Method (OpRet V) A) (x : A) :
    Method (OpRet V) A :=
  if b then p else pure x

lemma l3a_cond_within {V A : Type} (b : Bool) (p : Method (OpRet V) A) (x : A)
    (hCost : ℕ) (C : ℕ) (hp : p.Within (opFee hCost) C) :
    (l3a_cond b p x).Within (opFee hCost) C := by
  unfold l3a_cond
  split_ifs
  · exact hp
  · exact Method.within_pure _ _

lemma l3a_cond_within_ite {V A : Type} (b : Bool) (p : Method (OpRet V) A) (x : A)
    (hCost : ℕ) (C : ℕ) (hp : p.Within (opFee hCost) C) :
    (l3a_cond b p x).Within (opFee hCost) (if b then C else 0) := by
  unfold l3a_cond
  cases b <;> simp [hp, Method.within_pure]

lemma l3a_const_spec (q : ℚ) :
    ((l3a_const (V := ℝ) q).link exact).Ensures (fun z => z = (q : ℝ)) := by
  unfold l3a_const
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_add_spec (a b : ℝ) :
    ((l3a_add a b).link exact).Ensures (fun z => z = a + b) := by
  unfold l3a_add
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_sub_spec (a b : ℝ) :
    ((l3a_sub a b).link exact).Ensures (fun z => z = a - b) := by
  unfold l3a_sub
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_mul_spec (a b : ℝ) :
    ((l3a_mul a b).link exact).Ensures (fun z => z = a * b) := by
  unfold l3a_mul
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_div_spec (a b : ℝ) :
    ((l3a_div a b).link exact).Ensures (fun z => z = a / b) := by
  unfold l3a_div
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_abs_spec (a : ℝ) :
    ((l3a_abs a).link exact).Ensures (fun z => z = |a|) := by
  unfold l3a_abs
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_le_spec (a b : ℝ) :
    ((l3a_le a b).link exact).Ensures (fun z => z = decide (a ≤ b)) := by
  unfold l3a_le
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  unfold exact
  simp only [Method.ensures_bind, Method.ensures_ask]
  intro z
  exact z.property

lemma l3a_const_within {V : Type} (q : ℚ) (hCost : ℕ) :
    (l3a_const (V := V) q).Within (opFee hCost) 1 := by
  unfold l3a_const
  refine ((Method.within_ask (R := OpRet V) (OpQ.const q) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_add_within {V : Type} (a b : V) (hCost : ℕ) :
    (l3a_add (V := V) a b).Within (opFee hCost) 1 := by
  unfold l3a_add
  refine ((Method.within_ask (R := OpRet V) (OpQ.add a b) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_sub_within {V : Type} (a b : V) (hCost : ℕ) :
    (l3a_sub (V := V) a b).Within (opFee hCost) 1 := by
  unfold l3a_sub
  refine ((Method.within_ask (R := OpRet V) (OpQ.sub a b) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_mul_within {V : Type} (a b : V) (hCost : ℕ) :
    (l3a_mul (V := V) a b).Within (opFee hCost) 1 := by
  unfold l3a_mul
  refine ((Method.within_ask (R := OpRet V) (OpQ.mul a b) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_div_within {V : Type} (a b : V) (hCost : ℕ) :
    (l3a_div (V := V) a b).Within (opFee hCost) 1 := by
  unfold l3a_div
  refine ((Method.within_ask (R := OpRet V) (OpQ.div a b) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_abs_within {V : Type} (a : V) (hCost : ℕ) :
    (l3a_abs (V := V) a).Within (opFee hCost) 1 := by
  unfold l3a_abs
  refine ((Method.within_ask (R := OpRet V) (OpQ.abs a) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

lemma l3a_le_within {V : Type} (a b : V) (hCost : ℕ) :
    (l3a_le (V := V) a b).Within (opFee hCost) 1 := by
  unfold l3a_le
  refine ((Method.within_ask (R := OpRet V) (OpQ.le a b) (opFee hCost)).bind (m := 0) ?_).mono ?_
  · intro z
    exact Method.within_pure _ _
  · simp [opFee]

def l3a_buildFinArray {V A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet V) A) (init : Fin N → A) :
    List (Fin N) → Method (OpRet V) (Fin N → A)
  | [] => pure init
  | i :: is => do
      let val ← f i
      l3a_buildFinArray f (Function.update init i val) is

lemma l3a_buildFinArray_spec {N : ℕ}
    (f : Fin N → Method (OpRet ℝ) ℝ) (F : Fin N → ℝ) (init : Fin N → ℝ)
    (hf : ∀ i, ((f i).link exact).Ensures (fun z => z = F i)) :
    ∀ (l : List (Fin N)), l.Nodup →
      ((l3a_buildFinArray f init l).link exact).Ensures
        (fun arr => (∀ i, i ∈ l → arr i = F i) ∧ (∀ i, i ∉ l → arr i = init i)) := by
  intro l
  induction l generalizing init with
  | nil =>
      intro _
      change (∀ i, i ∈ ([] : List (Fin N)) → init i = F i) ∧
        (∀ i, i ∉ ([] : List (Fin N)) → init i = init i)
      constructor
      · intro i hi; simp at hi
      · intro i _; rfl
  | cons a as ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      unfold l3a_buildFinArray
      simp only [Method.link_bind, Method.ensures_bind]
      refine (hf a).weaken ?_
      intro val hv
      refine (ih (Function.update init a val) hnd.2).weaken ?_
      intro arr harr
      constructor
      · intro i hi
        rcases List.mem_cons.mp hi with heq | hmem
        · subst i
          have hoff := harr.2 a hnd.1
          rw [hoff]
          simp only [Function.update_self]
          exact hv
        · exact harr.1 i hmem
      · intro i hi
        simp only [List.mem_cons, not_or] at hi
        have hne : i ≠ a := fun h => hi.1 h
        rw [harr.2 i hi.2]
        exact Function.update_of_ne hne val init

lemma l3a_buildFinArray_within {V A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet V) A) (init : Fin N → A) (hCost : ℕ) (C : ℕ)
    (hf : ∀ i, (f i).Within (opFee hCost) C) :
    ∀ l : List (Fin N),
      (l3a_buildFinArray f init l).Within (opFee hCost) (C * l.length) := by
  intro l
  induction l generalizing init with
  | nil => exact Method.within_pure _ _
  | cons a as ih =>
      unfold l3a_buildFinArray
      have h := (hf a).bind (m := C * as.length) (fun val =>
        ih (Function.update init a val))
      rw [List.length_cons, Nat.mul_succ]
      exact h.mono (by omega)

/-! ### Explicit index maps -/

def l3a_cFlow {m J : ℕ} (e : Fin m) : Fin (m + (m + J)) :=
  Fin.castAdd (m + J) e

def l3a_cSlack {m J : ℕ} (e : Fin m) : Fin (m + (m + J)) :=
  Fin.natAdd m (Fin.castAdd J e)

def l3a_cLoad {m J : ℕ} (j : Fin J) : Fin (m + (m + J)) :=
  Fin.natAdd m (Fin.natAdd m j)

def l3a_pCut {L J : ℕ} (k : Fin L) : Fin (L + J) :=
  Fin.castAdd J k

def l3a_pLoad {L J : ℕ} (j : Fin J) : Fin (L + J) :=
  Fin.natAdd L j

def l3a_bFlow {m K : ℕ} (e : Fin m) : Fin (m + (m + K)) :=
  Fin.castAdd (m + K) e

def l3a_bSlack {m K : ℕ} (e : Fin m) : Fin (m + (m + K)) :=
  Fin.natAdd m (Fin.castAdd K e)

def l3a_bLoad {m K : ℕ} (k : Fin K) : Fin (m + (m + K)) :=
  Fin.natAdd m (Fin.natAdd m k)

def l3a_origIdx {n m : ℕ} (v : Fin n) : Fin (n + m) :=
  finSumFinEquiv (Sum.inl v)

def l3a_midIdx {n m : ℕ} (e : Fin m) : Fin (n + m) :=
  finSumFinEquiv (Sum.inr e)

def l3a_blockOfCoord {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (c : Fin (m + (m + J))) : Fin (m + (m + K)) :=
  match finSumFinEquiv.symm c with
  | Sum.inl e => l3a_bFlow e
  | Sum.inr rest =>
      match finSumFinEquiv.symm rest with
      | Sum.inl e => l3a_bSlack e
      | Sum.inr j => l3a_bLoad (x.blockOf j)

def l3a_coordOfBlock {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (i : Fin (m + (m + K))) : Fin (m + (m + J)) :=
  match finSumFinEquiv.symm i with
  | Sum.inl e => l3a_cFlow e
  | Sum.inr rest =>
      match finSumFinEquiv.symm rest with
      | Sum.inl e => l3a_cSlack e
      | Sum.inr k => l3a_cLoad (x.blockInv k)

/-! ### Residuals and coefficients -/

def l3a_sumInflowList {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (v : Fin n) (z0 : V) : List (Fin m) → Method (OpRet V) V
  | [] => pure z0
  | e :: es => do
      let rest ← l3a_sumInflowList x v z0 es
      if x.head e = v then
        if x.tail e = v then pure rest
        else l3a_add (x.flow e) rest
      else if x.tail e = v then
        l3a_sub rest (x.flow e)
      else pure rest

def l3a_resBalVertex {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (z0 : V) (v : Fin n) : Method (OpRet V) V := do
  let s ← l3a_sumInflowList x v z0 (x.inc v)
  l3a_sub s (x.sDemand v)

def l3a_resCap {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (e : Fin m) : Method (OpRet V) V := do
  let a ← l3a_add (x.flow e) (x.slack e)
  l3a_sub a (x.cap e)

def l3a_Pmembers {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (z0 : V) : List (Fin m) → Method (OpRet V) V
  | [] => pure z0
  | e :: es => do
      let rest ← l3a_Pmembers x z0 es
      let t ← l3a_mul (x.coeff e) (x.flow e)
      l3a_add t rest

def l3a_resLoadVertex {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (z0 : V) (j : Fin J) : Method (OpRet V) V := do
  let s ← l3a_Pmembers x z0 (x.members j)
  l3a_sub (x.load j) s

def l3a_coefAt {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (one denomAH : V) (c : Fin (m + (m + J))) :
    Method (OpRet V) (V × V × V) :=
  match finSumFinEquiv.symm c with
  | Sum.inl e => do
      let a ← l3a_div (x.flow e) denomAH
      let hd ← l3a_sub (x.yBal (x.head e)) (x.yBal (x.tail e))
      let hc ← l3a_add hd (x.yCap e)
      let cl ← l3a_mul (x.coeff e) (x.yLoad (x.group e))
      let atv ← l3a_sub hc cl
      let b ← l3a_sub (x.cFlow e) atv
      let k ← l3a_div one (x.flow e)
      pure (a, b, k)
  | Sum.inr rest =>
      match finSumFinEquiv.symm rest with
      | Sum.inl e => do
          let a ← l3a_div (x.slack e) denomAH
          let b ← l3a_sub (x.cSlack e) (x.yCap e)
          let k ← l3a_div one (x.slack e)
          pure (a, b, k)
      | Sum.inr j => do
          let a ← l3a_div (x.load j) denomAH
          let tw ← l3a_mul x.tau (x.w j)
          let twc ← l3a_add tw (x.cLoad j)
          let b ← l3a_sub twc (x.yLoad j)
          let gs ← l3a_const (x.groupSize j : ℚ)
          let k ← l3a_div gs (x.load j)
          pure (a, b, k)

def l3a_f0Coord {V : Type} (a b k : V) : Method (OpRet V) V := do
  let d ← l3a_sub b k
  let m ← l3a_mul a d
  l3a_abs m

def l3a_f0Loop {V : Type} {N q : ℕ} (blockOf : Fin N → Fin q)
    (vals : Fin N → V) : (cs : List (Fin N)) → (Fin q → V) →
      Method (OpRet V) (Fin q → V)
  | [], arr => pure arr
  | c :: cs, arr => do
      let nv ← l3a_add (arr (blockOf c)) (vals c)
      l3a_f0Loop blockOf vals cs (Function.update arr (blockOf c) nv)

/-! ### Cut processing -/

def l3a_crossFlowUpdate {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) := do
  let val ← l3a_div (x.flow e) denom
  let av ← l3a_abs val
  let c := l3a_cFlow e
  let col := l3a_pCut k
  let entry : Fin (L + J) × V × V := (col, val, av)
  let cols' := Function.update cols col (cols col ++ [(l3a_bFlow e, av)])
  pure (Function.update rows c (rows c ++ [entry]), cols')

def l3a_crossSlackUpdate {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) := do
  let val ← l3a_div (x.slack e) denom
  let av ← l3a_abs val
  let c := l3a_cSlack e
  let col := l3a_pCut k
  let entry : Fin (L + J) × V × V := (col, val, av)
  let cols' := Function.update cols col (cols col ++ [(l3a_bSlack e, av)])
  pure (Function.update rows c (rows c ++ [entry]), cols')

def l3a_cutIncPass1 {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (resCap : Fin m → V) (k : Fin L) (v : Fin n) (w num : V) (has : Bool)
    (es : List (Fin m)) : Method (OpRet V) (V × V × Bool) :=
  match es with
  | [] => pure (w, num, has)
  | e :: rest => do
      let mmem := decide (l3a_midIdx e ∈ x.cuts k)
      let isT := decide (x.tail e = v)
      let isH := decide (x.head e = v)
      let num1 ← l3a_cond isH (l3a_sub num (resCap e)) num
      let wh1 ← l3a_cond (isT && !mmem) (do
            let w' ← l3a_add w (x.flow e)
            pure (w', true)) (w, has)
      let wh2 ← l3a_cond (isH && !mmem) (do
            let w' ← l3a_add wh1.1 (x.slack e)
            pure (w', true)) wh1
      l3a_cutIncPass1 x resCap k v wh2.1 num1 wh2.2 rest

def l3a_cutScan1 {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (resBal : Fin n → V) (resCap : Fin m → V) (k : Fin L)
    (w num : V) (has : Bool) (us : List (Fin (n + m))) :
    Method (OpRet V) (V × V × Bool) :=
  match us with
  | [] => pure (w, num, has)
  | u :: rest =>
      match finSumFinEquiv.symm u with
      | Sum.inl v => do
          let num1 ← l3a_add num (resBal v)
          let st ← l3a_cutIncPass1 x resCap k v w num1 has (x.inc v)
          l3a_cutScan1 x resBal resCap k st.1 st.2.1 st.2.2 rest
      | Sum.inr e => do
          let tmem := decide (l3a_origIdx (x.tail e) ∈ x.cuts k)
          let hmem := decide (l3a_origIdx (x.head e) ∈ x.cuts k)
          let num1 ← l3a_add num (resCap e)
          let wh1 ← l3a_cond (!tmem) (do
                let w' ← l3a_add w (x.flow e)
                pure (w', true)) (w, has)
          let wh2 ← l3a_cond (!hmem) (do
                let w' ← l3a_add wh1.1 (x.slack e)
                pure (w', true)) wh1
          l3a_cutScan1 x resBal resCap k wh2.1 num1 wh2.2 rest

def l3a_cutIncPass2 {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (W negW : V) (v : Fin n)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (es : List (Fin m)) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) :=
  match es with
  | [] => pure (rows, cols)
  | e :: rest => do
      let mmem := decide (l3a_midIdx e ∈ x.cuts k)
      let isT := decide (x.tail e = v)
      let isH := decide (x.head e = v)
      let rc1 ← l3a_cond (isT && !mmem)
            (l3a_crossFlowUpdate x k negW rows cols e) (rows, cols)
      let rc2 ← l3a_cond (isH && !mmem)
            (l3a_crossSlackUpdate x k negW rc1.1 rc1.2 e) rc1
      l3a_cutIncPass2 x k W negW v rc2.1 rc2.2 rest

def l3a_cutScan2 {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) (W negW : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (us : List (Fin (n + m))) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) :=
  match us with
  | [] => pure (rows, cols)
  | u :: rest =>
      match finSumFinEquiv.symm u with
      | Sum.inl v => do
          let rc ← l3a_cutIncPass2 x k W negW v rows cols (x.inc v)
          l3a_cutScan2 x k W negW rc.1 rc.2 rest
      | Sum.inr e => do
          let tmem := decide (l3a_origIdx (x.tail e) ∈ x.cuts k)
          let hmem := decide (l3a_origIdx (x.head e) ∈ x.cuts k)
          let rc1 ← l3a_cond (!tmem)
                (l3a_crossFlowUpdate x k W rows cols e) (rows, cols)
          let rc2 ← l3a_cond (!hmem)
                (l3a_crossSlackUpdate x k W rc1.1 rc1.2 e) rc1
          l3a_cutScan2 x k W negW rc2.1 rc2.2 rest

def l3a_processCut {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (resBal : Fin n → V) (resCap : Fin m → V) (k : Fin L) (zero : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)) :
    Method (OpRet V) (V × (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) := do
  let p1 ← l3a_cutScan1 x resBal resCap k zero zero false (x.cuts k)
  let w := p1.1
  let num := p1.2.1
  let has := p1.2.2
  let nonempty := !(x.cuts k).isEmpty
  let g ← l3a_cond nonempty (do
        let q ← l3a_div num w
        l3a_div q x.h) zero
  let negW ← l3a_cond nonempty (l3a_sub zero w) zero
  let rc ← l3a_cond nonempty
        (l3a_cutScan2 x k w negW rows cols (x.cuts k)) (rows, cols)
  pure (g, rc.1, rc.2)

def l3a_cutLoop {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (resBal : Fin n → V) (resCap : Fin m → V) (zero : V) :
    (ks : List (Fin L)) →
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V)) →
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)) →
    (gc : Fin (L + J) → V) →
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V)) × (Fin (L + J) → V))
  | [], rows, cols, gc => pure (rows, cols, gc)
  | k :: ks, rows, cols, gc => do
      let pr ← l3a_processCut x resBal resCap k zero rows cols
      let gc' := Function.update gc (l3a_pCut k) pr.1
      l3a_cutLoop x resBal resCap zero ks pr.2.1 pr.2.2 gc'

/-! ### Load column entries and g-loads -/

def l3a_flowLoadEntry {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (zero four : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V))) := do
  let j := x.group e
  let den ← l3a_mul four (x.load j)
  let p ← l3a_mul (x.flow e) (x.coeff e)
  let q ← l3a_div p den
  let val ← l3a_sub zero q
  let av ← l3a_abs val
  let col := l3a_pLoad j
  let c := l3a_cFlow e
  let entry : Fin (L + J) × V × V := (col, val, av)
  let cols' := Function.update cols col (cols col ++ [(l3a_bFlow e, av)])
  pure (Function.update rows c (rows c ++ [entry]), cols')

def l3a_flowLoadLoop {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (zero four : V) :
    (es : List (Fin m)) →
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V)) →
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)) →
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V)))
  | [], rows, cols => pure (rows, cols)
  | e :: es, rows, cols => do
      let rc ← l3a_flowLoadEntry x zero four rows cols e
      l3a_flowLoadLoop x zero four es rc.1 rc.2

def l3a_loadEntry {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (four quarter : V) (resLoad : Fin J → V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (gc : Fin (L + J) → V) (j : Fin J) :
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V)) × (Fin (L + J) → V)) := do
  let col := l3a_pLoad j
  let av ← l3a_abs quarter
  let entry : Fin (L + J) × V × V := (col, quarter, av)
  let rows' := Function.update rows (l3a_cLoad j) (rows (l3a_cLoad j) ++ [entry])
  let cols' := Function.update cols col
    (cols col ++ [(l3a_bLoad (x.blockOf j), av)])
  let den ← l3a_mul four (x.load j)
  let q ← l3a_div (resLoad j) den
  let g ← l3a_div q x.h
  let gc' := Function.update gc col g
  pure (rows', cols', gc')

def l3a_loadLoop {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (four quarter : V) (resLoad : Fin J → V) :
    (js : List (Fin J)) →
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V)) →
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)) →
    (gc : Fin (L + J) → V) →
    Method (OpRet V) ((Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
      (Fin (L + J) → List (Fin (m + (m + K)) × V)) × (Fin (L + J) → V))
  | [], rows, cols, gc => pure (rows, cols, gc)
  | j :: js, rows, cols, gc => do
      let rc ← l3a_loadEntry x four quarter resLoad rows cols gc j
      l3a_loadLoop x four quarter resLoad js rc.1 rc.2.1 rc.2.2

/-! ### Prefix sums along a column -/

def l3a_prefixLoopM {V : Type} (acc : V) : (vals : List V) →
    Method (OpRet V) {pre : List V // pre.length = vals.length + 1}
  | [] => pure ⟨[acc], rfl⟩
  | v :: vs => do
      let acc' ← l3a_add acc v
      let res ← l3a_prefixLoopM acc' vs
      pure ⟨acc :: res.1, by simp [res.2]⟩

/-! ### Final assembly -/

def l3a_mkOut {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (zero loVal : V)
    (coefs : Fin (m + (m + J)) → V × V × V)
    (f0 : Fin (m + (m + K)) → V)
    (gArr : Fin (L + J) → V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (sortedCols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (preLists : Fin (L + J) → List V) :
    SysData V (m + (m + J)) (L + J) (m + (m + K)) ×
      FCoefs V (m + (m + J)) :=
  let aArr : Fin (m + (m + J)) → V := fun c => (coefs c).1
  let bArr : Fin (m + (m + J)) → V := fun c => (coefs c).2.1
  let kArr : Fin (m + (m + J)) → V := fun c => (coefs c).2.2
  let d : SysData V (m + (m + J)) (L + J) (m + (m + K)) :=
    { coord := l3a_coordOfBlock x
      rowLen := fun c => (rows c).length
      rowCol := fun c (i : Fin (rows c).length) => ((rows c).get i).1
      rowVal := fun c (i : Fin (rows c).length) => ((rows c).get i).2.1
      rowAbs := fun c (i : Fin (rows c).length) => ((rows c).get i).2.2
      colLen := fun j => (sortedCols j).length
      colBlk := fun j (i : Fin (sortedCols j).length) => ((sortedCols j).get i).1
      colPre := fun j (i : Fin ((sortedCols j).length + 1)) =>
        (preLists j).getD i.val zero
      g := gArr
      F0 := f0
      lo := fun _ => loVal
      mu := x.mu }
  (d, (aArr, bArr, kArr))

def l3a_buildDataM {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) :
    Method (OpRet V) (SysData V (m + (m + J)) (L + J) (m + (m + K)) ×
      FCoefs V (m + (m + J))) := do
  let zero ← l3a_const 0
  let one ← l3a_const 1
  let negOne ← l3a_const (-1)
  let four ← l3a_const 4
  let quarter ← l3a_const (1 / 4)
  let denomAH ← l3a_mul x.alpha x.h
  let resBal ← l3a_buildFinArray (fun v => l3a_resBalVertex x zero v)
    (fun _ => zero) (List.finRange n)
  let resCap ← l3a_buildFinArray (fun e => l3a_resCap x e)
    (fun _ => zero) (List.finRange m)
  let resLoad ← l3a_buildFinArray (fun j => l3a_resLoadVertex x zero j)
    (fun _ => zero) (List.finRange J)
  let coefs ← l3a_buildFinArray (fun c => l3a_coefAt x one denomAH c)
    (fun _ => (zero, zero, zero)) (List.finRange (m + (m + J)))
  let N := m + (m + J)
  let p := L + J
  let q := m + (m + K)
  let f0coord ← l3a_buildFinArray
    (fun c => l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)
    (fun _ => zero) (List.finRange N)
  let f0 ← l3a_f0Loop (l3a_blockOfCoord x) f0coord (List.finRange N)
    (fun _ => zero)
  let rows0 : Fin N → List (Fin p × V × V) := fun _ => []
  let cols0 : Fin p → List (Fin q × V) := fun _ => []
  let gc0 : Fin p → V := fun _ => zero
  let st1 ← l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0
  let rows1 := st1.1
  let cols1 := st1.2.1
  let gc1 := st1.2.2
  let rc2 ← l3a_flowLoadLoop x zero four (List.finRange m) rows1 cols1
  let rows2 := rc2.1
  let cols2 := rc2.2
  let st3 ← l3a_loadLoop x four quarter resLoad (List.finRange J) rows2 cols2 gc1
  let rows3 := st3.1
  let cols3 := st3.2.1
  let gc3 := st3.2.2
  let sortedCols : Fin p → List (Fin q × V) := fun j =>
    List.mergeSort (cols3 j) (fun a b : Fin q × V => a.1 ≤ b.1)
  let preLists ← l3a_buildFinArray
    (fun j => l3a_prefixLoopM zero ((sortedCols j).map Prod.snd))
    (fun _ => []) (List.finRange p)
  let loVal ← l3a_div negOne x.h
  pure (l3a_mkOut x zero loVal coefs f0 gc3 rows3 sortedCols preLists)


/-- The edges incident to a split-graph vertex: for an original vertex its incident edges,
for the midpoint of edge `e` just `e` (both split edges of `e`). -/
def vinc {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) (u : Fin (n + m)) : List (Fin m) :=
  Fin.addCases (fun v => x.inc v) (fun e => [e]) u

/-- The build (yours). -/
def buildDataM {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K) :
    Method (OpRet V) (SysData V (m + (m + J)) (L + J) (m + (m + K)) × FCoefs V (m + (m + J))) :=
  l3a_buildDataM x

-- Sketch (correctness): compute, in order, the residual `A X − rhs` (inflow of the flows minus
-- shifted demand at vertices: scan `inc`; flow + slack − cap; load − Σ_group coeff·flow), per
-- cut k a membership mark, `W_k` (scan incident split edges of the members), `g_k`, the rows
-- (for each cut k and each crossing split edge, append (k, value) to the row of its flow/slack
-- coordinate; flows also get the load column of their group; loads their own load column),
-- `rowAbs`, the column lists (`colBlk` sorted increasing, `colPre` prefix sums of |entries|),
-- `coord` (block i ↦ its coordinate; loads via `blockInv`), `F0 i = |F(0)_c|` (closed form at
-- t = 0), `lo = −1/h`, `mu`, and the coefficients `coefA/coefB/coefK` along `numC`. Prove each
-- `SysData.Rep` component from the definitions of `system`, `reindexE`, `colQ`, `priceOf`,
-- `loadPrice`, `AT`, `A`, `rhs`, `boundary` (`Equiv.symm_apply_apply` cancels
-- `Fintype.equivFin`) and `Ipm.Saddle.F_closed`.
/-! ### Cost accounting for the build helpers -/

lemma l3a_buildFinArray_within_var {V A : Type} {N : ℕ}
    (f : Fin N → Method (OpRet V) A) (init : Fin N → A) (hCost : ℕ)
    (cost : Fin N → ℕ)
    (hf : ∀ i, (f i).Within (opFee hCost) (cost i)) :
    ∀ l : List (Fin N),
      (l3a_buildFinArray f init l).Within (opFee hCost) (l.map cost).sum := by
  intro l
  induction l generalizing init with
  | nil => exact Method.within_pure _ _
  | cons a as ih =>
      unfold l3a_buildFinArray
      have h := (hf a).bind (m := (as.map cost).sum) (fun val =>
        ih (Function.update init a val))
      have hsum : ((a :: as).map cost).sum = cost a + (as.map cost).sum := by
        simp
      rw [hsum]
      exact h

lemma l3a_sumInflowList_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (v : Fin n) (z0 : V) (hCost : ℕ) :
    ∀ es : List (Fin m),
      (l3a_sumInflowList x v z0 es).Within (opFee hCost) es.length := by
  intro es
  induction es with
  | nil => exact Method.within_pure _ _
  | cons e es ih =>
      simp only [l3a_sumInflowList]
      refine (ih.bind (m := 1) ?_)
      intro rest
      split_ifs
      · exact Method.within_pure _ _
      · exact l3a_add_within _ _ hCost
      · exact l3a_sub_within _ _ hCost
      · exact Method.within_pure _ _

lemma l3a_resBalVertex_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (z0 : V) (v : Fin n) (hCost : ℕ) :
    (l3a_resBalVertex x z0 v).Within (opFee hCost) ((x.inc v).length + 1) := by
  unfold l3a_resBalVertex
  refine (l3a_sumInflowList_within x v z0 hCost (x.inc v)).bind (m := 1) ?_
  intro s
  exact l3a_sub_within _ _ hCost

lemma l3a_resCap_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (e : Fin m) (hCost : ℕ) :
    (l3a_resCap x e).Within (opFee hCost) 2 := by
  unfold l3a_resCap
  refine ((l3a_add_within (x.flow e) (x.slack e) hCost).bind (m := 1) ?_)
  intro s
  exact l3a_sub_within _ _ hCost

lemma l3a_Pmembers_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (z0 : V) (hCost : ℕ) :
    ∀ es : List (Fin m),
      (l3a_Pmembers x z0 es).Within (opFee hCost) (2 * es.length) := by
  intro es
  induction es with
  | nil => exact Method.within_pure _ _
  | cons e es ih =>
      simp only [l3a_Pmembers]
      refine (ih.bind (m := 2) ?_)
      intro rest
      refine ((l3a_mul_within (x.coeff e) (x.flow e) hCost).bind (m := 1) ?_)
      intro t
      exact l3a_add_within _ _ hCost

lemma l3a_resLoadVertex_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (z0 : V) (j : Fin J) (hCost : ℕ) :
    (l3a_resLoadVertex x z0 j).Within (opFee hCost) (2 * (x.members j).length + 1) := by
  unfold l3a_resLoadVertex
  refine (l3a_Pmembers_within x z0 hCost (x.members j)).bind (m := 1) ?_
  intro s
  exact l3a_sub_within _ _ hCost

lemma l3a_coefAt_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (one denomAH : V) (c : Fin (m + (m + J)))
    (hCost : ℕ) :
    (l3a_coefAt x one denomAH c).Within (opFee hCost) 7 := by
  unfold l3a_coefAt
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      simp only [h]
      refine ((l3a_div_within (x.flow e) denomAH hCost).bind (m := 6) ?_)
      intro a
      refine ((l3a_sub_within _ _ hCost).bind (m := 5) ?_)
      intro hd
      refine ((l3a_add_within _ _ hCost).bind (m := 4) ?_)
      intro hc
      refine ((l3a_mul_within _ _ hCost).bind (m := 3) ?_)
      intro cl
      refine ((l3a_sub_within _ _ hCost).bind (m := 2) ?_)
      intro atv
      refine ((l3a_sub_within _ _ hCost).bind (m := 1) ?_)
      intro b
      refine ((l3a_div_within _ _ hCost).bind (m := 0) ?_)
      intro k
      exact Method.within_pure _ _
  | inr rest =>
      simp only [h]
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          simp only [h2]
          refine ((l3a_div_within (x.slack e) denomAH hCost).bind (m := 6) ?_)
          intro a
          refine ((l3a_sub_within _ _ hCost).bind (m := 5) ?_)
          intro b
          refine ((l3a_div_within _ _ hCost).bind (m := 4) ?_)
          intro k
          exact Method.within_pure _ _
      | inr j =>
          simp only [h2]
          refine ((l3a_div_within (x.load j) denomAH hCost).bind (m := 6) ?_)
          intro a
          refine ((l3a_mul_within _ _ hCost).bind (m := 5) ?_)
          intro tw
          refine ((l3a_add_within _ _ hCost).bind (m := 4) ?_)
          intro twc
          refine ((l3a_sub_within _ _ hCost).bind (m := 3) ?_)
          intro b
          refine ((l3a_const_within _ hCost).bind (m := 2) ?_)
          intro gs
          refine ((l3a_div_within _ _ hCost).bind (m := 1) ?_)
          intro k
          exact Method.within_pure _ _

lemma l3a_f0Coord_within {V : Type} (a b k : V) (hCost : ℕ) :
    (l3a_f0Coord a b k).Within (opFee hCost) 3 := by
  unfold l3a_f0Coord
  refine ((l3a_sub_within b k hCost).bind (m := 2) ?_)
  intro d
  refine ((l3a_mul_within a d hCost).bind (m := 1) ?_)
  intro m
  refine ((l3a_abs_within m hCost).bind (m := 0) ?_)
  intro z
  exact Method.within_pure _ _

lemma l3a_f0Loop_within {V : Type} {N q : ℕ} (blockOf : Fin N → Fin q)
    (vals : Fin N → V) (hCost : ℕ) :
    ∀ (cs : List (Fin N)) (arr : Fin q → V),
      (l3a_f0Loop blockOf vals cs arr).Within (opFee hCost) cs.length := by
  intro cs
  induction cs with
  | nil => intro arr; exact Method.within_pure _ _
  | cons c cs ih =>
      intro arr
      simp only [l3a_f0Loop]
      refine (((l3a_add_within _ _ hCost).bind (m := cs.length) ?_).mono ?_)
      · intro nv
        exact ih _
      · simp [List.length_cons]
        omega

lemma l3a_crossFlowUpdate_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) (hCost : ℕ) :
    (l3a_crossFlowUpdate x k denom rows cols e).Within (opFee hCost) 2 := by
  unfold l3a_crossFlowUpdate
  refine ((l3a_div_within (x.flow e) denom hCost).bind (m := 1) ?_)
  intro val
  refine ((l3a_abs_within val hCost).bind (m := 0) ?_)
  intro av
  exact Method.within_pure _ _

lemma l3a_crossSlackUpdate_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) (hCost : ℕ) :
    (l3a_crossSlackUpdate x k denom rows cols e).Within (opFee hCost) 2 := by
  unfold l3a_crossSlackUpdate
  refine ((l3a_div_within (x.slack e) denom hCost).bind (m := 1) ?_)
  intro val
  refine ((l3a_abs_within val hCost).bind (m := 0) ?_)
  intro av
  exact Method.within_pure _ _

lemma l3a_cutIncPass1_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resCap : Fin m → V) (k : Fin L) (v : Fin n)
    (w num : V) (has : Bool) (hCost : ℕ) :
    ∀ es : List (Fin m),
      (l3a_cutIncPass1 x resCap k v w num has es).Within (opFee hCost) (3 * es.length) := by
  intro es
  induction es generalizing w num has with
  | nil => exact Method.within_pure _ _
  | cons e es ih =>
      simp only [l3a_cutIncPass1]
      have hnum : (l3a_cond (decide (x.head e = v))
          (l3a_sub num (resCap e)) num).Within (opFee hCost) 1 :=
        l3a_cond_within _ _ _ _ _ (l3a_sub_within _ _ hCost)
      refine (((hnum.bind (m := 1 + (1 + 3 * es.length)) ?_).mono ?_))
      · intro num1
        have hwh1 : (l3a_cond
            (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
            (do
              let w' ← l3a_add w (x.flow e)
              pure (w', true)) (w, has)).Within (opFee hCost) 1 :=
          l3a_cond_within _ _ _ _ _ (by
            refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
            intro w'
            exact Method.within_pure _ _)
        refine (((hwh1.bind (m := 1 + 3 * es.length) ?_).mono ?_))
        · intro wh1
          have hwh2 : (l3a_cond
              (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
              (do
                let w' ← l3a_add wh1.1 (x.slack e)
                pure (w', true)) wh1).Within (opFee hCost) 1 :=
            l3a_cond_within _ _ _ _ _ (by
              refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
              intro w'
              exact Method.within_pure _ _)
          refine ((hwh2.bind (m := 3 * es.length) ?_))
          intro wh2
          exact ih wh2.1 num1 wh2.2
        · simp
      · simp [List.length_cons]; nlinarith

lemma l3a_cutIncPass2_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (W negW : V) (v : Fin n)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (hCost : ℕ) :
    ∀ es : List (Fin m),
      (l3a_cutIncPass2 x k W negW v rows cols es).Within (opFee hCost) (4 * es.length) := by
  intro es
  induction es generalizing rows cols with
  | nil => exact Method.within_pure _ _
  | cons e es ih =>
      simp only [l3a_cutIncPass2]
      have h1 : (l3a_cond
          (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
          (l3a_crossFlowUpdate x k negW rows cols e) (rows, cols)).Within
          (opFee hCost) 2 :=
        l3a_cond_within _ _ _ _ _ (l3a_crossFlowUpdate_within x k negW rows cols e hCost)
      refine (((h1.bind (m := 2 + 4 * es.length) ?_).mono ?_))
      · intro rc1
        have h2 : (l3a_cond
            (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
            (l3a_crossSlackUpdate x k negW rc1.1 rc1.2 e) rc1).Within
            (opFee hCost) 2 :=
          l3a_cond_within _ _ _ _ _ (l3a_crossSlackUpdate_within x k negW rc1.1 rc1.2 e hCost)
        refine ((h2.bind (m := 4 * es.length) ?_))
        intro rc2
        exact ih rc2.1 rc2.2
      · simp [List.length_cons]; nlinarith

lemma l3a_cutScan1_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (k : Fin L) (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    ∀ (us : List (Fin (n + m))) (w num : V) (has : Bool),
      (l3a_cutScan1 x resBal resCap k w num has us).Within (opFee hCost)
        ((3 * deg + 3) * us.length) := by
  intro us
  induction us with
  | nil => intro w num has; exact Method.within_pure _ _
  | cons u us ih =>
      intro w num has
      unfold l3a_cutScan1
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          have hinc : (l3a_cutIncPass1 x resCap k v w num has (x.inc v)).Within
              (opFee hCost) (3 * deg) :=
            (l3a_cutIncPass1_within x resCap k v w num has hCost (x.inc v)).mono
              (Nat.mul_le_mul_left 3 (hdeg v))
          -- Need add first; rewrite goal with num1 after add.
          refine (((l3a_add_within num (resBal v) hCost).bind
            (m := 3 * deg + (3 * deg + 3) * us.length) ?_).mono ?_)
          · intro num1
            refine ((l3a_cutIncPass1_within x resCap k v w num1 has hCost (x.inc v)).mono
              (Nat.mul_le_mul_left 3 (hdeg v) : 3 * (x.inc v).length ≤ 3 * deg) |>.bind
                (m := (3 * deg + 3) * us.length) ?_)
            intro st
            exact ih st.1 st.2.1 st.2.2
          · simp [List.length_cons]
            nlinarith
      | inr e =>
          simp only [h]
          refine (((l3a_add_within num (resCap e) hCost).bind
            (m := 1 + (1 + (3 * deg + 3) * us.length)) ?_).mono ?_)
          · intro num1
            have h1 : (l3a_cond (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k))
                (do
                  let w' ← l3a_add w (x.flow e)
                  pure (w', true)) (w, has)).Within (opFee hCost) 1 :=
              l3a_cond_within _ _ _ _ _ (by
                refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
                intro w'
                exact Method.within_pure _ _)
            refine (((h1.bind (m := 1 + (3 * deg + 3) * us.length) ?_).mono ?_))
            · intro wh1
              have h2 : (l3a_cond (!decide (l3a_origIdx (x.head e) ∈ x.cuts k))
                  (do
                    let w' ← l3a_add wh1.1 (x.slack e)
                    pure (w', true)) wh1).Within (opFee hCost) 1 :=
                l3a_cond_within _ _ _ _ _ (by
                  refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
                  intro w'
                  exact Method.within_pure _ _)
              refine ((h2.bind (m := (3 * deg + 3) * us.length) ?_))
              intro wh2
              exact ih wh2.1 num1 wh2.2
            · nlinarith
          · simp [List.length_cons]
            nlinarith

lemma l3a_cutScan2_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (W negW : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    ∀ (us : List (Fin (n + m))),
      (l3a_cutScan2 x k W negW rows cols us).Within (opFee hCost)
        ((4 * deg + 4) * us.length) := by
  intro us
  induction us generalizing rows cols with
  | nil => exact Method.within_pure _ _
  | cons u us ih =>
      unfold l3a_cutScan2
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          have hinc : (l3a_cutIncPass2 x k W negW v rows cols (x.inc v)).Within
              (opFee hCost) (4 * deg) :=
            (l3a_cutIncPass2_within x k W negW v rows cols hCost (x.inc v)).mono
              (Nat.mul_le_mul_left 4 (hdeg v))
          refine (((hinc.bind (m := (4 * deg + 4) * us.length) ?_).mono ?_))
          · intro rc
            exact ih rc.1 rc.2
          · simp [List.length_cons]
            nlinarith
      | inr e =>
          simp only [h]
          have h1 : (l3a_cond (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k))
              (l3a_crossFlowUpdate x k W rows cols e) (rows, cols)).Within
              (opFee hCost) 2 :=
            l3a_cond_within _ _ _ _ _ (l3a_crossFlowUpdate_within x k W rows cols e hCost)
          refine (((h1.bind (m := 2 + (4 * deg + 4) * us.length) ?_).mono ?_))
          · intro rc1
            have h2 : (l3a_cond (!decide (l3a_origIdx (x.head e) ∈ x.cuts k))
                (l3a_crossSlackUpdate x k W rc1.1 rc1.2 e) rc1).Within
                (opFee hCost) 2 :=
              l3a_cond_within _ _ _ _ _ (l3a_crossSlackUpdate_within x k W rc1.1 rc1.2 e hCost)
            refine ((h2.bind (m := (4 * deg + 4) * us.length) ?_))
            intro rc2
            exact ih rc2.1 rc2.2
          · simp [List.length_cons]
            nlinarith

lemma l3a_len_pos_of_isEmpty_false {α : Type} (l : List α)
    (h : l.isEmpty = false) : 1 ≤ l.length := by
  cases l with
  | nil => simp at h
  | cons _ _ => simp

lemma l3a_len_zero_of_isEmpty_true {α : Type} (l : List α)
    (h : l.isEmpty = true) : l.length = 0 := by
  cases l <;> simp_all

lemma l3a_processCut_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (k : Fin L) (zero : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    (l3a_processCut x resBal resCap k zero rows cols).Within (opFee hCost)
      (8 * (deg + 2) * (x.cuts k).length) := by
  unfold l3a_processCut
  refine (((l3a_cutScan1_within x resBal resCap k deg hdeg hCost
    (x.cuts k) zero zero false).bind
      (m := 4 * (deg + 2) * (x.cuts k).length) ?_).mono ?_)
  · intro p1
    dsimp only
    have hg : (l3a_cond (!(x.cuts k).isEmpty) (do
          let q ← l3a_div p1.2.1 p1.1
          l3a_div q x.h) zero).Within (opFee hCost)
        (if !(x.cuts k).isEmpty then 2 else 0) :=
      l3a_cond_within_ite _ _ _ hCost 2 (by
        refine ((l3a_div_within p1.2.1 p1.1 hCost).bind (m := 1) ?_)
        intro q
        exact l3a_div_within q x.h hCost)
    refine (((hg.bind (m := if !(x.cuts k).isEmpty then
        1 + 4 * (deg + 1) * (x.cuts k).length else 0) ?_).mono ?_))
    · intro g
      have hneg : (l3a_cond (!(x.cuts k).isEmpty) (l3a_sub zero p1.1) zero).Within
          (opFee hCost) (if !(x.cuts k).isEmpty then 1 else 0) :=
        l3a_cond_within_ite _ _ _ hCost 1 (l3a_sub_within zero p1.1 hCost)
      refine (((hneg.bind (m := if !(x.cuts k).isEmpty then
          4 * (deg + 1) * (x.cuts k).length else 0) ?_).mono ?_))
      · intro negW
        have hscan : (l3a_cond (!(x.cuts k).isEmpty)
            (l3a_cutScan2 x k p1.1 negW rows cols (x.cuts k)) (rows, cols)).Within
            (opFee hCost)
              (if !(x.cuts k).isEmpty then
                4 * (deg + 1) * (x.cuts k).length else 0) :=
          l3a_cond_within_ite _ _ _ hCost (4 * (deg + 1) * (x.cuts k).length)
            (l3a_cutScan2_within x k p1.1 negW rows cols deg hdeg hCost (x.cuts k))
        refine ((hscan.bind (m := 0) ?_))
        intro rc
        exact Method.within_pure _ _
      · cases hb : (x.cuts k).isEmpty
        · have hpos := l3a_len_pos_of_isEmpty_false (x.cuts k) hb
          simp only [hb, Bool.not_false, if_true]
          nlinarith
        · simp [hb]
    · cases hb : (x.cuts k).isEmpty
      · have hpos := l3a_len_pos_of_isEmpty_false (x.cuts k) hb
        simp only [hb, Bool.not_false, if_true]
        nlinarith
      · simp [hb]
  · cases hb : (x.cuts k).isEmpty
    · have hpos := l3a_len_pos_of_isEmpty_false (x.cuts k) hb
      nlinarith
    · have hlen := l3a_len_zero_of_isEmpty_true (x.cuts k) hb
      nlinarith

lemma l3a_cutLoop_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (zero : V) (deg : ℕ) (hdeg : ∀ v, (x.inc v).length ≤ deg) (hCost : ℕ) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
      (gc : Fin (L + J) → V),
      (l3a_cutLoop x resBal resCap zero ks rows cols gc).Within (opFee hCost)
        (8 * (deg + 2) * (ks.map (fun k => (x.cuts k).length)).sum) := by
  intro ks
  induction ks with
  | nil => intro rows cols gc; exact Method.within_pure _ _
  | cons k ks ih =>
      intro rows cols gc
      simp only [l3a_cutLoop]
      refine (((l3a_processCut_within x resBal resCap k zero rows cols deg hdeg hCost).bind
        (m := 8 * (deg + 2) * (ks.map (fun k => (x.cuts k).length)).sum) ?_).mono ?_)
      · intro pr
        exact ih pr.2.1 pr.2.2 _
      · simp only [List.map_cons, List.sum_cons]
        nlinarith

lemma l3a_flowLoadEntry_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (zero four : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) (hCost : ℕ) :
    (l3a_flowLoadEntry x zero four rows cols e).Within (opFee hCost) 5 := by
  unfold l3a_flowLoadEntry
  refine ((l3a_mul_within _ _ hCost).bind (m := 4) ?_)
  intro den
  refine ((l3a_mul_within _ _ hCost).bind (m := 3) ?_)
  intro p
  refine ((l3a_div_within _ _ hCost).bind (m := 2) ?_)
  intro q
  refine ((l3a_sub_within _ _ hCost).bind (m := 1) ?_)
  intro val
  refine ((l3a_abs_within _ hCost).bind (m := 0) ?_)
  intro av
  exact Method.within_pure _ _

lemma l3a_flowLoadLoop_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (zero four : V) (hCost : ℕ) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)),
      (l3a_flowLoadLoop x zero four es rows cols).Within (opFee hCost)
        (5 * es.length) := by
  intro es
  induction es with
  | nil => intro rows cols; exact Method.within_pure _ _
  | cons e es ih =>
      intro rows cols
      simp only [l3a_flowLoadLoop]
      refine (((l3a_flowLoadEntry_within x zero four rows cols e hCost).bind
        (m := 5 * es.length) ?_).mono ?_)
      · intro rc
        exact ih rc.1 rc.2
      · simp [List.length_cons]
        omega

lemma l3a_loadEntry_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (four quarter : V) (resLoad : Fin J → V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (gc : Fin (L + J) → V) (j : Fin J) (hCost : ℕ) :
    (l3a_loadEntry x four quarter resLoad rows cols gc j).Within (opFee hCost) 4 := by
  unfold l3a_loadEntry
  refine ((l3a_abs_within quarter hCost).bind (m := 3) ?_)
  intro av
  refine ((l3a_mul_within _ _ hCost).bind (m := 2) ?_)
  intro den
  refine ((l3a_div_within _ _ hCost).bind (m := 1) ?_)
  intro q
  refine ((l3a_div_within _ _ hCost).bind (m := 0) ?_)
  intro g
  exact Method.within_pure _ _

lemma l3a_loadLoop_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (four quarter : V) (resLoad : Fin J → V)
    (hCost : ℕ) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
      (gc : Fin (L + J) → V),
      (l3a_loadLoop x four quarter resLoad js rows cols gc).Within (opFee hCost)
        (4 * js.length) := by
  intro js
  induction js with
  | nil => intro rows cols gc; exact Method.within_pure _ _
  | cons j js ih =>
      intro rows cols gc
      simp only [l3a_loadLoop]
      refine (((l3a_loadEntry_within x four quarter resLoad rows cols gc j hCost).bind
        (m := 4 * js.length) ?_).mono ?_)
      · intro rc
        exact ih rc.1 rc.2.1 rc.2.2
      · simp [List.length_cons]
        omega

lemma l3a_prefixLoopM_within {V : Type} (acc : V) (hCost : ℕ) :
    ∀ vals : List V,
      (l3a_prefixLoopM acc vals).Within (opFee hCost) vals.length := by
  intro vals
  induction vals generalizing acc with
  | nil => exact Method.within_pure _ _
  | cons v vs ih =>
      simp only [l3a_prefixLoopM]
      refine (((l3a_add_within acc v hCost).bind (m := vs.length) ?_).mono ?_)
      · intro acc'
        refine (((ih acc').bind (m := 0) ?_))
        intro res
        exact Method.within_pure _ _
      · simp [List.length_cons]
        omega

/-! ### Numbering and reindex helpers for task L3a -/

lemma l3a_numC_flow {I : BlockInstance} (e : Fin I.m) :
    numC I (.inl e) = l3a_cFlow e := by
  simp [numC, l3a_cFlow, Equiv.sumCongr]

lemma l3a_numC_slack {I : BlockInstance} (e : Fin I.m) :
    numC I (.inr (.inl e)) = l3a_cSlack e := by
  simp [numC, l3a_cSlack, Equiv.sumCongr]

lemma l3a_numC_load {I : BlockInstance} (j : Fin I.J) :
    numC I (.inr (.inr j)) = l3a_cLoad j := by
  simp [numC, l3a_cLoad, Equiv.sumCongr]

lemma l3a_numP_cut {I : BlockInstance} {L : ℕ} (k : Fin L) :
    numP I L (.inl k) = l3a_pCut k := by
  simp [numP, l3a_pCut]

lemma l3a_numP_load {I : BlockInstance} {L : ℕ} (j : Fin I.J) :
    numP I L (.inr j) = l3a_pLoad j := by
  simp [numP, l3a_pLoad]

lemma l3a_numB_flow {I : BlockInstance} (e : Fin I.m) :
    numB I (.inl e) = l3a_bFlow e := by
  simp [numB, l3a_bFlow, Equiv.sumCongr]

lemma l3a_numB_slack {I : BlockInstance} (e : Fin I.m) :
    numB I (.inr (.inl e)) = l3a_bSlack e := by
  simp [numB, l3a_bSlack, Equiv.sumCongr]

lemma l3a_numB_load {I : BlockInstance} (k : Fin I.K) :
    numB I (.inr (.inr k)) = l3a_bLoad k := by
  simp [numB, l3a_bLoad, Equiv.sumCongr]

lemma l3a_numC_symm_flow {I : BlockInstance} (e : Fin I.m) :
    (numC I).symm (l3a_cFlow e) = .inl e := by
  rw [← l3a_numC_flow, Equiv.symm_apply_apply]

lemma l3a_numC_symm_slack {I : BlockInstance} (e : Fin I.m) :
    (numC I).symm (l3a_cSlack e) = .inr (.inl e) := by
  rw [← l3a_numC_slack, Equiv.symm_apply_apply]

lemma l3a_numC_symm_load {I : BlockInstance} (j : Fin I.J) :
    (numC I).symm (l3a_cLoad j) = .inr (.inr j) := by
  rw [← l3a_numC_load, Equiv.symm_apply_apply]

lemma l3a_finSum_symm_cFlow {m J : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_cFlow (J := J) e) = Sum.inl e := by
  simp [l3a_cFlow]

lemma l3a_finSum_symm_cSlack {m J : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_cSlack (m := m) (J := J) e) =
      Sum.inr (Fin.castAdd J e) := by
  simp [l3a_cSlack]

lemma l3a_finSum_symm_cLoad {m J : ℕ} (j : Fin J) :
    finSumFinEquiv.symm (l3a_cLoad (m := m) j) =
      Sum.inr (Fin.natAdd m j) := by
  simp [l3a_cLoad]

lemma l3a_finSum_symm_cSlack' {m J : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd J e) = Sum.inl e := by simp

lemma l3a_finSum_symm_cLoad' {m J : ℕ} (j : Fin J) :
    finSumFinEquiv.symm (Fin.natAdd m j) = Sum.inr j := by simp

lemma l3a_system_M (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau)
    (d : I.Coord) (k : Fin 𝒞.length ⊕ Fin I.J) :
    (system X y st gC 𝒞 hyp hτ).M (Fintype.equivFin I.Coord d)
        (Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J) k) =
      X d * I.AT (colQ I X 𝒞 k) d := by
  simp [system, systemWith]

lemma l3a_system_blk (I : BlockInstance) (X : I.Coord → ℝ) (y : I.Row → ℝ)
    (st : I.Stage) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau) (d : I.Coord) :
    (system X y st gC 𝒞 hyp hτ).blk (Fintype.equivFin I.Coord d) =
      Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) (blkOf I d) := by
  simp [system, systemWith]

lemma l3a_reindexE_M {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    (c : Fin N') (k : Fin p') :
    (S.reindexE eN ep eq).M c k = S.M (eN.symm c) (ep.symm k) := rfl

lemma l3a_reindexE_blk {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    (c : Fin N') :
    (S.reindexE eN ep eq).blk c = eq (S.blk (eN.symm c)) := rfl

lemma l3a_reindexE_g {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    (k : Fin p') :
    (S.reindexE eN ep eq).g k = S.g (ep.symm k) := rfl

lemma l3a_reindexE_F {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    (r : Fin N' → ℝ) (c : Fin N') :
    (S.reindexE eN ep eq).F r c = S.F (fun d => r (eN d)) (eN.symm c) := rfl

lemma l3a_reindexE_lo {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q')
    (c : Fin N') :
    (S.reindexE eN ep eq).lo c = S.lo (eN.symm c) := rfl

lemma l3a_reindexE_mu {S : SaddleSystem} {N' p' q' : ℕ}
    (eN : Fin S.N ≃ Fin N') (ep : Fin S.p ≃ Fin p') (eq : Fin S.q ≃ Fin q') :
    (S.reindexE eN ep eq).mu = S.mu := rfl

lemma l3a_list_sum_toFinset {α β : Type} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (hl : l.Nodup) (f : α → β) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert]
    · rw [ih hl.2]
    · intro h
      exact hl.1 (List.mem_toFinset.mp h)

lemma l3a_link_done_ensures {Q J A : Type} {R : Q → Type} {T : J → Type}
    (impl : Method.Reduction R T) (x : A) (P : A → Prop) :
    ((Method.done x).link impl).Ensures P ↔ P x := Iff.rfl

lemma l3a_cond_spec {A : Type} (b : Bool) (p : Method (OpRet ℝ) A) (x : A)
    (P : A → Prop) (hp : (p.link exact).Ensures P) :
    ((l3a_cond b p x).link exact).Ensures (fun a => if b then P a else a = x) := by
  unfold l3a_cond
  cases b with
  | false =>
      change ((Method.done x : Method (OpRet ℝ) A).link exact).Ensures (fun a => a = x)
      rw [l3a_link_done_ensures]
  | true => exact hp

lemma l3a_cutIncPass1_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resCap : Fin m → ℝ) (k : Fin L) (v : Fin n)
    (w num : ℝ) (has : Bool) :
    ∀ es : List (Fin m),
      ((l3a_cutIncPass1 x resCap k v w num has es).link exact).Ensures
        (fun t =>
          t.1 = w + (es.map (fun e =>
            (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
            (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))).sum ∧
          t.2.1 = num + (es.map (fun e =>
            if x.head e = v then -resCap e else 0)).sum) := by
  intro es
  induction es generalizing w num has with
  | nil =>
    unfold l3a_cutIncPass1
    change ((Method.done (w, num, has) : Method (OpRet ℝ) _).link exact).Ensures _
    rw [l3a_link_done_ensures]
    simp
  | cons e es ih =>
    unfold l3a_cutIncPass1
    simp only [Method.link_bind, Method.ensures_bind]
    have hnum : ((l3a_cond (decide (x.head e = v))
        (l3a_sub num (resCap e)) num).link exact).Ensures
        (fun z => z = num + (if x.head e = v then -resCap e else 0)) := by
      refine (l3a_cond_spec (decide (x.head e = v))
        (l3a_sub num (resCap e)) num _ (l3a_sub_spec num (resCap e))).weaken ?_
      intro z hz
      by_cases hh : x.head e = v
      · have hb : decide (x.head e = v) = true := by simp [hh]
        simp only [hb, if_true] at hz
        rw [hz, if_pos hh]
        ring
      · have hb : decide (x.head e = v) = false := by simp [hh]
        simp only [hb, if_false] at hz
        rw [hz, if_neg hh]
        ring
    refine (hnum.weaken ?_)
    intro num1 hnum1
    have haddFlow : ((do
        let w' ← l3a_add w (x.flow e)
        pure (w', true) : Method (OpRet ℝ) (ℝ × Bool)).link exact).Ensures
        (fun p => p.1 = w + x.flow e) := by
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_add_spec w (x.flow e)).weaken ?_
      intro w' hw'
      change w' = w + x.flow e
      exact hw'
    have hwh1 : ((l3a_cond
        (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
        (do
          let w' ← l3a_add w (x.flow e)
          pure (w', true)) (w, has)).link exact).Ensures
        (fun p => p.1 = w +
          (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0)) := by
      refine (l3a_cond_spec _ _ _ _ haddFlow).weaken ?_
      intro p hp
      by_cases hc : x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k
      · have hb : (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k)) = true := by
          simp [hc.1, hc.2]
        simp only [hb, if_true] at hp
        rw [if_pos hc]
        exact hp
      · have hb : (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k)) = false := by
          by_cases ht : x.tail e = v
          · have hm : l3a_midIdx e ∈ x.cuts k := by
              by_contra hm; exact hc ⟨ht, hm⟩
            simp [ht, hm]
          · simp [ht]
        simp only [hb, if_false] at hp
        rw [if_neg hc, hp]
        simp
    refine (hwh1.weaken ?_)
    intro wh1 hwh1'
    have addSlackBranch : ((do
        let w' ← l3a_add wh1.1 (x.slack e)
        pure (w', true) : Method (OpRet ℝ) (ℝ × Bool)).link exact).Ensures
        (fun p => p.1 = wh1.1 + x.slack e) := by
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_add_spec wh1.1 (x.slack e)).weaken ?_
      intro w' hw'
      change w' = wh1.1 + x.slack e
      exact hw'
    have hwh2 : ((l3a_cond
        (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
        (do
          let w' ← l3a_add wh1.1 (x.slack e)
          pure (w', true)) wh1).link exact).Ensures
        (fun p => p.1 = wh1.1 +
          (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0)) := by
      refine (l3a_cond_spec _ _ _ _ addSlackBranch).weaken ?_
      intro p hp
      by_cases hc : x.head e = v ∧ l3a_midIdx e ∉ x.cuts k
      · have hb : (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k)) = true := by
          simp [hc.1, hc.2]
        simp only [hb, if_true] at hp
        rw [if_pos hc]
        exact hp
      · have hb : (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k)) = false := by
          by_cases hh : x.head e = v
          · have hm : l3a_midIdx e ∈ x.cuts k := by
              by_contra hm; exact hc ⟨hh, hm⟩
            simp [hh, hm]
          · simp [hh]
        simp only [hb, if_false] at hp
        rw [if_neg hc, hp]
        simp
    refine (hwh2.weaken ?_)
    intro wh2 hwh2'
    refine ((ih wh2.1 num1 wh2.2).weaken ?_)
    intro t ht
    rcases ht with ⟨h1, h2⟩
    constructor
    · rw [h1, hwh2', hwh1']
      simp only [List.map_cons, List.sum_cons]
      ring
    · rw [h2, hnum1]
      simp only [List.map_cons, List.sum_cons]
      ring

lemma l3a_sumInflowList_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (v : Fin n) (z0 : ℝ) :
    ∀ es : List (Fin m),
      ((l3a_sumInflowList x v z0 es).link exact).Ensures
        (fun r => r = z0 + (es.map (fun e =>
          (if x.head e = v then x.flow e else 0) -
            (if x.tail e = v then x.flow e else 0))).sum) := by
  intro es
  induction es with
  | nil =>
    unfold l3a_sumInflowList
    change ((Method.done z0 : Method (OpRet ℝ) ℝ).link exact).Ensures _
    rw [l3a_link_done_ensures]
    simp
  | cons e es ih =>
    unfold l3a_sumInflowList
    simp only [Method.link_bind, Method.ensures_bind]
    refine ih.weaken ?_
    intro rest hrest
    by_cases hh : x.head e = v
    · by_cases ht : x.tail e = v
      · simp only [if_pos hh, if_pos ht]
        change ((Method.done rest : Method (OpRet ℝ) ℝ).link exact).Ensures _
        rw [l3a_link_done_ensures]
        rw [hrest]
        simp only [List.map_cons, List.sum_cons, if_pos hh, if_pos ht]
        ring
      · simp only [if_pos hh, if_neg ht]
        refine (l3a_add_spec (x.flow e) rest).weaken ?_
        intro z hz
        rw [hz, hrest]
        simp only [List.map_cons, List.sum_cons, if_pos hh, if_neg ht]
        ring
    · by_cases ht : x.tail e = v
      · simp only [if_neg hh, if_pos ht]
        refine (l3a_sub_spec rest (x.flow e)).weaken ?_
        intro z hz
        rw [hz, hrest]
        simp only [List.map_cons, List.sum_cons, if_neg hh, if_pos ht]
        ring
      · simp only [if_neg hh, if_neg ht]
        change ((Method.done rest : Method (OpRet ℝ) ℝ).link exact).Ensures _
        rw [l3a_link_done_ensures]
        rw [hrest]
        simp only [List.map_cons, List.sum_cons, if_neg hh, if_neg ht]
        ring

lemma l3a_resBalVertex_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (z0 : ℝ) (v : Fin n) :
    ((l3a_resBalVertex x z0 v).link exact).Ensures
      (fun r => r = z0 + ((x.inc v).map (fun e =>
          (if x.head e = v then x.flow e else 0) -
            (if x.tail e = v then x.flow e else 0))).sum - x.sDemand v) := by
  unfold l3a_resBalVertex
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_sumInflowList_spec x v z0 (x.inc v)).weaken ?_
  intro s hs
  refine (l3a_sub_spec s (x.sDemand v)).weaken ?_
  intro r hr
  rw [hr, hs]

lemma l3a_resCap_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (e : Fin m) :
    ((l3a_resCap x e).link exact).Ensures
      (fun r => r = (x.flow e + x.slack e) - x.cap e) := by
  unfold l3a_resCap
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_add_spec (x.flow e) (x.slack e)).weaken ?_
  intro a ha
  refine (l3a_sub_spec a (x.cap e)).weaken ?_
  intro r hr
  rw [hr, ha]

lemma l3a_Pmembers_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (z0 : ℝ) :
    ∀ es : List (Fin m),
      ((l3a_Pmembers x z0 es).link exact).Ensures
        (fun r => r =
          (es.map (fun e => x.coeff e * x.flow e)).sum + z0) := by
  intro es
  induction es with
  | nil =>
    unfold l3a_Pmembers
    change ((Method.done z0 : Method (OpRet ℝ) ℝ).link exact).Ensures _
    rw [l3a_link_done_ensures]
    simp
  | cons e es ih =>
    unfold l3a_Pmembers
    simp only [Method.link_bind, Method.ensures_bind]
    refine ih.weaken ?_
    intro rest hrest
    refine (l3a_mul_spec (x.coeff e) (x.flow e)).weaken ?_
    intro t ht
    refine (l3a_add_spec t rest).weaken ?_
    intro r hr
    rw [hr, ht, hrest]
    simp only [List.map_cons, List.sum_cons]
    ring

lemma l3a_resLoadVertex_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (z0 : ℝ) (j : Fin J) :
    ((l3a_resLoadVertex x z0 j).link exact).Ensures
      (fun r => r = x.load j -
        ((x.members j).map (fun e => x.coeff e * x.flow e)).sum - z0) := by
  unfold l3a_resLoadVertex
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_Pmembers_spec x z0 (x.members j)).weaken ?_
  intro s hs
  refine (l3a_sub_spec (x.load j) s).weaken ?_
  intro r hr
  rw [hr, hs]
  ring

/-! ### Column-size bounds for cost accounting -/

def l3a_colSize {V : Type} {p q : ℕ} (cols : Fin p → List (Fin q × V)) : ℕ :=
  ∑ j, (cols j).length

lemma l3a_colSize_update {V : Type} {p q : ℕ}
    (cols : Fin p → List (Fin q × V)) (j : Fin p) (a : Fin q × V) :
    l3a_colSize (Function.update cols j (cols j ++ [a])) = l3a_colSize cols + 1 := by
  classical
  unfold l3a_colSize
  have hL : (∑ j', (Function.update cols j (cols j ++ [a]) j').length)
      = (cols j ++ [a]).length +
        ∑ j' ∈ (Finset.univ : Finset (Fin p)).erase j, (cols j').length := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j' hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hR : (∑ j', (cols j').length)
      = (cols j).length +
        ∑ j' ∈ (Finset.univ : Finset (Fin p)).erase j, (cols j').length := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hL, hR]
  simp
  omega

lemma l3a_cond_ensures {V A : Type} (b : Bool) (p : Method (OpRet V) A) (x : A)
    (P : A → Prop) (hf : P x) (ht : p.Ensures P) :
    (l3a_cond b p x).Ensures P := by
  unfold l3a_cond
  by_cases h : b = true
  · simp only [h, if_true]
    exact ht
  · have hb : b = false := by cases b <;> simp_all
    simp only [hb, if_false]
    exact hf

lemma l3a_cond_ensures_link {A : Type} (b : Bool) (p : Method (OpRet ℝ) A) (x : A)
    (P : A → Prop) (hf : b = false → P x)
    (ht : b = true → (p.link exact).Ensures P) :
    ((l3a_cond b p x).link exact).Ensures P := by
  unfold l3a_cond
  cases b with
  | false =>
      simp only [Bool.false_eq_true, if_false]
      change ((Method.done x : Method (OpRet ℝ) A).link exact).Ensures P
      rw [l3a_link_done_ensures]
      exact hf rfl
  | true =>
      simp only [if_true]
      exact ht rfl

lemma l3a_crossFlowUpdate_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    (l3a_crossFlowUpdate x k denom rows cols e).Ensures
      (fun out => l3a_colSize out.2 = l3a_colSize cols + 1) := by
  unfold l3a_crossFlowUpdate l3a_div l3a_abs
  simp only [Method.ensures_bind, Method.ensures_pure, Method.ensures_ask]
  intro val av
  exact l3a_colSize_update cols (l3a_pCut k) (l3a_bFlow e, av)

lemma l3a_crossSlackUpdate_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (denom : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    (l3a_crossSlackUpdate x k denom rows cols e).Ensures
      (fun out => l3a_colSize out.2 = l3a_colSize cols + 1) := by
  unfold l3a_crossSlackUpdate l3a_div l3a_abs
  simp only [Method.ensures_bind, Method.ensures_pure, Method.ensures_ask]
  intro val av
  exact l3a_colSize_update cols (l3a_pCut k) (l3a_bSlack e, av)

lemma l3a_cutIncPass2_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (W negW : V) (v : Fin n) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)),
      (l3a_cutIncPass2 x k W negW v rows cols es).Ensures
        (fun out => l3a_colSize out.2 ≤ l3a_colSize cols + 2 * es.length) := by
  intro es
  induction es with
  | nil =>
      intro rows cols
      unfold l3a_cutIncPass2
      rw [Method.ensures_pure]
      simp [l3a_colSize]
  | cons e es ih =>
      intro rows cols
      unfold l3a_cutIncPass2
      simp only [Method.ensures_bind, Method.ensures_pure]
      have hrec : ∀ rc :
          (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
            (Fin (L + J) → List (Fin (m + (m + K)) × V)),
          l3a_colSize rc.2 ≤ l3a_colSize cols + 2 →
          (l3a_cutIncPass2 x k W negW v rc.1 rc.2 es).Ensures
            (fun out => l3a_colSize out.2 ≤ l3a_colSize cols + 2 * (e :: es).length) := by
        intro rc hrc
        refine (ih rc.1 rc.2).weaken ?_
        intro out hout
        simp only [List.length_cons] at *
        omega
      have hcond2 : ∀ rc1 :
          (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
            (Fin (L + J) → List (Fin (m + (m + K)) × V)),
          l3a_colSize rc1.2 ≤ l3a_colSize cols + 1 →
          (l3a_cond (decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
            (l3a_crossSlackUpdate x k negW rc1.1 rc1.2 e) rc1).Ensures
            (fun rc2 => l3a_colSize rc2.2 ≤ l3a_colSize cols + 2) := by
        intro rc1 h1
        refine l3a_cond_ensures _ _ _ _ ?_ ?_
        · omega
        · refine (l3a_crossSlackUpdate_colSize x k negW rc1.1 rc1.2 e).weaken ?_
          intro out hout
          omega
      refine (l3a_cond_ensures
        (decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k))
        (l3a_crossFlowUpdate x k negW rows cols e) (rows, cols) _ ?_ ?_)
      · -- false branch
        have h0 : l3a_colSize (rows, cols).2 ≤ l3a_colSize cols + 1 := by
          dsimp only; omega
        refine ((hcond2 (rows, cols) h0).weaken ?_)
        intro rc2 h2
        exact hrec rc2 h2
      · -- true branch
        refine (l3a_crossFlowUpdate_colSize x k negW rows cols e).weaken ?_
        intro rc1 h1
        refine ((hcond2 rc1 (le_of_eq h1)).weaken ?_)
        intro rc2 h2
        exact hrec rc2 h2

/-! ### Cost accounting: main helper -/


/-! ### Helper specifications added for task L3a proofs -/

lemma l3a_finRange_sum {N : ℕ} (f : Fin N → ℕ) :
    ((List.finRange N).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange N)]
  simp [List.toFinset_finRange]

lemma l3a_finRange_sum_comm {N : ℕ} {α : Type} [AddCommMonoid α]
    (f : Fin N → α) :
    ((List.finRange N).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange N)]
  simp [List.toFinset_finRange]

lemma l3a_list_sum_incident {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (v : Fin n)
    (hinc : ∀ e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (hnd : (x.inc v).Nodup) :
    ((x.inc v).map (fun e =>
      (if x.head e = v then x.flow e else 0) -
        (if x.tail e = v then x.flow e else 0))).sum =
      ∑ e, ((if x.head e = v then x.flow e else 0) -
        (if x.tail e = v then x.flow e else 0)) := by
  rw [l3a_list_sum_toFinset _ hnd]
  have hset : (x.inc v).toFinset =
      Finset.univ.filter (fun e => x.tail e = v ∨ x.head e = v) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinc e
  rw [hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : x.tail e = v <;> by_cases hh : x.head e = v <;> simp [ht, hh]

lemma l3a_resBalVertex_spec' (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu)
    (v : Fin I.n) (z0 : ℝ) :
    ((l3a_resBalVertex x z0 v).link exact).Ensures
      (fun r => r = z0 + (I.A X (.inl v) - I.rhs (.inl v))) := by
  obtain ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, _, _, hxinc, hxincnd, _, _,
    _, hxcoeff, hxflow, hxslack, hxload, _, _, _, _, _, _, _, _, _, _, _, hxdem, _⟩ := hx
  refine (l3a_resBalVertex_spec x z0 v).weaken ?_
  intro r hr
  rw [hr]
  have hsum := l3a_list_sum_incident x v (fun e => by rw [hxinc]; simp [hxtail, hxhead])
    (hxincnd v)
  rw [hsum]
  simp only [BlockInstance.A, BlockInstance.rhs, Digraph.inflow, BlockInstance.shiftedDemand]
  rw [hxtail, hxhead, hxflow, hxdem]
  unfold BlockInstance.shiftedDemand Digraph.inflow
  ring

lemma l3a_resCap_spec' (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu)
    (e : Fin I.m) :
    ((l3a_resCap x e).link exact).Ensures
      (fun r => r = I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩
  refine (l3a_resCap_spec x e).weaken ?_
  intro r hr
  rw [hr]
  simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
    BlockInstance.cap]
  rw [hxflow, hxslack, hxcap]
  rfl

lemma l3a_resLoadVertex_spec' (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu)
    (j : Fin I.J) (z0 : ℝ) :
    ((l3a_resLoadVertex x z0 j).link exact).Ensures
      (fun r => r = (I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j))) - z0) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩
  refine (l3a_resLoadVertex_spec x z0 j).weaken ?_
  intro r hr
  rw [hr]
  simp only [BlockInstance.A, BlockInstance.rhs, BlockInstance.P, BlockInstance.loadOf]
  have hset : (x.members j).toFinset =
      Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hxmembers j e
  have hsum := l3a_list_sum_toFinset (x.members j) (hxmemnd j)
    (fun e => x.coeff e * x.flow e)
  rw [hsum, hset, hxcoeff, hxflow, hxload]
  simp only [BlockInstance.loadOf, BlockInstance.flowOf]
  ring


lemma l3a_coefAt_spec' (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu)
    (one denomAH : ℝ) (hone : one = 1) (hden : denomAH = α * h)
    (c : Fin (I.m + (I.m + I.J))) :
    ((l3a_coefAt x one denomAH c).link exact).Ensures
      (fun t =>
        t.1 = coefA X α h ((numC I).symm c) ∧
        t.2.1 = coefB y st w ((numC I).symm c) ∧
        t.2.2 = coefK X ((numC I).symm c)) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩
  unfold l3a_coefAt
  cases h : finSumFinEquiv.symm c with
  | inl e =>
      have hc : c = l3a_cFlow e := by
        apply finSumFinEquiv.symm.injective
        rw [h, l3a_finSum_symm_cFlow]
      rw [hc]
      simp only [h]
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_div_spec (x.flow e) denomAH).weaken ?_
      intro a ha
      refine (l3a_sub_spec (x.yBal (x.head e)) (x.yBal (x.tail e))).weaken ?_
      intro hd hhd
      refine (l3a_add_spec hd (x.yCap e)).weaken ?_
      intro hc1 hhc1
      refine (l3a_mul_spec (x.coeff e) (x.yLoad (x.group e))).weaken ?_
      intro cl hcl
      refine (l3a_sub_spec hc1 cl).weaken ?_
      intro atv hatv
      refine (l3a_sub_spec (x.cFlow e) atv).weaken ?_
      intro b hb
      refine (l3a_div_spec one (x.flow e)).weaken ?_
      intro k hk
      rw [l3a_numC_symm_flow]
      constructor
      · rw [ha, hden]
        simp only [coefA, hxflow, BlockInstance.flowOf]
      constructor
      · rw [hb, hatv, hhc1, hhd, hcl, hxyBal, hxyCap, hxyLoad, hxcFlow, hxtail, hxhead,
          hxgrp, hxcoeff]
        simp only [coefB, BlockInstance.AT, BlockInstance.flowOf, hxgs]
      · rw [hk, hone]
        simp only [coefK, hxflow, BlockInstance.flowOf]
  | inr rest =>
      cases h2 : finSumFinEquiv.symm rest with
      | inl e =>
          have hc : c = l3a_cSlack e := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.castAdd I.J e := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cSlack]
          rw [hc]
          simp only [h, h2]
          simp only [Method.link_bind, Method.ensures_bind]
          refine (l3a_div_spec (x.slack e) denomAH).weaken ?_
          intro a ha
          refine (l3a_sub_spec (x.cSlack e) (x.yCap e)).weaken ?_
          intro b hb
          refine (l3a_div_spec one (x.slack e)).weaken ?_
          intro k hk
          rw [l3a_numC_symm_slack]
          constructor
          · rw [ha, hden]
            simp only [coefA, hxslack, BlockInstance.slackOf]
          constructor
          · rw [hb, hxyCap, hxcSlack]
            simp only [coefB, BlockInstance.AT, BlockInstance.slackOf]
          · rw [hk, hone]
            simp only [coefK, hxslack, BlockInstance.slackOf]
      | inr j =>
          have hc : c = l3a_cLoad j := by
            apply finSumFinEquiv.symm.injective
            rw [h]
            congr 1
            have hrest : rest = Fin.natAdd I.m j := by
              simpa using congrArg finSumFinEquiv h2
            rw [hrest, l3a_finSum_symm_cLoad]
          rw [hc]
          simp only [h, h2]
          simp only [Method.link_bind, Method.ensures_bind]
          refine (l3a_div_spec (x.load j) denomAH).weaken ?_
          intro a ha
          refine (l3a_mul_spec x.tau (x.w j)).weaken ?_
          intro tw htw
          refine (l3a_add_spec tw (x.cLoad j)).weaken ?_
          intro twc htwc
          refine (l3a_sub_spec twc (x.yLoad j)).weaken ?_
          intro b hb
          refine (l3a_const_spec (x.groupSize j : ℚ)).weaken ?_
          intro gs hgs'
          refine (l3a_div_spec gs (x.load j)).weaken ?_
          intro k hk
          rw [l3a_numC_symm_load]
          constructor
          · rw [ha, hden]
            simp only [coefA, hxload, BlockInstance.loadOf]
          constructor
          · rw [hb, htwc, htw, hxyLoad, hxcLoad, hxtau, hxw]
            simp only [coefB, BlockInstance.AT, BlockInstance.loadOf]
          · rw [hk, hgs']
            simp only [coefK, hxgs, hxload, BlockInstance.loadOf]
            norm_num


lemma l3a_finSum_symm_origIdx {n m : ℕ} (v : Fin n) :
    finSumFinEquiv.symm (l3a_origIdx (m := m) v) = Sum.inl v := by
  simp [l3a_origIdx]

lemma l3a_finSum_symm_midIdx {n m : ℕ} (e : Fin m) :
    finSumFinEquiv.symm (l3a_midIdx (n := n) e) = Sum.inr e := by
  simp [l3a_midIdx]

def l3a_WTerm {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L)
    (u : Fin (n + m)) : ℝ :=
  match finSumFinEquiv.symm u with
  | Sum.inl v =>
      ((x.inc v).map (fun e =>
        (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
        (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))).sum
  | Sum.inr e =>
      (if l3a_origIdx (x.tail e) ∉ x.cuts k then x.flow e else 0) +
      (if l3a_origIdx (x.head e) ∉ x.cuts k then x.slack e else 0)

def l3a_NumTerm {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (k : Fin L)
    (u : Fin (n + m)) : ℝ :=
  match finSumFinEquiv.symm u with
  | Sum.inl v =>
      resBal v + ((x.inc v).map (fun e =>
        if x.head e = v then -resCap e else 0)).sum
  | Sum.inr e => resCap e

set_option maxHeartbeats 400000 in
lemma l3a_cutScan1_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (k : Fin L) :
    ∀ (us : List (Fin (n + m))) (w num : ℝ) (has : Bool),
      ((l3a_cutScan1 x resBal resCap k w num has us).link exact).Ensures
        (fun t =>
          t.1 = w + (us.map (l3a_WTerm x k)).sum ∧
          t.2.1 = num + (us.map (l3a_NumTerm x resBal resCap k)).sum) := by
  intro us
  induction us with
  | nil =>
      intro w num has
      unfold l3a_cutScan1
      change ((Method.done (w, num, has) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp
  | cons u us ih =>
      intro w num has
      unfold l3a_cutScan1
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          simp only [Method.link_bind, Method.ensures_bind]
          refine (l3a_add_spec num (resBal v)).weaken ?_
          intro num1 hnum1
          refine ((l3a_cutIncPass1_spec x resCap k v w num1 has (x.inc v)).weaken ?_)
          intro st hst
          refine (ih st.1 st.2.1 st.2.2).weaken ?_
          intro t ht
          have hW : l3a_WTerm x k u =
              ((x.inc v).map (fun e =>
                (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
                (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))).sum := by
            unfold l3a_WTerm
            rw [h]
          have hN : l3a_NumTerm x resBal resCap k u =
              resBal v + ((x.inc v).map (fun e =>
                if x.head e = v then -resCap e else 0)).sum := by
            unfold l3a_NumTerm
            rw [h]
          simp only [List.map_cons, List.sum_cons, hW, hN]
          constructor <;> linarith [ht.1, ht.2, hst.1, hst.2, hnum1]
      | inr e =>
          simp only [h]
          simp only [Method.link_bind, Method.ensures_bind]
          refine (l3a_add_spec num (resCap e)).weaken ?_
          intro num1 hnum1
          have hcond1 : ((l3a_cond (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k))
              (do
                let w' ← l3a_add w (x.flow e)
                pure (w', true)) (w, has)).link exact).Ensures
              (fun wh1 => wh1.1 = w + (if l3a_origIdx (x.tail e) ∉ x.cuts k then x.flow e else 0)) := by
            refine l3a_cond_ensures_link _ _ _ _ ?_ ?_
            · intro hb
              have ht : l3a_origIdx (x.tail e) ∈ x.cuts k := by
                by_contra hh
                have : (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k)) = true := by simp [hh]
                rw [hb] at this; cases this
              simp [ht]
            · intro hb
              have hnot : l3a_origIdx (x.tail e) ∉ x.cuts k := by
                by_contra hh
                have : (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k)) = false := by simp [hh]
                rw [hb] at this; cases this
              simp only [hnot, if_true, not_false_eq_true]
              change (Method.link exact (l3a_add w (x.flow e) >>= fun w' => pure (w', true))).Ensures
                (fun wh1 => wh1.1 = w + x.flow e)
              simp only [Method.link_bind, Method.ensures_bind]
              refine ((l3a_add_spec w (x.flow e)).weaken ?_)
              intro w' hw'
              subst w'
              rfl
          refine (hcond1.weaken ?_)
          intro wh1 hwh1
          have hcond2 : ((l3a_cond (!decide (l3a_origIdx (x.head e) ∈ x.cuts k))
              (do
                let w' ← l3a_add wh1.1 (x.slack e)
                pure (w', true)) wh1).link exact).Ensures
              (fun wh2 => wh2.1 = wh1.1 +
                (if l3a_origIdx (x.head e) ∉ x.cuts k then x.slack e else 0)) := by
            refine l3a_cond_ensures_link _ _ _ _ ?_ ?_
            · intro hb
              have hh : l3a_origIdx (x.head e) ∈ x.cuts k := by
                by_contra hh
                have : (!decide (l3a_origIdx (x.head e) ∈ x.cuts k)) = true := by simp [hh]
                rw [hb] at this; cases this
              simp [hh]
            · intro hb
              have hnot : l3a_origIdx (x.head e) ∉ x.cuts k := by
                by_contra hh
                have : (!decide (l3a_origIdx (x.head e) ∈ x.cuts k)) = false := by simp [hh]
                rw [hb] at this; cases this
              simp only [hnot, if_true, not_false_eq_true]
              change (Method.link exact (l3a_add wh1.1 (x.slack e) >>= fun w' => pure (w', true))).Ensures
                (fun wh2 => wh2.1 = wh1.1 + x.slack e)
              simp only [Method.link_bind, Method.ensures_bind]
              refine ((l3a_add_spec wh1.1 (x.slack e)).weaken ?_)
              intro w' hw'
              subst w'
              rfl
          refine (hcond2.weaken ?_)
          intro wh2 hwh2
          refine (ih wh2.1 num1 wh2.2).weaken ?_
          intro t ht
          have hW : l3a_WTerm x k u =
              (if l3a_origIdx (x.tail e) ∉ x.cuts k then x.flow e else 0) +
              (if l3a_origIdx (x.head e) ∉ x.cuts k then x.slack e else 0) := by
            unfold l3a_WTerm
            rw [h]
          have hN : l3a_NumTerm x resBal resCap k u = resCap e := by
            unfold l3a_NumTerm
            rw [h]
          simp only [List.map_cons, List.sum_cons, hW, hN]
          rw [ht.1, ht.2, hwh2, hwh1, hnum1]
          constructor <;> ring


lemma l3a_sum_inc_general {n m J L K : ℕ} {α : Type} [AddCommMonoid α]
    (x : IpmIn ℝ n m J L K) (v : Fin n)
    (hinc : ∀ e, e ∈ x.inc v ↔ (x.tail e = v ∨ x.head e = v))
    (hnd : (x.inc v).Nodup) (f : Fin m → α) :
    ((x.inc v).map f).sum =
      ∑ e, if x.tail e = v ∨ x.head e = v then f e else 0 := by
  rw [l3a_list_sum_toFinset _ hnd]
  have hset : (x.inc v).toFinset =
      Finset.univ.filter (fun e => x.tail e = v ∨ x.head e = v) := by
    ext e
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinc e
  rw [hset, Finset.sum_filter]

lemma l3a_WTerm_orig {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L) (v : Fin n) :
    l3a_WTerm x k (l3a_origIdx v) =
      ((x.inc v).map (fun e =>
        (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
        (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))).sum := by
  unfold l3a_WTerm
  simp only [l3a_finSum_symm_origIdx]

lemma l3a_WTerm_mid {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L) (e : Fin m) :
    l3a_WTerm x k (l3a_midIdx e) =
      (if l3a_origIdx (x.tail e) ∉ x.cuts k then x.flow e else 0) +
      (if l3a_origIdx (x.head e) ∉ x.cuts k then x.slack e else 0) := by
  unfold l3a_WTerm
  simp only [l3a_finSum_symm_midIdx]

lemma l3a_NumTerm_orig {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (k : Fin L) (v : Fin n) :
    l3a_NumTerm x resBal resCap k (l3a_origIdx v) =
      resBal v + ((x.inc v).map (fun e =>
        if x.head e = v then -resCap e else 0)).sum := by
  unfold l3a_NumTerm
  simp only [l3a_finSum_symm_origIdx]

lemma l3a_NumTerm_mid {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (k : Fin L) (e : Fin m) :
    l3a_NumTerm x resBal resCap k (l3a_midIdx e) = resCap e := by
  unfold l3a_NumTerm
  simp only [l3a_finSum_symm_midIdx]

set_option maxHeartbeats 800000 in
lemma l3a_WTerm_sum_eq_boundary (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (k : Fin 𝒞.length) :
    ((x.cuts k).map (l3a_WTerm x k)).sum =
      (splitGraph I.G).boundary (splitWeights I X) (𝒞.get k) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩
  set S : Finset (Fin (I.n + I.m)) := 𝒞.get k with hS
  have hcuts : (x.cuts k).toFinset = S := (hxcuts k).1
  have hnd : (x.cuts k).Nodup := (hxcuts k).2
  have hmem : ∀ u : Fin (I.n + I.m), u ∈ x.cuts k ↔ u ∈ S := by
    intro u; rw [← List.mem_toFinset, hcuts]
  have hL : ((x.cuts k).map (l3a_WTerm x k)).sum = ∑ u ∈ S, l3a_WTerm x k u := by
    rw [l3a_list_sum_toFinset _ hnd, hcuts]
  have hUniv : ∑ u ∈ S, l3a_WTerm x k u =
      ∑ u : Fin (I.n + I.m), if u ∈ S then l3a_WTerm x k u else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp [Finset.mem_filter]
  have hflow : ∀ e : Fin I.m, x.flow e = X (.inl e) := by
    intro e; rw [hxflow]; rfl
  have hslack : ∀ e : Fin I.m, x.slack e = X (.inr (.inl e)) := by
    intro e; rw [hxslack]; rfl
  have htail : ∀ e, x.tail e = I.G.tail e := fun e => congrFun hxtail e
  have hhead : ∀ e, x.head e = I.G.head e := fun e => congrFun hxhead e
  have hinc : ∀ v e, e ∈ x.inc v ↔ (I.G.tail e = v ∨ I.G.head e = v) := by
    intro v e
    simpa [htail, hhead] using hxinc v e
  rw [hL, hUniv]
  rw [Fin.sum_univ_add]
  have horig : (∑ v : Fin I.n,
      (if l3a_origIdx v ∈ S then
        l3a_WTerm x k (l3a_origIdx v) else 0)) =
      ∑ e : Fin I.m,
        ((if l3a_origIdx (I.G.tail e) ∈ S ∧ l3a_midIdx e ∉ S then X (.inl e) else 0) +
         (if l3a_origIdx (I.G.head e) ∈ S ∧ l3a_midIdx e ∉ S then X (.inr (.inl e)) else 0)) := by
    calc
      (∑ v : Fin I.n,
          (if l3a_origIdx v ∈ S then
            l3a_WTerm x k (l3a_origIdx v) else 0))
          = ∑ v : Fin I.n, ∑ e : Fin I.m,
              (if l3a_origIdx v ∈ S then
                (if x.tail e = v ∨ x.head e = v then
                  ((if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
                   (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))
                 else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [l3a_WTerm_orig]
            by_cases hv : l3a_origIdx v ∈ S
            · simp only [if_pos hv]
              have hg := l3a_sum_inc_general x v (fun e => by
                simpa [htail, hhead] using hxinc v e)
                (hxincnd v)
                (fun e => (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
                    (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))
              rw [hg]
            · simp only [if_neg hv]
              symm
              apply Finset.sum_eq_zero
              intro e _
              simp [hv]
      _ = ∑ e : Fin I.m, ∑ v : Fin I.n,
              (if l3a_origIdx v ∈ S then
                (if x.tail e = v ∨ x.head e = v then
                  ((if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
                   (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))
                 else 0) else 0) := Finset.sum_comm
      _ = ∑ e : Fin I.m,
        ((if l3a_origIdx (I.G.tail e) ∈ S ∧ l3a_midIdx e ∉ S then X (.inl e) else 0) +
         (if l3a_origIdx (I.G.head e) ∈ S ∧ l3a_midIdx e ∉ S then X (.inr (.inl e)) else 0)) := by
            apply Finset.sum_congr rfl
            intro e _
            have hpt : ∀ v : Fin I.n,
                (if l3a_origIdx v ∈ S then
                  (if x.tail e = v ∨ x.head e = v then
                    ((if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then x.flow e else 0) +
                     (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then x.slack e else 0))
                   else 0) else 0) =
                (if v = x.tail e then
                  (if l3a_origIdx (x.tail e) ∈ S ∧ l3a_midIdx e ∉ x.cuts k
                    then x.flow e else 0) else 0) +
                (if v = x.head e then
                  (if l3a_origIdx (x.head e) ∈ S ∧ l3a_midIdx e ∉ x.cuts k
                    then x.slack e else 0) else 0) := by
              intro v
              by_cases hvt : x.tail e = v
              · by_cases hvh : x.head e = v
                · by_cases hA : l3a_origIdx v ∈ S <;>
                    by_cases hM : l3a_midIdx e ∈ S <;>
                    simp [hvt, hvh, hA, hM, hflow, hslack, hmem]
                · have hvh' : v ≠ x.head e := fun h => hvh h.symm
                  by_cases hA : l3a_origIdx v ∈ S <;>
                    by_cases hM : l3a_midIdx e ∈ S <;>
                    simp [hvt, hvh, hvh', hA, hM, hflow, hslack, hmem]
              · have hvt' : v ≠ x.tail e := fun h => hvt h.symm
                by_cases hvh : x.head e = v
                · by_cases hA : l3a_origIdx v ∈ S <;>
                    by_cases hM : l3a_midIdx e ∈ S <;>
                    simp [hvt, hvt', hvh, hA, hM, hflow, hslack, hmem]
                · have hvh' : v ≠ x.head e := fun h => hvh h.symm
                  by_cases hA : l3a_origIdx v ∈ S <;>
                    by_cases hM : l3a_midIdx e ∈ S <;>
                    simp [hvt, hvt', hvh, hvh', hA, hM, hflow, hslack, hmem]
            simp_rw [hpt, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
            simp only [htail, hhead, hflow, hslack]
            by_cases hvt : l3a_origIdx (I.G.tail e) ∈ S <;>
              by_cases hvm : l3a_midIdx e ∈ S <;>
              by_cases hvh : l3a_origIdx (I.G.head e) ∈ S <;>
              simp [hvt, hvm, hvh, hmem (l3a_midIdx e),
                hmem (l3a_origIdx (I.G.tail e)), hmem (l3a_origIdx (I.G.head e))]
  have hmid : (∑ e : Fin I.m,
      (if l3a_midIdx e ∈ S then l3a_WTerm x k (l3a_midIdx e) else 0)) =
      ∑ e : Fin I.m,
        ((if l3a_midIdx e ∈ S ∧ l3a_origIdx (I.G.tail e) ∉ S then X (.inl e) else 0) +
         (if l3a_midIdx e ∈ S ∧ l3a_origIdx (I.G.head e) ∉ S then X (.inr (.inl e)) else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [l3a_WTerm_mid]
    have hmt : l3a_midIdx e ∈ S ↔ l3a_midIdx e ∈ x.cuts k := (hmem _).symm
    have htt : l3a_origIdx (I.G.tail e) ∈ S ↔ l3a_origIdx (x.tail e) ∈ x.cuts k := by
      rw [htail, hmem]
    have hhh : l3a_origIdx (I.G.head e) ∈ S ↔ l3a_origIdx (x.head e) ∈ x.cuts k := by
      rw [hhead, hmem]
    simp only [hflow, hslack]
    by_cases hvm : l3a_midIdx e ∈ x.cuts k <;>
      by_cases hvt : l3a_origIdx (x.tail e) ∈ x.cuts k <;>
      by_cases hvh : l3a_origIdx (x.head e) ∈ x.cuts k <;>
      simp [hvm, hvt, hvh, hmt, htt, hhh]
  simp [l3a_origIdx, l3a_midIdx] at horig hmid
  rw [horig, hmid, ← Finset.sum_add_distrib]
  unfold Digraph.boundary
  rw [Fin.sum_univ_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have htailw : splitWeights I X (Fin.castAdd I.m e) = X (.inl e) := by
    simp only [splitWeights, Fin.addCases_left, BlockInstance.flowOf]
  have hslackw : splitWeights I X (Fin.natAdd I.m e) = X (.inr (.inl e)) := by
    simp only [splitWeights, Fin.addCases_right, BlockInstance.slackOf]
  rw [htailw, hslackw]
  simp only [Digraph.Crosses, splitGraph, Fin.addCases_left, Fin.addCases_right]
  by_cases hvm : Fin.natAdd I.n e ∈ S <;>
    by_cases hvt : Fin.castAdd I.m (I.G.tail e) ∈ S <;>
    by_cases hvh : Fin.castAdd I.m (I.G.head e) ∈ S <;>
    simp [hvm, hvt, hvh]
  all_goals ring


set_option maxHeartbeats 800000 in
lemma l3a_NumTerm_sum_eq (I : BlockInstance) (X : I.Coord → ℝ)
    (y : I.Row → ℝ) (st : I.Stage) (w : Fin I.J → ℝ)
    (𝒞 : List (Finset (Fin (I.n + I.m)))) {α h mu : ℝ}
    (x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K)
    (hx : x.Rep I X y st w 𝒞 α h mu) (k : Fin 𝒞.length) :
    ((x.cuts k).map (l3a_NumTerm x
        (fun v => I.A X (.inl v) - I.rhs (.inl v))
        (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k)).sum =
      ∑ r : I.Row, priceOf I (ind I (𝒞.get k)) r * (I.A X r - I.rhs r) := by
  rcases hx with ⟨hxtail, hxhead, hxgrp, hxgs, hxblk, hxblkInv1, hxblkInv2, hxinc,
    hxincnd, hxmembers, hxmemnd, hxcuts, hxcoeff, hxflow, hxslack, hxload, hxyBal,
    hxyCap, hxyLoad, hxcFlow, hxcSlack, hxcLoad, hxtau, hxw, hxalpha, hxh, hxmu, hxdem,
    hxcap⟩
  set S : Finset (Fin (I.n + I.m)) := 𝒞.get k with hS
  have hcuts : (x.cuts k).toFinset = S := (hxcuts k).1
  have hnd : (x.cuts k).Nodup := (hxcuts k).2
  have hmem : ∀ u : Fin (I.n + I.m), u ∈ x.cuts k ↔ u ∈ S := by
    intro u; rw [← List.mem_toFinset, hcuts]
  have htail : ∀ e, x.tail e = I.G.tail e := fun e => congrFun hxtail e
  have hhead : ∀ e, x.head e = I.G.head e := fun e => congrFun hxhead e
  have hinc : ∀ v e, e ∈ x.inc v ↔ (I.G.tail e = v ∨ I.G.head e = v) := by
    intro v e
    simpa [htail, hhead] using hxinc v e
  have hL : ((x.cuts k).map (l3a_NumTerm x
      (fun v => I.A X (.inl v) - I.rhs (.inl v))
      (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k)).sum =
      ∑ u ∈ S, l3a_NumTerm x
        (fun v => I.A X (.inl v) - I.rhs (.inl v))
        (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k u := by
    rw [l3a_list_sum_toFinset _ hnd, hcuts]
  have hUniv : ∑ u ∈ S, l3a_NumTerm x
        (fun v => I.A X (.inl v) - I.rhs (.inl v))
        (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k u =
      ∑ u : Fin (I.n + I.m), if u ∈ S then l3a_NumTerm x
        (fun v => I.A X (.inl v) - I.rhs (.inl v))
        (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k u else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp [Finset.mem_filter]
  have horig : (∑ v : Fin I.n,
      (if l3a_origIdx v ∈ S then
        l3a_NumTerm x (fun v => I.A X (.inl v) - I.rhs (.inl v))
          (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k (l3a_origIdx v)
      else 0)) =
      (∑ v : Fin I.n, if l3a_origIdx v ∈ S then
        (I.A X (.inl v) - I.rhs (.inl v)) else 0) +
      (∑ e : Fin I.m, if l3a_origIdx (I.G.head e) ∈ S then
        -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) := by
    have hsplit : ∀ v : Fin I.n,
        (if l3a_origIdx v ∈ S then
          l3a_NumTerm x (fun v => I.A X (.inl v) - I.rhs (.inl v))
            (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k (l3a_origIdx v)
        else 0) =
        (if l3a_origIdx v ∈ S then (I.A X (.inl v) - I.rhs (.inl v)) else 0) +
        ∑ e : Fin I.m,
          (if l3a_origIdx v ∈ S then
            (if x.head e = v then
              -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0) := by
      intro v
      rw [l3a_NumTerm_orig]
      by_cases hv : l3a_origIdx v ∈ S
      · simp only [if_pos hv]
        have hg := l3a_sum_inc_general x v (fun e => by
          simpa [htail, hhead] using hxinc v e)
          (hxincnd v)
          (fun e => if x.head e = v then
            -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0)
        rw [hg]
        have hcongr : (∑ e : Fin I.m,
            if x.head e = v then
              -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) =
            ∑ e : Fin I.m,
              (if x.tail e = v ∨ x.head e = v then
                (if x.head e = v then
                  -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases hh : x.head e = v <;> simp [hh]
        rw [hcongr]
      · simp [hv]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ v : Fin I.n, ∑ e : Fin I.m,
        (if l3a_origIdx v ∈ S then
          (if x.head e = v then
            -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0)) =
        ∑ e : Fin I.m, ∑ v : Fin I.n,
        (if l3a_origIdx v ∈ S then
          (if x.head e = v then
            -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0) :=
      Finset.sum_comm
    rw [hswap]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    have hpt : ∀ v : Fin I.n,
        (if l3a_origIdx v ∈ S then
          (if x.head e = v then
            -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0) =
        (if v = x.head e then
          (if l3a_origIdx (x.head e) ∈ S then
            -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) else 0) := by
      intro v
      by_cases hvh : x.head e = v
      · simp [hvh, hmem]
      · have hve : v ≠ x.head e := fun h => hvh h.symm
        simp [hvh, hve, hmem]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hhead]
  have hmid : (∑ e : Fin I.m,
      (if l3a_midIdx e ∈ S then
        l3a_NumTerm x (fun v => I.A X (.inl v) - I.rhs (.inl v))
          (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) k (l3a_midIdx e)
      else 0)) =
      ∑ e : Fin I.m, if l3a_midIdx e ∈ S then
        (I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    rw [l3a_NumTerm_mid]
  rw [hL, hUniv, Fin.sum_univ_add]
  change (∑ v : Fin I.n,
      (if l3a_origIdx v ∈ S then
        l3a_NumTerm x
          (fun v => I.A X (.inl v) - I.rhs (.inl v))
          (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))
          k (l3a_origIdx v) else 0)) +
    (∑ e : Fin I.m,
      (if l3a_midIdx e ∈ S then
        l3a_NumTerm x
          (fun v => I.A X (.inl v) - I.rhs (.inl v))
          (fun e => I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))
          k (l3a_midIdx e) else 0)) = _
  rw [horig, hmid]
  -- rewrite RHS row sum
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hbal : (∑ v : Fin I.n,
      priceOf I (ind I (𝒞.get k)) (.inl v) * (I.A X (.inl v) - I.rhs (.inl v))) =
      ∑ v : Fin I.n, if l3a_origIdx v ∈ S then
        (I.A X (.inl v) - I.rhs (.inl v)) else 0 := by
    apply Finset.sum_congr rfl
    intro v _
    simp only [priceOf, ind, hS, l3a_origIdx]
    by_cases hv : Fin.castAdd I.m v ∈ S <;> simp [hv]
  have hcap : (∑ e : Fin I.m,
      priceOf I (ind I (𝒞.get k)) (.inr (.inl e)) *
        (I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e)))) =
      (∑ e : Fin I.m, if l3a_midIdx e ∈ S then
        (I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) +
      (∑ e : Fin I.m, if l3a_origIdx (I.G.head e) ∈ S then
        -(I.A X (.inr (.inl e)) - I.rhs (.inr (.inl e))) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← hS]
    simp only [priceOf, ind, l3a_midIdx, l3a_origIdx]
    by_cases hm : Fin.natAdd I.n e ∈ S <;>
      by_cases hh : Fin.castAdd I.m (I.G.head e) ∈ S <;>
      simp [hm, hh] <;> ring
  have hload : (∑ j : Fin I.J,
      priceOf I (ind I (𝒞.get k)) (.inr (.inr j)) *
        (I.A X (.inr (.inr j)) - I.rhs (.inr (.inr j)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [priceOf]
  rw [hbal, hcap, hload]
  ring


/-! ### Row and column update specifications -/

abbrev l3a_Upd (m J : ℕ) := Fin (m + (m + J)) × ℝ

noncomputable def l3a_vUps {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (v : Fin n) : List (Fin m) → List (l3a_Upd m J)
  | [] => []
  | e :: es =>
      (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then
        [(l3a_cFlow e, x.flow e / denom)] else []) ++
      ((if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then
        [(l3a_cSlack e, x.slack e / denom)] else []) ++
        l3a_vUps x k denom v es)

noncomputable def l3a_midUps {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (denom : ℝ) (e : Fin m) : List (l3a_Upd m J) :=
  (if l3a_origIdx (x.tail e) ∉ x.cuts k then
    [(l3a_cFlow e, x.flow e / denom)] else []) ++
  (if l3a_origIdx (x.head e) ∉ x.cuts k then
    [(l3a_cSlack e, x.slack e / denom)] else [])

noncomputable def l3a_scan2Ups {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (k : Fin L) (W negW : ℝ) : List (Fin (n + m)) → List (l3a_Upd m J)
  | [] => []
  | u :: us =>
      (match finSumFinEquiv.symm u with
       | Sum.inl v => l3a_vUps x k negW v (x.inc v)
       | Sum.inr e => l3a_midUps x k W e) ++
      l3a_scan2Ups x k W negW us

noncomputable def l3a_applyRowUps {N p : ℕ}
    (rows : Fin N → List (Fin p × ℝ × ℝ)) (col : Fin p)
    (ups : List (Fin N × ℝ)) : Fin N → List (Fin p × ℝ × ℝ) :=
  ups.foldl (fun rows u =>
    Function.update rows u.1 (rows u.1 ++ [(col, u.2, |u.2|)])) rows

noncomputable def l3a_applyColUps {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (col : Fin (L + J))
    (ups : List (l3a_Upd m J)) : Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
  ups.foldl (fun cols u =>
    Function.update cols col (cols col ++ [(l3a_blockOfCoord x u.1, |u.2|)])) cols

lemma l3a_crossFlowUpdate_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (denom : ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (e : Fin m) :
    ((l3a_crossFlowUpdate x k denom rows cols e).link exact).Ensures
      (fun out =>
        out.1 = Function.update rows (l3a_cFlow e)
          (rows (l3a_cFlow e) ++
            [(l3a_pCut k, x.flow e / denom, |x.flow e / denom|)]) ∧
        out.2 = Function.update cols (l3a_pCut k)
          (cols (l3a_pCut k) ++
            [(l3a_bFlow e, |x.flow e / denom|)])) := by
  unfold l3a_crossFlowUpdate
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_div_spec (x.flow e) denom).weaken ?_
  intro val hval
  refine (l3a_abs_spec val).weaken ?_
  intro av hav
  subst val
  subst av
  exact ⟨rfl, rfl⟩

lemma l3a_crossSlackUpdate_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (denom : ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (e : Fin m) :
    ((l3a_crossSlackUpdate x k denom rows cols e).link exact).Ensures
      (fun out =>
        out.1 = Function.update rows (l3a_cSlack e)
          (rows (l3a_cSlack e) ++
            [(l3a_pCut k, x.slack e / denom, |x.slack e / denom|)]) ∧
        out.2 = Function.update cols (l3a_pCut k)
          (cols (l3a_pCut k) ++
            [(l3a_bSlack e, |x.slack e / denom|)])) := by
  unfold l3a_crossSlackUpdate
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_div_spec (x.slack e) denom).weaken ?_
  intro val hval
  refine (l3a_abs_spec val).weaken ?_
  intro av hav
  subst val
  subst av
  exact ⟨rfl, rfl⟩

lemma l3a_foldl_single_row {N p : ℕ}
    (rows : Fin N → List (Fin p × ℝ × ℝ)) (col : Fin p) (c : Fin N) (val : ℝ) :
    l3a_applyRowUps rows col [(c, val)] =
      Function.update rows c (rows c ++ [(col, val, |val|)]) := by
  simp [l3a_applyRowUps]

lemma l3a_foldl_append_row {N p : ℕ}
    (rows : Fin N → List (Fin p × ℝ × ℝ)) (col : Fin p)
    (u v : List (Fin N × ℝ)) :
    l3a_applyRowUps rows col (u ++ v) =
      l3a_applyRowUps (l3a_applyRowUps rows col u) col v := by
  simp [l3a_applyRowUps, List.foldl_append]

lemma l3a_foldl_append_col {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (col : Fin (L + J))
    (u v : List (l3a_Upd m J)) :
    l3a_applyColUps x cols col (u ++ v) =
      l3a_applyColUps x (l3a_applyColUps x cols col u) col v := by
  simp [l3a_applyColUps, List.foldl_append]

set_option maxHeartbeats 800000 in
lemma l3a_cutIncPass2_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) (v : Fin n) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      ((l3a_cutIncPass2 x k W negW v rows cols es).link exact).Ensures
        (fun out =>
          out.1 = l3a_applyRowUps rows (l3a_pCut k) (l3a_vUps x k negW v es) ∧
          out.2 = l3a_applyColUps x cols (l3a_pCut k) (l3a_vUps x k negW v es)) := by
  intro es
  induction es with
  | nil =>
      intro rows cols
      unfold l3a_cutIncPass2 l3a_vUps
      change ((Method.done (rows, cols) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp [l3a_applyRowUps, l3a_applyColUps]
  | cons e es ih =>
      intro rows cols
      unfold l3a_cutIncPass2 l3a_vUps
      dsimp only
      simp only [Method.link_bind, Method.ensures_bind]
      -- handle first conditional
      set b1 : Bool := decide (x.tail e = v) && !decide (l3a_midIdx e ∈ x.cuts k)
      have hres1 : ((l3a_cond b1
          (l3a_crossFlowUpdate x k negW rows cols e) (rows, cols)).link exact).Ensures
          (fun rc1 =>
            rc1.1 = l3a_applyRowUps rows (l3a_pCut k)
              (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then
                [(l3a_cFlow e, x.flow e / negW)] else []) ∧
            rc1.2 = l3a_applyColUps x cols (l3a_pCut k)
              (if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then
                [(l3a_cFlow e, x.flow e / negW)] else [])) := by
        refine l3a_cond_ensures_link b1 _ _ _ ?_ ?_
        · -- false
          intro hb
          have hcond : ¬ (x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k) := by
            intro hc
            have hbt : b1 = true := by
              simp [b1, hc.1, hc.2]
            rw [hb] at hbt; cases hbt
          simp only [hcond, if_false, l3a_applyRowUps, l3a_applyColUps, List.foldl_nil]
          simp
        · intro hbt
          have hcond : x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k := by
            simp [b1] at hbt
            exact hbt
          simp [hcond]
          refine (l3a_crossFlowUpdate_spec x k negW rows cols e).weaken ?_
          intro out hout
          constructor
          · rw [hout.1]
            simp only [l3a_applyRowUps, List.foldl_cons, List.foldl_nil,
              Function.update_self]
          · rw [hout.2]
            simp only [l3a_applyColUps, List.foldl_cons, List.foldl_nil,
              Function.update_self, l3a_blockOfCoord, l3a_finSum_symm_cFlow,
              l3a_bFlow, l3a_numB_flow]
      refine (hres1.weaken ?_)
      intro rc1 hrc1
      set b2 : Bool := decide (x.head e = v) && !decide (l3a_midIdx e ∈ x.cuts k)
      have hres2 : ((l3a_cond b2
          (l3a_crossSlackUpdate x k negW rc1.1 rc1.2 e) rc1).link exact).Ensures
          (fun rc2 =>
            rc2.1 = l3a_applyRowUps rc1.1 (l3a_pCut k)
              (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then
                [(l3a_cSlack e, x.slack e / negW)] else []) ∧
            rc2.2 = l3a_applyColUps x rc1.2 (l3a_pCut k)
              (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then
                [(l3a_cSlack e, x.slack e / negW)] else [])) := by
        refine l3a_cond_ensures_link b2 _ _ _ ?_ ?_
        · intro hb
          have hcond : ¬ (x.head e = v ∧ l3a_midIdx e ∉ x.cuts k) := by
            intro hc
            have hbt : b2 = true := by simp [b2, hc.1, hc.2]
            rw [hb] at hbt; cases hbt
          simp only [hcond, if_false, l3a_applyRowUps, l3a_applyColUps, List.foldl_nil]
          simp
        · intro hbt
          have hcond : x.head e = v ∧ l3a_midIdx e ∉ x.cuts k := by
            simp [b2] at hbt; exact hbt
          simp [hcond]
          refine (l3a_crossSlackUpdate_spec x k negW rc1.1 rc1.2 e).weaken ?_
          intro out hout
          constructor
          · rw [hout.1]
            simp only [l3a_applyRowUps, List.foldl_cons, List.foldl_nil,
              Function.update_self]
          · rw [hout.2]
            simp only [l3a_applyColUps, List.foldl_cons, List.foldl_nil,
              Function.update_self, l3a_blockOfCoord, l3a_finSum_symm_cSlack,
              l3a_finSum_symm_cSlack', l3a_bSlack]
      refine (hres2.weaken ?_)
      intro rc2 hrc2
      refine (ih rc2.1 rc2.2).weaken ?_
      intro out hout
      -- combine
      have hrow1 : rc2.1 = l3a_applyRowUps rows (l3a_pCut k)
          ((if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then
              [(l3a_cFlow e, x.flow e / negW)] else []) ++
           (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then
              [(l3a_cSlack e, x.slack e / negW)] else [])) := by
        rw [hrc2.1]; rw [hrc1.1]; rw [l3a_foldl_append_row]
      have hcol1 : rc2.2 = l3a_applyColUps x cols (l3a_pCut k)
          ((if x.tail e = v ∧ l3a_midIdx e ∉ x.cuts k then
              [(l3a_cFlow e, x.flow e / negW)] else []) ++
           (if x.head e = v ∧ l3a_midIdx e ∉ x.cuts k then
              [(l3a_cSlack e, x.slack e / negW)] else [])) := by
        rw [hrc2.2]; rw [hrc1.2]; rw [l3a_foldl_append_col]
      constructor
      · rw [hout.1, hrow1, ← l3a_foldl_append_row, List.append_assoc]
      · rw [hout.2, hcol1, ← l3a_foldl_append_col, List.append_assoc]


set_option maxHeartbeats 800000 in
lemma l3a_cutScan2_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (k : Fin L) (W negW : ℝ) :
    ∀ (us : List (Fin (n + m)))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      ((l3a_cutScan2 x k W negW rows cols us).link exact).Ensures
        (fun out =>
          out.1 = l3a_applyRowUps rows (l3a_pCut k) (l3a_scan2Ups x k W negW us) ∧
          out.2 = l3a_applyColUps x cols (l3a_pCut k) (l3a_scan2Ups x k W negW us)) := by
  intro us
  induction us with
  | nil =>
      intro rows cols
      unfold l3a_cutScan2 l3a_scan2Ups
      change ((Method.done (rows, cols) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp [l3a_applyRowUps, l3a_applyColUps]
  | cons u us ih =>
      intro rows cols
      unfold l3a_cutScan2 l3a_scan2Ups
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          simp only [Method.link_bind, Method.ensures_bind]
          refine (l3a_cutIncPass2_spec x k W negW v (x.inc v) rows cols).weaken ?_
          intro rc hrc
          refine (ih rc.1 rc.2).weaken ?_
          intro out hout
          constructor
          · rw [hout.1, hrc.1, l3a_foldl_append_row]
          · rw [hout.2, hrc.2, l3a_foldl_append_col]
      | inr e =>
          simp only [h]
          simp only [Method.link_bind, Method.ensures_bind]
          set b1 : Bool := !decide (l3a_origIdx (x.tail e) ∈ x.cuts k)
          have hres1 : ((l3a_cond b1
              (l3a_crossFlowUpdate x k W rows cols e) (rows, cols)).link exact).Ensures
              (fun rc1 =>
                rc1.1 = l3a_applyRowUps rows (l3a_pCut k)
                  (if l3a_origIdx (x.tail e) ∉ x.cuts k then
                    [(l3a_cFlow e, x.flow e / W)] else []) ∧
                rc1.2 = l3a_applyColUps x cols (l3a_pCut k)
                  (if l3a_origIdx (x.tail e) ∉ x.cuts k then
                    [(l3a_cFlow e, x.flow e / W)] else [])) := by
            refine l3a_cond_ensures_link b1 _ _ _ ?_ ?_
            · intro hb
              have hcond : ¬ (l3a_origIdx (x.tail e) ∉ x.cuts k) := by
                by_cases hh : l3a_origIdx (x.tail e) ∈ x.cuts k
                · exact not_not.mpr hh
                · have hbt : b1 = true := by simp [b1, hh]
                  rw [hb] at hbt; cases hbt
              simp only [hcond, if_false, l3a_applyRowUps, l3a_applyColUps, List.foldl_nil]
              simp
            · intro hbt
              have hcond : l3a_origIdx (x.tail e) ∉ x.cuts k := by
                by_contra hc
                have : b1 = false := by simp [b1, hc]
                rw [hbt] at this; cases this
              simp [hcond]
              refine (l3a_crossFlowUpdate_spec x k W rows cols e).weaken ?_
              intro out hout
              constructor
              · rw [hout.1]
                simp only [l3a_applyRowUps, List.foldl_cons, List.foldl_nil,
                  Function.update_self]
              · rw [hout.2]
                simp only [l3a_applyColUps, List.foldl_cons, List.foldl_nil,
                  Function.update_self, l3a_blockOfCoord, l3a_finSum_symm_cFlow,
                  l3a_bFlow]
          refine (hres1.weaken ?_)
          intro rc1 hrc1
          set b2 : Bool := !decide (l3a_origIdx (x.head e) ∈ x.cuts k)
          have hres2 : ((l3a_cond b2
              (l3a_crossSlackUpdate x k W rc1.1 rc1.2 e) rc1).link exact).Ensures
              (fun rc2 =>
                rc2.1 = l3a_applyRowUps rc1.1 (l3a_pCut k)
                  (if l3a_origIdx (x.head e) ∉ x.cuts k then
                    [(l3a_cSlack e, x.slack e / W)] else []) ∧
                rc2.2 = l3a_applyColUps x rc1.2 (l3a_pCut k)
                  (if l3a_origIdx (x.head e) ∉ x.cuts k then
                    [(l3a_cSlack e, x.slack e / W)] else [])) := by
            refine l3a_cond_ensures_link b2 _ _ _ ?_ ?_
            · intro hb
              have hcond : ¬ (l3a_origIdx (x.head e) ∉ x.cuts k) := by
                by_cases hh : l3a_origIdx (x.head e) ∈ x.cuts k
                · exact not_not.mpr hh
                · have hbt : b2 = true := by simp [b2, hh]
                  rw [hb] at hbt; cases hbt
              simp only [hcond, if_false, l3a_applyRowUps, l3a_applyColUps, List.foldl_nil]
              simp
            · intro hbt
              have hcond : l3a_origIdx (x.head e) ∉ x.cuts k := by
                by_contra hc
                have : b2 = false := by simp [b2, hc]
                rw [hbt] at this; cases this
              simp [hcond]
              refine (l3a_crossSlackUpdate_spec x k W rc1.1 rc1.2 e).weaken ?_
              intro out hout
              constructor
              · rw [hout.1]
                simp only [l3a_applyRowUps, List.foldl_cons, List.foldl_nil,
                  Function.update_self]
              · rw [hout.2]
                simp only [l3a_applyColUps, List.foldl_cons, List.foldl_nil,
                  Function.update_self, l3a_blockOfCoord, l3a_finSum_symm_cSlack,
                  l3a_finSum_symm_cSlack', l3a_bSlack]
          refine (hres2.weaken ?_)
          intro rc2 hrc2
          refine (ih rc2.1 rc2.2).weaken ?_
          intro out hout
          have hrow1 : rc2.1 = l3a_applyRowUps rows (l3a_pCut k)
              (l3a_midUps x k W e) := by
            unfold l3a_midUps
            rw [hrc2.1]; rw [hrc1.1]; rw [l3a_foldl_append_row]
          have hcol1 : rc2.2 = l3a_applyColUps x cols (l3a_pCut k)
              (l3a_midUps x k W e) := by
            unfold l3a_midUps
            rw [hrc2.2]; rw [hrc1.2]; rw [l3a_foldl_append_col]
          constructor
          · rw [hout.1, hrow1, l3a_foldl_append_row]
          · rw [hout.2, hcol1, l3a_foldl_append_col]


lemma l3a_list_eq_nil_of_isEmpty {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] := by
  cases l <;> simp_all

set_option maxHeartbeats 800000 in
lemma l3a_processCut_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (k : Fin L) (zero : ℝ) (hzero : zero = 0)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) :
    let Wsum := ((x.cuts k).map (l3a_WTerm x k)).sum
    let Nsum := ((x.cuts k).map (l3a_NumTerm x resBal resCap k)).sum
    ((l3a_processCut x resBal resCap k zero rows cols).link exact).Ensures
      (fun out =>
        out.1 = (Nsum / Wsum) / x.h ∧
        out.2.1 = l3a_applyRowUps rows (l3a_pCut k)
          (l3a_scan2Ups x k Wsum (-Wsum) (x.cuts k)) ∧
        out.2.2 = l3a_applyColUps x cols (l3a_pCut k)
          (l3a_scan2Ups x k Wsum (-Wsum) (x.cuts k))) := by
  intro Wsum Nsum
  unfold l3a_processCut
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_cutScan1_spec x resBal resCap k (x.cuts k) zero zero false).weaken ?_
  intro p1 hp1
  have hW : p1.1 = Wsum := by rw [hp1.1, hzero]; ring
  have hN : p1.2.1 = Nsum := by rw [hp1.2, hzero]; ring
  have hnonempty : (!(x.cuts k).isEmpty) = true ↔ x.cuts k ≠ [] := by
    cases x.cuts k <;> simp
  -- g conditional
  have hg : ((l3a_cond (!(x.cuts k).isEmpty) (do
        let q ← l3a_div p1.2.1 p1.1
        l3a_div q x.h) zero).link exact).Ensures
      (fun g => g = (Nsum / Wsum) / x.h) := by
    by_cases hb : x.cuts k = []
    · have hbempty : (x.cuts k).isEmpty = true := by simp [hb]
      have hfalse : (!(x.cuts k).isEmpty) = false := by simp [hbempty]
      have hNsum0 : Nsum = 0 := by
        simp [Nsum, hb]
      have hWsum0 : Wsum = 0 := by simp [Wsum, hb]
      rw [hfalse, hNsum0, hWsum0]
      simp only [l3a_cond, Bool.false_eq_true, if_false]
      change ((Method.done zero : Method (OpRet ℝ) ℝ).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp [hzero]
    · have htrue : (!(x.cuts k).isEmpty) = true := by
        have : (x.cuts k).isEmpty = false := by
          cases h : x.cuts k <;> simp_all
        simp [this]
      rw [htrue]
      simp only [l3a_cond, if_true, Method.link_bind, Method.ensures_bind]
      refine (l3a_div_spec p1.2.1 p1.1).weaken ?_
      intro q hq
      refine (l3a_div_spec q x.h).weaken ?_
      intro g hgv
      rw [hgv, hq, hN, hW]
  refine (hg.weaken ?_)
  intro g hgv
  -- negW conditional
  have hneg : ((l3a_cond (!(x.cuts k).isEmpty) (l3a_sub zero p1.1) zero).link exact).Ensures
      (fun negW => negW = -Wsum) := by
    by_cases hb : x.cuts k = []
    · have hbempty : (x.cuts k).isEmpty = true := by simp [hb]
      have hfalse : (!(x.cuts k).isEmpty) = false := by simp [hbempty]
      have hWsum0 : Wsum = 0 := by simp [Wsum, hb]
      rw [hfalse]
      simp only [l3a_cond, Bool.false_eq_true, if_false]
      change ((Method.done zero : Method (OpRet ℝ) ℝ).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp [hzero, hWsum0]
    · have htrue : (!(x.cuts k).isEmpty) = true := by
        have : (x.cuts k).isEmpty = false := by
          cases h : x.cuts k <;> simp_all
        simp [this]
      rw [htrue]
      simp only [l3a_cond, if_true]
      refine (l3a_sub_spec zero p1.1).weaken ?_
      intro negW hnegW
      rw [hnegW, hzero, hW]; ring
  refine (hneg.weaken ?_)
  intro negW hnegW
  -- scan2 conditional
  have hscan : ((l3a_cond (!(x.cuts k).isEmpty)
      (l3a_cutScan2 x k p1.1 negW rows cols (x.cuts k)) (rows, cols)).link exact).Ensures
      (fun rc =>
        rc.1 = l3a_applyRowUps rows (l3a_pCut k)
          (l3a_scan2Ups x k Wsum (-Wsum) (x.cuts k)) ∧
        rc.2 = l3a_applyColUps x cols (l3a_pCut k)
          (l3a_scan2Ups x k Wsum (-Wsum) (x.cuts k))) := by
    by_cases hb : x.cuts k = []
    · have hbempty : (x.cuts k).isEmpty = true := by simp [hb]
      have hfalse : (!(x.cuts k).isEmpty) = false := by simp [hbempty]
      rw [hfalse]
      simp only [l3a_cond, Bool.false_eq_true, if_false]
      change ((Method.done (rows, cols) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp [hb, l3a_applyRowUps, l3a_applyColUps, l3a_scan2Ups]
    · have htrue : (!(x.cuts k).isEmpty) = true := by
        have : (x.cuts k).isEmpty = false := by
          cases h : x.cuts k <;> simp_all
        simp [this]
      rw [htrue]
      simp only [l3a_cond, if_true]
      refine (l3a_cutScan2_spec x k p1.1 negW (x.cuts k) rows cols).weaken ?_
      intro rc hrc
      constructor
      · rw [hrc.1, hW, hnegW]
      · rw [hrc.2, hW, hnegW]
  refine (hscan.weaken ?_)
  intro rc hrc
  exact ⟨hgv, hrc.1, hrc.2⟩


noncomputable def l3a_cutW {n m J L K : ℕ} (x : IpmIn ℝ n m J L K) (k : Fin L) : ℝ :=
  ((x.cuts k).map (l3a_WTerm x k)).sum

noncomputable def l3a_cutN {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (k : Fin L) : ℝ :=
  ((x.cuts k).map (l3a_NumTerm x resBal resCap k)).sum

noncomputable def l3a_cutG {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ) (k : Fin L) : ℝ :=
  (l3a_cutN x resBal resCap k / l3a_cutW x k) / x.h

noncomputable def l3a_cutStep {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (st : (Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) ×
      ((Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) × (Fin (L + J) → ℝ)))
    (k : Fin L) :
    (Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) ×
      ((Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) × (Fin (L + J) → ℝ)) :=
  let W := l3a_cutW x k
  let ups := l3a_scan2Ups x k W (-W) (x.cuts k)
  (l3a_applyRowUps st.1 (l3a_pCut k) ups,
   (l3a_applyColUps x st.2.1 (l3a_pCut k) ups,
    Function.update st.2.2 (l3a_pCut k) (l3a_cutG x resBal resCap k)))

set_option maxHeartbeats 800000 in
lemma l3a_cutLoop_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (resBal : Fin n → ℝ) (resCap : Fin m → ℝ)
    (zero : ℝ) (hzero : zero = 0) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      ((l3a_cutLoop x resBal resCap zero ks rows cols gc).link exact).Ensures
        (fun out =>
          (out.1, (out.2.1, out.2.2)) =
            List.foldl (l3a_cutStep x resBal resCap) (rows, (cols, gc)) ks) := by
  intro ks
  induction ks with
  | nil =>
      intro rows cols gc
      unfold l3a_cutLoop
      change ((Method.done (rows, cols, gc) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp
  | cons k ks ih =>
      intro rows cols gc
      simp only [l3a_cutLoop]
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_processCut_spec x resBal resCap k zero hzero rows cols).weaken ?_
      intro pr hpr
      refine (ih pr.2.1 pr.2.2
        (Function.update gc (l3a_pCut k) pr.1)).weaken ?_
      intro out hout
      rw [List.foldl_cons]
      rw [hout]
      unfold l3a_cutStep
      dsimp only
      rw [hpr.1, hpr.2.1, hpr.2.2]
      rfl


lemma l3a_flowLoadEntry_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (zero four : ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (e : Fin m) :
    ((l3a_flowLoadEntry x zero four rows cols e).link exact).Ensures
      (fun out =>
        out.1 = Function.update rows (l3a_cFlow e)
          (rows (l3a_cFlow e) ++
            [(l3a_pLoad (x.group e),
              zero - (x.flow e * x.coeff e) / (four * x.load (x.group e)),
              |zero - (x.flow e * x.coeff e) / (four * x.load (x.group e))|)]) ∧
        out.2 = Function.update cols (l3a_pLoad (x.group e))
          (cols (l3a_pLoad (x.group e)) ++
            [(l3a_bFlow e,
              |zero - (x.flow e * x.coeff e) / (four * x.load (x.group e))|)])) := by
  unfold l3a_flowLoadEntry
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_mul_spec four (x.load (x.group e))).weaken ?_
  intro den hden
  refine (l3a_mul_spec (x.flow e) (x.coeff e)).weaken ?_
  intro p hp
  refine (l3a_div_spec p den).weaken ?_
  intro q hq
  refine (l3a_sub_spec zero q).weaken ?_
  intro val hval
  refine (l3a_abs_spec val).weaken ?_
  intro av hav
  subst val
  subst av
  subst q
  subst p
  subst den
  simp only [l3a_blockOfCoord, l3a_pLoad]
  exact ⟨rfl, rfl⟩

noncomputable def l3a_flowStepRow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (zero four : ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) (e : Fin m) :
    Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) :=
  let v := zero - (x.flow e * x.coeff e) / (four * x.load (x.group e))
  Function.update rows (l3a_cFlow e)
    (rows (l3a_cFlow e) ++ [(l3a_pLoad (x.group e), v, |v|)])

noncomputable def l3a_flowStepCol {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (zero four : ℝ)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (e : Fin m) :
    Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
  let v := zero - (x.flow e * x.coeff e) / (four * x.load (x.group e))
  Function.update cols (l3a_pLoad (x.group e))
    (cols (l3a_pLoad (x.group e)) ++ [(l3a_bFlow e, |v|)])

lemma l3a_flowLoadLoop_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (zero four : ℝ) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)),
      ((l3a_flowLoadLoop x zero four es rows cols).link exact).Ensures
        (fun out =>
          out.1 = List.foldl (l3a_flowStepRow x zero four) rows es ∧
          out.2 = List.foldl (l3a_flowStepCol x zero four) cols es) := by
  intro es
  induction es with
  | nil =>
      intro rows cols
      unfold l3a_flowLoadLoop
      change ((Method.done (rows, cols) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp
  | cons e es ih =>
      intro rows cols
      simp only [l3a_flowLoadLoop]
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_flowLoadEntry_spec x zero four rows cols e).weaken ?_
      intro rc hrc
      refine (ih rc.1 rc.2).weaken ?_
      intro out hout
      constructor
      · rw [hout.1, hrc.1]
        simp only [List.foldl_cons, l3a_flowStepRow]
      · rw [hout.2, hrc.2]
        simp only [List.foldl_cons, l3a_flowStepCol]

lemma l3a_loadEntry_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four quarter : ℝ) (resLoad : Fin J → ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
    (gc : Fin (L + J) → ℝ) (j : Fin J) :
    ((l3a_loadEntry x four quarter resLoad rows cols gc j).link exact).Ensures
      (fun out =>
        out.1 = Function.update rows (l3a_cLoad j)
          (rows (l3a_cLoad j) ++ [(l3a_pLoad j, quarter, |quarter|)]) ∧
        out.2.1 = Function.update cols (l3a_pLoad j)
          (cols (l3a_pLoad j) ++ [(l3a_bLoad (x.blockOf j), |quarter|)]) ∧
        out.2.2 = Function.update gc (l3a_pLoad j)
          ((resLoad j / (four * x.load j)) / x.h)) := by
  unfold l3a_loadEntry
  simp only [Method.link_bind, Method.ensures_bind]
  refine (l3a_abs_spec quarter).weaken ?_
  intro av hav
  refine (l3a_mul_spec four (x.load j)).weaken ?_
  intro den hden
  refine (l3a_div_spec (resLoad j) den).weaken ?_
  intro q hq
  refine (l3a_div_spec q x.h).weaken ?_
  intro g hg
  subst av
  subst g
  subst q
  subst den
  simp only [l3a_blockOfCoord, l3a_finSum_symm_cLoad, l3a_finSum_symm_cLoad',
    l3a_bLoad]
  exact ⟨rfl, rfl, rfl⟩

noncomputable def l3a_loadStepRow {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (quarter : ℝ)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ)) (j : Fin J) :
    Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ) :=
  Function.update rows (l3a_cLoad j)
    (rows (l3a_cLoad j) ++ [(l3a_pLoad j, quarter, |quarter|)])

noncomputable def l3a_loadStepCol {n m J L K : ℕ} (x : IpmIn ℝ n m J L K)
    (quarter : ℝ)
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ)) (j : Fin J) :
    Fin (L + J) → List (Fin (m + (m + K)) × ℝ) :=
  Function.update cols (l3a_pLoad j)
    (cols (l3a_pLoad j) ++ [(l3a_bLoad (x.blockOf j), |quarter|)])

noncomputable def l3a_loadStepG {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four : ℝ) (resLoad : Fin J → ℝ)
    (gc : Fin (L + J) → ℝ) (j : Fin J) : Fin (L + J) → ℝ :=
  Function.update gc (l3a_pLoad j) ((resLoad j / (four * x.load j)) / x.h)

lemma l3a_loadLoop_spec {n m J L K : ℕ}
    (x : IpmIn ℝ n m J L K) (four quarter : ℝ) (resLoad : Fin J → ℝ) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × ℝ × ℝ))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × ℝ))
      (gc : Fin (L + J) → ℝ),
      ((l3a_loadLoop x four quarter resLoad js rows cols gc).link exact).Ensures
        (fun out =>
          out.1 = List.foldl (l3a_loadStepRow x quarter) rows js ∧
          out.2.1 = List.foldl (l3a_loadStepCol x quarter) cols js ∧
          out.2.2 = List.foldl (l3a_loadStepG x four resLoad) gc js) := by
  intro js
  induction js with
  | nil =>
      intro rows cols gc
      unfold l3a_loadLoop
      change ((Method.done (rows, cols, gc) : Method (OpRet ℝ) _).link exact).Ensures _
      rw [l3a_link_done_ensures]
      simp
  | cons j js ih =>
      intro rows cols gc
      simp only [l3a_loadLoop]
      simp only [Method.link_bind, Method.ensures_bind]
      refine (l3a_loadEntry_spec x four quarter resLoad rows cols gc j).weaken ?_
      intro rc hrc
      refine (ih rc.1 rc.2.1 rc.2.2).weaken ?_
      intro out hout
      constructor
      · rw [hout.1, hrc.1]
        simp only [List.foldl_cons, l3a_loadStepRow]
      constructor
      · rw [hout.2.1, hrc.2.1]
        simp only [List.foldl_cons, l3a_loadStepCol]
      · rw [hout.2.2, hrc.2.2]
        simp only [List.foldl_cons, l3a_loadStepG]


/-! ### Refined cost and column-size helpers for L3a -/

lemma l3a_vinc_orig {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) (v : Fin n) :
    vinc x (l3a_origIdx (m := m) v) = x.inc v := by
  simp [vinc, l3a_origIdx]

lemma l3a_vinc_mid {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K) (e : Fin m) :
    vinc x (l3a_midIdx (n := n) e) = [e] := by
  simp [vinc, l3a_midIdx]

lemma l3a_sum_map_two_le {α : Type} (l : List α) (f : α → ℕ) (hf : ∀ a, 2 ≤ f a) :
    2 * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := hf a
      omega

lemma l3a_cutScan1_within_refined {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (k : Fin L) (hCost : ℕ) :
    ∀ (us : List (Fin (n + m))) (w num : V) (has : Bool),
      (l3a_cutScan1 x resBal resCap k w num has us).Within (opFee hCost)
        (3 * ((us.map (fun u => (vinc x u).length + 2)).sum)) := by
  intro us
  induction us with
  | nil => intro w num has; exact Method.within_pure _ _
  | cons u us ih =>
      intro w num has
      unfold l3a_cutScan1
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          have hu : u = l3a_origIdx (m := m) v := by
            simpa [l3a_origIdx] using congrArg finSumFinEquiv h
          refine (((l3a_add_within num (resBal v) hCost).bind
            (m := 3 * (x.inc v).length +
              3 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_)
          · intro num1
            have hinc : (l3a_cutIncPass1 x resCap k v w num1 has (x.inc v)).Within
                (opFee hCost) (3 * (x.inc v).length) :=
              l3a_cutIncPass1_within x resCap k v w num1 has hCost (x.inc v)
            refine (hinc.bind (m := 3 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_)
            intro st
            exact ih st.1 st.2.1 st.2.2
          · simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_orig]
            nlinarith
      | inr e =>
          simp only [h]
          have hu : u = l3a_midIdx (n := n) e := by
            simpa [l3a_midIdx] using congrArg finSumFinEquiv h
          have h1 : (l3a_cond (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k))
              (do
                let w' ← l3a_add w (x.flow e)
                pure (w', true)) (w, has)).Within (opFee hCost) 1 :=
            l3a_cond_within _ _ _ _ _ (by
              refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
              intro w'
              exact Method.within_pure _ _)
          refine (((l3a_add_within num (resCap e) hCost).bind
            (m := 1 + (1 + 3 * ((us.map (fun u => (vinc x u).length + 2)).sum))) ?_).mono ?_)
          · intro num1
            refine ((h1.bind (m := 1 + 3 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_)
            · intro wh1
              have h2 : (l3a_cond (!decide (l3a_origIdx (x.head e) ∈ x.cuts k))
                  (do
                    let w' ← l3a_add wh1.1 (x.slack e)
                    pure (w', true)) wh1).Within (opFee hCost) 1 :=
                l3a_cond_within _ _ _ _ _ (by
                  refine ((l3a_add_within _ _ hCost).bind (m := 0) ?_)
                  intro w'
                  exact Method.within_pure _ _)
              refine ((h2.bind (m := 3 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_)
              · intro wh2
                exact ih wh2.1 num1 wh2.2
              · omega
            · omega
          · simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_mid]
            omega

lemma l3a_cutScan2_within_refined {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (W negW : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (hCost : ℕ) :
    ∀ (us : List (Fin (n + m))),
      (l3a_cutScan2 x k W negW rows cols us).Within (opFee hCost)
        (4 * ((us.map (fun u => (vinc x u).length + 2)).sum)) := by
  intro us
  induction us generalizing rows cols with
  | nil => exact Method.within_pure _ _
  | cons u us ih =>
      unfold l3a_cutScan2
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          simp only [h]
          have hu : u = l3a_origIdx (m := m) v := by
            simpa [l3a_origIdx] using congrArg finSumFinEquiv h
          have hinc : (l3a_cutIncPass2 x k W negW v rows cols (x.inc v)).Within
              (opFee hCost) (4 * (x.inc v).length) :=
            l3a_cutIncPass2_within x k W negW v rows cols hCost (x.inc v)
          refine (((hinc.bind (m := 4 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_))
          · intro rc
            exact ih rc.1 rc.2
          · simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_orig]
            omega
      | inr e =>
          simp only [h]
          have hu : u = l3a_midIdx (n := n) e := by
            simpa [l3a_midIdx] using congrArg finSumFinEquiv h
          have h1 : (l3a_cond (!decide (l3a_origIdx (x.tail e) ∈ x.cuts k))
              (l3a_crossFlowUpdate x k W rows cols e) (rows, cols)).Within
              (opFee hCost) 2 :=
            l3a_cond_within _ _ _ _ _ (l3a_crossFlowUpdate_within x k W rows cols e hCost)
          refine (((h1.bind (m := 2 + 4 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_))
          · intro rc1
            have h2 : (l3a_cond (!decide (l3a_origIdx (x.head e) ∈ x.cuts k))
                (l3a_crossSlackUpdate x k W rc1.1 rc1.2 e) rc1).Within
                (opFee hCost) 2 :=
              l3a_cond_within _ _ _ _ _ (l3a_crossSlackUpdate_within x k W rc1.1 rc1.2 e hCost)
            refine (((h2.bind (m := 4 * ((us.map (fun u => (vinc x u).length + 2)).sum)) ?_).mono ?_))
            · intro rc2
              exact ih rc2.1 rc2.2
            · omega
          · simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_mid]
            omega

lemma l3a_processCut_within_refined {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (k : Fin L) (zero : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (hCost : ℕ) :
    (l3a_processCut x resBal resCap k zero rows cols).Within (opFee hCost)
      (10 * ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum) := by
  let S := ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum
  unfold l3a_processCut
  refine (((l3a_cutScan1_within_refined x resBal resCap k hCost
    (x.cuts k) zero zero false).bind
      (m := if (x.cuts k).isEmpty then 0 else 4 * S + 3) ?_).mono ?_)
  · intro p1
    dsimp only
    have hg : (l3a_cond (!(x.cuts k).isEmpty) (do
          let q ← l3a_div p1.2.1 p1.1
          l3a_div q x.h) zero).Within (opFee hCost)
        (if !(x.cuts k).isEmpty then 2 else 0) :=
      l3a_cond_within_ite _ _ _ hCost 2 (by
        refine ((l3a_div_within p1.2.1 p1.1 hCost).bind (m := 1) ?_)
        intro q
        exact l3a_div_within q x.h hCost)
    refine (((hg.bind (m := if !(x.cuts k).isEmpty then 1 + 4 * S else 0) ?_).mono ?_))
    · intro g
      have hneg : (l3a_cond (!(x.cuts k).isEmpty) (l3a_sub zero p1.1) zero).Within
          (opFee hCost) (if !(x.cuts k).isEmpty then 1 else 0) :=
        l3a_cond_within_ite _ _ _ hCost 1 (l3a_sub_within zero p1.1 hCost)
      refine (((hneg.bind (m := if !(x.cuts k).isEmpty then 4 * S else 0) ?_).mono ?_))
      · intro negW
        have hscan : (l3a_cond (!(x.cuts k).isEmpty)
            (l3a_cutScan2 x k p1.1 negW rows cols (x.cuts k)) (rows, cols)).Within
            (opFee hCost)
              (if !(x.cuts k).isEmpty then 4 * S else 0) :=
          l3a_cond_within_ite _ _ _ hCost (4 * S)
            (l3a_cutScan2_within_refined x k p1.1 negW rows cols hCost (x.cuts k))
        refine ((hscan.bind (m := 0) ?_))
        intro rc
        exact Method.within_pure _ _
      · cases hb : (x.cuts k).isEmpty <;> simp [hb]
    · cases hb : (x.cuts k).isEmpty
      · have hpos := l3a_len_pos_of_isEmpty_false (x.cuts k) hb
        have hge : 2 ≤ S := by
          have h2 := l3a_sum_map_two_le (x.cuts k) (fun u => (vinc x u).length + 2)
            (fun _ => by omega)
          have hpos2 : 0 < (x.cuts k).length := by omega
          omega
        simp [hb]
        omega
      · simp [hb]
  · cases hb : (x.cuts k).isEmpty
    · have hpos := l3a_len_pos_of_isEmpty_false (x.cuts k) hb
      have hge : 2 ≤ S := by
        have h2 := l3a_sum_map_two_le (x.cuts k) (fun u => (vinc x u).length + 2)
          (fun _ => by omega)
        have hpos2 : 0 < (x.cuts k).length := by omega
        omega
      simp only [hb, Bool.not_false, Bool.false_eq_true, if_true, if_false]
      omega
    · have hlen := l3a_len_zero_of_isEmpty_true (x.cuts k) hb
      have hmap : (x.cuts k).map (fun u => (vinc x u).length + 2) = [] := by
        cases hc : x.cuts k with
        | nil => simp
        | cons _ _ => simp [hc] at hb
      simp [hmap]

lemma l3a_cutLoop_within_refined {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (zero : V) (hCost : ℕ) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
      (gc : Fin (L + J) → V),
      (l3a_cutLoop x resBal resCap zero ks rows cols gc).Within (opFee hCost)
        (10 * (ks.map (fun k => ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum)).sum) := by
  intro ks
  induction ks with
  | nil => intro rows cols gc; exact Method.within_pure _ _
  | cons k ks ih =>
      intro rows cols gc
      simp only [l3a_cutLoop]
      have hproc := l3a_processCut_within_refined x resBal resCap k zero rows cols hCost
      refine (((hproc.bind (m := 10 * (ks.map (fun k =>
          ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum)).sum) ?_).mono ?_))
      · intro pr
        exact ih pr.2.1 pr.2.2 _
      · simp only [List.map_cons, List.sum_cons]
        nlinarith

end BlockFlow.Impl
