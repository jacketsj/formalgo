import BlockFlow.Ipm.Nonlinear.Cache.PatchInvariant
import BlockFlow.Ipm.Nonlinear.Cache.Scatter

/-!
# Sparse block rate and first phase of the block update

The block rate is evaluated from the cached b_i and a_j values
over its deduplicated neighbors. After the chosen response is
known, update primal members and their accumulated norm, preserving
all price fields until the aggregate scratch contributions are ready.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem Finset

/-- Read the selected block rate using only its neighboring price rows. -/
def blockRateM {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (.const 0)
  let acc ← weightedSumM (d.neighbors i) st.a z
  let bF ← Method.ask (R := OpRet V) (.add (st.b i) (d.F0 i))
  let s ← Method.ask (R := OpRet V) (.add bF acc)
  let c ← Method.ask (R := OpRet V) (.const 200)
  Method.ask (R := OpRet V) (.mul c s)

-- Sketch: The aggregate neighbor row represents m_ij; substitute
-- the cached a_j, b_i and the static norm F_i(0).
theorem blockRateM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v) (i : Fin S.q) :
    evalExact (blockRateM d st i) = S.blockRate r v i := by
  have hs := weightedSumM_spec (hd.neighbors i) st.a
  simp only [blockRateM, evalExact_bind, evalExact_ask, evalOp]
  change ((200 : ℚ) : ℝ)*(st.b i+d.F0 i+evalExact (weightedSumM (d.neighbors i) st.a ((0 : ℚ) : ℝ))) = _
  rw [Rat.cast_zero]
  rw [hs,h.a_eq,h.b_eq,hd.F0]
  norm_num [SaddleSystem.blockRate]

-- Sketch: The neighbor fold takes two operations per entry, plus
-- five scalar requests to initialize and combine the rate.
theorem blockRateM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) (hCost : ℕ) :
    (blockRateM d st i).Within (opFee hCost) (5+2*(d.neighbors i).length) := by
  unfold blockRateM
  let n := 2*(d.neighbors i).length
  refine ask_then_within (n := 4+n) (by unfold n; simp [opFee] <;> omega) ?_
  intro z
  refine ((weightedSumM_within (d.neighbors i) st.a z hCost).bind (m := 4) ?_).mono
    (by unfold n; omega)
  intro acc
  refine ask_then_within (n := 3) (by simp [opFee]) ?_
  intro bF
  refine ask_then_within (n := 2) (by simp [opFee]) ?_
  intro s
  refine ask_then_within (n := 1) (by simp [opFee]) ?_
  intro c
  exact Method.within_ask (R := OpRet V) (.mul c s) (opFee hCost)

/-- Install the prepared primal vector and its norm and block-leaf
change, leaving every price field unchanged. -/
def installM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) (a : Prepare V N p) :
    Method (OpRet V) (State V N p q) := do
  let b ← Method.ask (R := OpRet V) (.add (st.b i) a.diff)
  let n ← Method.ask (R := OpRet V) (.add st.norm a.diff)
  let w ← blockValueM b (d.F0 i)
  let t ← setLeafM st.tree (blockLeaf i) w
  pure { st with
    r := a.r
    scratch := a.scratch
    b := Function.update st.b i b
    norm := n
    tree := t }

/-- Mathematical result of the charged installation. -/
noncomputable def installModel {N p q : ℕ} (d : Data ℝ N p q)
    (st : State ℝ N p q) (i : Fin q) (a : Prepare ℝ N p) : State ℝ N p q :=
  let b := st.b i+a.diff
  { st with
    r := a.r
    scratch := a.scratch
    b := Function.update st.b i b
    norm := st.norm+a.diff
    tree := setLeafModel st.tree (blockLeaf i) (200*(b+d.F0 i)) }

-- Sketch: Evaluate the scalar requests and tree write.
theorem installM_eval {N p q : ℕ} (d : Data ℝ N p q)
    (st : State ℝ N p q) (i : Fin q) (a : Prepare ℝ N p) :
    evalExact (installM d st i a) = installModel d st i a := by
  simp [installM, installModel, evalOp, setLeafM_eval]

-- Sketch: The installation writes only one leaf and updates two scalars.
theorem installM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (i : Fin q) (a : Prepare V N p) (hCost : ℕ) :
    (installM d st i a).Within (opFee hCost) (5+4*(Nat.log 2 (p+q+p)+2)) := by
  unfold installM
  let T := 4*(Nat.log 2 (p+q+p)+2)
  refine ask_then_within (n := 4+T) (by simp [opFee] <;> omega) ?_
  intro b
  refine ask_then_within (n := 3+T) (by simp [opFee] <;> omega) ?_
  intro n
  refine (blockValueM_within b (d.F0 i) hCost).bind (m := T) ?_
  intro w
  exact (setLeafM_within st.tree (blockLeaf i) w hCost).bind (m := 0)
    fun _ => Method.within_pure _ _

-- Sketch: Norm consistency uses the prepared primal norm difference.
-- The revised block leaf depends on the saved b_i and fixed F_i(0);
-- price and column leaves are unchanged.
theorem installModel_local {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {st : State ℝ S.N S.p S.q} (h : LocalRep S st)
    (i : Fin S.q) (a : Prepare ℝ S.N S.p)
    (hn : ∑ c, |a.r c| = (∑ c, |st.r c|)+a.diff) :
    LocalRep S (installModel d st i a) := by
  let out := installModel d st i a
  have hb : out.b = Function.update st.b i (st.b i+a.diff) := rfl
  have hn' : out.norm = (∑ c, |out.r c|)+∑ j, |out.v j| := by
    change st.norm+a.diff = (∑ c, |a.r c|)+∑ j, |st.v j|
    rw [h.norm_eq, hn]
    ring
  have hw : out.tree.weights = Function.update st.tree.weights (blockLeaf i)
      (200*(st.b i+a.diff+d.F0 i)) := rfl
  refine ⟨h.a_eq,h.P_eq,hn',?_,setLeafModel_inv h.tree_inv _ _⟩
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [hw, Function.update_of_ne (Ne.symm (blockLeaf_ne_priceLeaf i j))]
    exact h.leaves.1 j
  · intro l
    rw [hw,hb]
    by_cases hl : l=i
    · subst l; simp [hd.F0]
    · rw [Function.update_of_ne hl, Function.update_of_ne (fun h => hl ((blockLeaf_eq_iff l i).mp h))]
      exact h.leaves.2.1 l
  · intro j
    rw [hw, Function.update_of_ne (Ne.symm (blockLeaf_ne_colLeaf i j))]
    exact h.leaves.2.2 j

end BlockFlow.Ipm.Nonlinear.Cache
