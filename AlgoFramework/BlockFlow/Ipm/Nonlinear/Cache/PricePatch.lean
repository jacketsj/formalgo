import BlockFlow.Ipm.Nonlinear.Cache.Arithmetic

/-!
# Charged price-cache update

The price patch accepts a new price and the updated matrix and
column terms. It writes one price, its a_j and P_j, its two sampler
leaves, and the associated norm difference. This is shared by
scalar price steps and the unique neighbors of a vector block step.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Impl BlockFlow.Spec BlockFlow.Rbcd

/-- Evaluate the price rate from its cached components. -/
def priceValueM {V : Type} (g a b : V) : Method (OpRet V) V := do
  let ga ← Method.ask (R := OpRet V) (.abs g)
  let s ← Method.ask (R := OpRet V) (.add a ga)
  let s' ← Method.ask (R := OpRet V) (.add s b)
  let c ← Method.ask (R := OpRet V) (.const 200)
  Method.ask (R := OpRet V) (.mul c s')

def blockValueM {V : Type} (b f : V) : Method (OpRet V) V := do
  let s ← Method.ask (R := OpRet V) (.add b f)
  let c ← Method.ask (R := OpRet V) (.const 200)
  Method.ask (R := OpRet V) (.mul c s)

def colValueM {V : Type} (a t : V) : Method (OpRet V) V := do
  let c ← Method.ask (R := OpRet V) (.const 200)
  let d ← Method.ask (R := OpRet V) (.mul c a)
  Method.ask (R := OpRet V) (.mul d t)

-- Sketch: Evaluate the five scalar-service calls.
@[simp] theorem priceValueM_eval (g a b : ℝ) :
    evalExact (priceValueM g a b) = 200*(a+|g|+b) := by
  change ((200 : ℚ) : ℝ) * (a + |g| + b) = _
  norm_num

-- Sketch: Evaluate the three scalar-service calls.
@[simp] theorem blockValueM_eval (b f : ℝ) : evalExact (blockValueM b f) = 200*(b+f) := by
  change ((200 : ℚ) : ℝ) * (b + f) = _
  norm_num

-- Sketch: Evaluate the three scalar-service calls.
@[simp] theorem colValueM_eval (a t : ℝ) : evalExact (colValueM a t) = 200*a*t := by
  change ((200 : ℚ) : ℝ) * a * t = _
  norm_num

-- Sketch: Each request in the fixed sequence costs one.
theorem priceValueM_within {V : Type} (g a b : V) (hCost : ℕ) :
    (priceValueM g a b).Within (opFee hCost) 5 := by
  unfold priceValueM
  refine ask_then_within (n := 4) (by simp [opFee] <;> omega) ?_
  intro ga
  refine ask_then_within (n := 3) (by simp [opFee] <;> omega) ?_
  intro s
  refine ask_then_within (n := 2) (by simp [opFee] <;> omega) ?_
  intro s'
  refine ask_then_within (n := 1) (by simp [opFee] <;> omega) ?_
  intro c
  exact Method.within_ask (R := OpRet V) (.mul c s') (opFee hCost)

-- Sketch: Three arithmetic requests.
theorem blockValueM_within {V : Type} (b f : V) (hCost : ℕ) :
    (blockValueM b f).Within (opFee hCost) 3 := by
  unfold blockValueM
  refine ask_then_within (n := 2) (by simp [opFee] <;> omega) ?_
  intro s
  refine ask_then_within (n := 1) (by simp [opFee] <;> omega) ?_
  intro c
  exact Method.within_ask (R := OpRet V) (.mul c s) (opFee hCost)

-- Sketch: Three arithmetic requests.
theorem colValueM_within {V : Type} (a t : V) (hCost : ℕ) :
    (colValueM a t).Within (opFee hCost) 3 := by
  unfold colValueM
  refine ask_then_within (n := 2) (by simp [opFee] <;> omega) ?_
  intro c
  refine ask_then_within (n := 1) (by simp [opFee] <;> omega) ?_
  intro d
  exact Method.within_ask (R := OpRet V) (.mul d t) (opFee hCost)

/-- Prediction using the current scalar cache. -/
def predictM {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) : Method (OpRet V) V := do
  let h ← Method.ask (R := OpRet V) (.H (st.v j))
  let eg ← Method.ask (R := OpRet V) (.add (d.g j) (st.MTr j))
  let mh ← Method.ask (R := OpRet V) (.mul d.mu h)
  let res ← Method.ask (R := OpRet V) (.add eg mh)
  let frac ← Method.ask (R := OpRet V) (.div res (st.P j))
  let arg ← Method.ask (R := OpRet V) (.sub h frac)
  Method.ask (R := OpRet V) (.Hinv arg)

-- Sketch: Substitute the represented matrix product, rate and scalars.
theorem predictM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v) (j : Fin S.p) :
    evalExact (predictM d st j) = S.predict r v j := by
  change BlockFlow.Hinv (BlockFlow.H (st.v j) -
      (d.g j + st.MTr j + d.mu * BlockFlow.H (st.v j)) / st.P j) = _
  rw [h.v_eq, h.MTr_eq, h.P_eq, hd.g, hd.mu]
  rfl

-- Sketch: Prediction costs five unit operations and two evaluations
-- of the scalar regularizer.
theorem predictM_within {V : Type} {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) (hCost : ℕ) :
    (predictM d st j).Within (opFee hCost) (5+2*hCost) := by
  unfold predictM
  refine ask_then_within (n := 5+hCost) (by simp [opFee] <;> omega) ?_
  intro h
  refine ask_then_within (n := 4+hCost) (by simp [opFee] <;> omega) ?_
  intro eg
  refine ask_then_within (n := 3+hCost) (by simp [opFee] <;> omega) ?_
  intro mh
  refine ask_then_within (n := 2+hCost) (by simp [opFee] <;> omega) ?_
  intro res
  refine ask_then_within (n := 1+hCost) (by simp [opFee] <;> omega) ?_
  intro frac
  refine ask_then_within (n := hCost) (by simp [opFee] <;> omega) ?_
  intro arg
  exact Method.within_ask (R := OpRet V) (.Hinv arg) (opFee hCost)

/-- Pure tree update used only to state exact arithmetic simulation. -/
noncomputable def setLeafModel {n : ℕ} (tree : SumTreeState ℝ n) (i : Fin n) (x : ℝ) :
    SumTreeState ℝ n :=
  ⟨modelRebuild (stUpdateNode tree.tree (STLevels n) i.val x) (STLevels n-1) (i.val/2),
    Function.update tree.weights i x⟩

-- Sketch: Exact scalar replies realize the ancestor rebuild.
theorem setLeafM_eval {n : ℕ} (tree : SumTreeState ℝ n) (i : Fin n) (x : ℝ) :
    evalExact (setLeafM tree i x) = setLeafModel tree i x := by
  have he := evalExact_of_link (link_rebuild n (stUpdateNode tree.tree (STLevels n) i.val x)
    (STLevels n-1) (i.val/2))
  simp only [setLeafM, sumTree, evalExact_bind, evalExact_pure, setLeafModel]
  rw [he]

-- Sketch: The modeled tree update changes precisely one leaf and
-- preserves the sum tree invariant.
theorem setLeafModel_inv {n : ℕ} {tree : SumTreeState ℝ n}
    (ht : STTreeInv n tree.weights tree.tree) (i : Fin n) (x : ℝ) :
    STTreeInv n (setLeafModel tree i x).weights (setLeafModel tree i x).tree :=
  STTreeInv_modelRebuild_set n tree.weights tree.tree ht i x

/-- Update the dynamic price fields and two leaves using the
supplied new matrix and column terms. -/
def writePriceM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) (vnew mnew bnew : V) :
    Method (OpRet V) (State V N p q) := do
  let av ← Method.ask (R := OpRet V) (.abs vnew)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let a ← Method.ask (R := OpRet V) (.add one av)
  let P ← priceValueM (d.g j) a bnew
  let C ← colValueM a (d.colTotal j)
  let diff ← Method.ask (R := OpRet V) (.sub a (st.a j))
  let norm ← Method.ask (R := OpRet V) (.add st.norm diff)
  let t ← setLeafM st.tree (priceLeaf j) P
  let t' ← setLeafM t (colLeaf j) C
  pure { st with
    v := Function.update st.v j vnew
    a := Function.update st.a j a
    MTr := Function.update st.MTr j mnew
    colB := Function.update st.colB j bnew
    P := Function.update st.P j P
    norm := norm
    tree := t' }

/-- The exact arithmetic model of a single price patch. -/
noncomputable def writePriceModel {N p q : ℕ} (d : Data ℝ N p q)
    (st : State ℝ N p q) (j : Fin p) (vnew mnew bnew : ℝ) : State ℝ N p q :=
  let a := 1+|vnew|
  let P := 200*(a+|d.g j|+bnew)
  let C := 200*a*d.colTotal j
  let t := setLeafModel st.tree (priceLeaf j) P
  let t' := setLeafModel t (colLeaf j) C
  { st with
    v := Function.update st.v j vnew
    a := Function.update st.a j a
    MTr := Function.update st.MTr j mnew
    colB := Function.update st.colB j bnew
    P := Function.update st.P j P
    norm := st.norm+(a-st.a j)
    tree := t' }

/-- Exact arithmetic yields the single-entry patch. -/
-- Sketch: Evaluate scalar requests and the two charged tree writes.
theorem writePriceM_eval {N p q : ℕ} (d : Data ℝ N p q)
    (st : State ℝ N p q) (j : Fin p) (vnew mnew bnew : ℝ) :
    evalExact (writePriceM d st j vnew mnew bnew) = writePriceModel d st j vnew mnew bnew := by
  simp [writePriceM, writePriceModel, evalOp, setLeafM_eval]

-- Sketch: Thirteen scalar requests and two logarithmic leaf writes.
theorem writePriceM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q)
    (st : State V N p q) (j : Fin p) (vnew mnew bnew : V) (hCost : ℕ) :
    (writePriceM d st j vnew mnew bnew).Within (opFee hCost)
      (13+8*(Nat.log 2 (p+q+p)+2)) := by
  unfold writePriceM
  let T := 4*(Nat.log 2 (p+q+p)+2)
  have hT : T+T = 8*(Nat.log 2 (p+q+p)+2) := by unfold T; omega
  rw [← hT]
  refine ask_then_within (n := 12+(T+T)) (by simp [opFee] <;> omega) ?_
  intro av
  refine ask_then_within (n := 11+(T+T)) (by simp [opFee] <;> omega) ?_
  intro one
  refine ask_then_within (n := 10+(T+T)) (by simp [opFee] <;> omega) ?_
  intro a
  refine ((priceValueM_within (d.g j) a bnew hCost).bind (m := 5+(T+T)) ?_).mono (by omega)
  intro P
  refine ((colValueM_within a (d.colTotal j) hCost).bind (m := 2+(T+T)) ?_).mono (by omega)
  intro C
  refine ask_then_within (n := 1+(T+T)) (by simp [opFee] <;> omega) ?_
  intro diff
  refine ask_then_within (n := T+T) (by simp [opFee] <;> omega) ?_
  intro norm
  refine (setLeafM_within st.tree (priceLeaf j) P hCost).bind (m := T) ?_
  intro t
  exact (setLeafM_within t (colLeaf j) C hCost).bind (m := 0) fun _ =>
    Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Cache
