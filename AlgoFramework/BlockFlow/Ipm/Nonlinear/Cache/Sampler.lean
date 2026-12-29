import BlockFlow.Ipm.Nonlinear.Cache.Columns

/-!
# Sparse two-level selection

Draw from the maintained top tree. A column leaf invokes precisely
one compact static column tree. Both draws use the same public
uniform thresholds as the two-level sampling law of §5.2.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem

/-- A uniform draw converted to an opaque scalar threshold. -/
def thresholdM {V : Type} {D : ℕ} (B : V) (x : Fin D) : Method (OpRet V) V := do
  let k ← Method.ask (R := OpRet V) (.const ((x.val+1 : ℕ) : ℚ))
  let num ← Method.ask (R := OpRet V) (.mul k B)
  let den ← Method.ask (R := OpRet V) (.const (D : ℚ))
  Method.ask (R := OpRet V) (.div num den)

-- Sketch: Evaluate the four scalar requests.
theorem thresholdM_eval {D : ℕ} (B : ℝ) (x : Fin D) :
    evalExact (thresholdM B x) = ((x.val : ℝ)+1)*B/D := by
  simp only [thresholdM,evalExact_bind,evalExact_ask,evalOp]
  change (((x.val+1 : ℕ) : ℚ) : ℝ)*B/((D : ℚ) : ℝ) = _
  push_cast
  rfl

-- Sketch: The threshold takes four scalar operations.
theorem thresholdM_within {V : Type} {D : ℕ} (B : V) (x : Fin D) (hCost : ℕ) :
    (thresholdM B x).Within (opFee hCost) 4 := by
  unfold thresholdM
  refine ask_then_within (n := 3) (by simp [opFee]) ?_
  intro k
  refine ask_then_within (n := 2) (by simp [opFee]) ?_
  intro num
  refine ask_then_within (n := 1) (by simp [opFee]) ?_
  intro den
  exact Method.within_ask (R := OpRet V) (.div num den) (opFee hCost)

/-- Extract a selected leaf, using the logarithmic sum-tree draw. -/
def drawM {V : Type} [Inhabited V] {n : ℕ} (t : SumTreeState V n) (u : V) :
    Method (OpRet V) (Option (Fin n)) := do
  let res ← (sumTree V n).update (.draw u) t
  match res.1 with
  | .pick o => pure o
  | _ => pure none

-- Sketch: Reuse the exact threshold-interval specification of the
-- existing sum tree.
theorem drawM_eval {n : ℕ} (t : SumTreeState ℝ n) (u : ℝ)
    (h : STTreeInv n t.weights t.tree) (hw : ∀ i, 0 ≤ t.weights i) :
    evalExact (drawM t u) = drawSpec t.weights u := by
  have he := evalExact_of_link (sumTree_draw_ensures n u t h)
  unfold drawM
  rw [evalExact_bind, he.2.2 hw]
  rfl

-- Sketch: The pure result projection adds no scalar work.
theorem drawM_within {V : Type} [Inhabited V] {n : ℕ}
    (t : SumTreeState V n) (u : V) (hCost : ℕ) :
    (drawM t u).Within (opFee hCost) (4*(Nat.log 2 n+2)) := by
  unfold drawM
  refine (sumTree_within V n hCost (.draw u) t).bind (m := 0) ?_
  intro res
  cases res.1 <;> exact Method.within_pure _ _

/-- All scalar work for a compact second-level column draw. -/
def columnDrawM {V : Type} [Inhabited V] {q D : ℕ}
    (a : ColumnTree V q) (T : V) (x : Fin D) : Method (OpRet V) (Option (Fin q)) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let empty : Bool ← Method.ask (R := OpRet V) (.le T zero)
  if empty then pure none else do
    let u ← thresholdM T x
    let l ← drawM a.tree u
    pure (l.map a.keys.get)

-- Sketch: When the total is positive, ordered compression removes
-- precisely the unused zero weights from the reference column.
-- Both draws therefore return the same original block index.
theorem columnDrawM_eval {S : SaddleSystem} {j : Fin S.p} {a : ColumnTree ℝ S.q}
    (h : a.Rep S j) {D : ℕ} [NeZero D] (x : Fin D) :
    evalExact (columnDrawM a (S.colTotal j) x) =
      if 0 < S.colTotal j then
        Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x else none := by
  simp only [columnDrawM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero]
  by_cases hp : 0 < S.colTotal j
  · rw [if_pos hp]
    have hb : decide (S.colTotal j ≤ 0) = false := decide_eq_false hp.not_ge
    simp only [hb, Bool.false_eq_true, if_false, evalExact_bind, evalExact_pure, thresholdM_eval]
    have hw : ∀ i, 0 ≤ S.mBlock i j := fun i => mBlock_nonneg S i j
    have hwt : ∀ k, 0 ≤ a.tree.weights k := by intro k; rw [h.weight]; exact hw _
    rw [drawM_eval a.tree _ h.tree hwt, h.weight,
      ← select_eq_draw hp (fun k => S.mBlock (a.keys.get k) j) (fun k => hw _) x]
    exact Gen.NaturalSampler.select_compressed hp hw h.ordered h.support x
  · rw [if_neg hp]
    have hb : decide (S.colTotal j ≤ 0) = true := decide_eq_true (le_of_not_gt hp)
    simp only [hb, if_true, evalExact_pure]

-- Sketch: Two requests handle the empty-column guard; the other
-- branch pays for the threshold and one compact tree descent.
theorem columnDrawM_within {V : Type} [Inhabited V] {q D : ℕ}
    (a : ColumnTree V q) (T : V) (x : Fin D) (hCost : ℕ) :
    (columnDrawM a T x).Within (opFee hCost) (6+4*(Nat.log 2 a.len+2)) := by
  unfold columnDrawM
  let C := 4*(Nat.log 2 a.len+2)
  refine ask_then_within (n := 5+C) (by simp [opFee] <;> omega) ?_
  intro zero
  refine ask_then_within (n := 4+C) (by simp [opFee] <;> omega) ?_
  intro empty
  cases empty
  · simp only [Bool.false_eq_true, if_false]
    refine (thresholdM_within T x hCost).bind (m := C) ?_
    intro u
    exact (drawM_within a.tree u hCost).bind (m := 0) (fun _ => Method.within_pure _ _)
  · exact Method.within_pure _ _

/-- One two-level option draw from the actual cache and static trees. -/
def selectM {V : Type} [Inhabited V] {N p q D : ℕ}
    (d : Data V N p q) (cols : Fin p → ColumnTree V q) (st : State V N p q)
    (B : V) (x : Fin D × Fin D) : Method (OpRet V) (Option (Fin (p+q))) := do
  let u ← thresholdM B x.1
  let l ← drawM st.tree u
  match l with
  | none => pure none
  | some l =>
    Fin.addCases
      (motive := fun _ => Method (OpRet V) (Option (Fin (p+q))))
      (Fin.addCases
        (motive := fun _ => Method (OpRet V) (Option (Fin (p+q))))
        (fun j => pure (some (Fin.castAdd q j))) (fun i => pure (some (Fin.natAdd p i))))
      (fun j => do
        let i ← columnDrawM (cols j) (d.colTotal j) x.2
        pure (i.map (Fin.natAdd p))) l

-- Sketch: The first descent uses the maintained leaf invariant.
-- Price and block leaves return their own option immediately.
-- The column branch uses the compact selection law.
theorem selectM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {cols : Fin S.p → ColumnTree ℝ S.q} {st : State ℝ S.N S.p S.q} {r v}
    (hd : d.Rep S) (hc : ∀ j, (cols j).Rep S j) (h : st.Rep S r v)
    {D : ℕ} [NeZero D] {B : ℝ} (hB : 0 < B) (x : Fin D × Fin D) :
    evalExact (selectM d cols st B x) = S.sel2 B D r v x := by
  have hw : ∀ l, 0 ≤ st.tree.weights l := by rw [h.leaf_eq]; exact leafWeight_nonneg S r v
  simp only [selectM, evalExact_bind, thresholdM_eval, drawM_eval st.tree _ h.tree_inv hw,
    h.leaf_eq, ← select_eq_draw hB _ (leafWeight_nonneg S r v) x.1, sel2]
  cases hsel : Gen.Selection.select D B (S.leafWeight r v) x.1 with
  | none => rfl
  | some l =>
    induction l using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left j => simp [evalExact_pure]
      | right i => simp [evalExact_pure]
    | right j =>
      simp only [Fin.addCases_right, evalExact_bind, evalExact_pure, hd.colTotal,
        columnDrawM_eval (hc j), evalExact_map]
      split <;> rfl

-- Sketch: The first draw is logarithmic. At most one column draw
-- occurs, and its compact length is bounded by the supplied cap.
theorem selectM_within {V : Type} [Inhabited V] {N p q D : ℕ}
    (d : Data V N p q) (cols : Fin p → ColumnTree V q) (st : State V N p q)
    (B : V) (x : Fin D × Fin D) (hCost C : ℕ) (hc : ∀ j, (cols j).len ≤ C) :
    (selectM d cols st B x).Within (opFee hCost)
      (10+4*(Nat.log 2 (p+q+p)+2)+4*(Nat.log 2 C+2)) := by
  unfold selectM
  let T := 4*(Nat.log 2 (p+q+p)+2)
  let W := 6+4*(Nat.log 2 C+2)
  refine ((thresholdM_within B x.1 hCost).bind (m := T+W) ?_).mono
    (by unfold T W; omega)
  intro u
  refine (drawM_within st.tree u hCost).bind (m := W) ?_
  intro l
  cases l with
  | none => exact Method.within_pure _ _
  | some l =>
    induction l using Fin.addCases with
    | left t =>
      induction t using Fin.addCases with
      | left j => simp only [Fin.addCases_left]; exact Method.within_pure _ _
      | right i => simp only [Fin.addCases_left,Fin.addCases_right]; exact Method.within_pure _ _
    | right j =>
      simp only [Fin.addCases_right]
      exact ((columnDrawM_within (cols j) (d.colTotal j) x.2 hCost).bind (m := 0)
        (fun _ => Method.within_pure _ _)).mono (by unfold W; have := Nat.log_mono_right (b := 2) (hc j); omega)

end BlockFlow.Ipm.Nonlinear.Cache
