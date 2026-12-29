import BlockFlow.Ipm.Nonlinear.Cache.State

/-!
# Charged tree writes and initialization

Use the existing scalar-service sum tree. Updating one leaf touches
only its ancestors, and a full initialization is performed once.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Impl BlockFlow.Spec

/-- Update one sampler leaf with a logarithmic charged tree walk. -/
def setLeafM {V : Type} [Inhabited V] {n : ℕ}
    (tree : SumTreeState V n) (i : Fin n) (x : V) :
    Method (OpRet V) (SumTreeState V n) := do
  let out ← (sumTree V n).update (.set i x) tree
  pure out.2

/-- Initialize the top-level tree from the prepared leaf values. -/
def loadLeavesM {V : Type} [Inhabited V] {n : ℕ} (w : Fin n → V) :
    Method (OpRet V) (SumTreeState V n) := do
  let out ← (sumTree V n).update (.load w) (sumTree V n).initial
  pure out.2

-- Sketch: Exact execution of the update is the specified rebuild
-- of the ancestor path, which preserves the sum tree invariant.
theorem setLeafM_spec {n : ℕ} (tree : SumTreeState ℝ n) (i : Fin n) (x : ℝ)
    (h : STTreeInv n tree.weights tree.tree) :
    let out := evalExact (setLeafM tree i x)
    out.weights = Function.update tree.weights i x ∧ STTreeInv n out.weights out.tree := by
  have he := evalExact_of_link (link_rebuild n (stUpdateNode tree.tree (STLevels n) i.val x)
    (STLevels n-1) (i.val/2))
  simp only [setLeafM, sumTree, evalExact_bind, evalExact_pure]
  rw [he]
  exact ⟨trivial, STTreeInv_modelRebuild_set n tree.weights tree.tree h i x⟩

-- Sketch: The tree builder initializes the leaves and then all
-- parent levels from their child sums.
theorem loadLeavesM_spec {n : ℕ} (w : Fin n → ℝ) :
    let out := evalExact (loadLeavesM w)
    out.weights = w ∧ STTreeInv n out.weights out.tree := by
  have h1 := evalExact_of_link (link_buildLeaves n w (fun _ _ => (default : ℝ)) (STLeafStart n))
  have h2 := evalExact_of_link (link_buildAbove n
    (modelBuildLeaves n w (fun _ _ => (default : ℝ)) (STLeafStart n)) (STLevels n-1))
  simp only [loadLeavesM, sumTree, evalExact_bind, evalExact_pure]
  rw [h1, h2]
  exact ⟨trivial, modelBuildTree_inv n w (fun _ _ => (default : ℝ))⟩

-- Sketch: Reuse the sum-tree all-reply operation allowance.
theorem setLeafM_within {V : Type} [Inhabited V] {n : ℕ}
    (tree : SumTreeState V n) (i : Fin n) (x : V) (hCost : ℕ) :
    (setLeafM tree i x).Within (opFee hCost) (4*(Nat.log 2 n+2)) :=
  (sumTree_within V n hCost (.set i x) tree).bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: The full tree build is linear in its declared leaf count.
theorem loadLeavesM_within {V : Type} [Inhabited V] {n : ℕ} (w : Fin n → V) (hCost : ℕ) :
    (loadLeavesM w).Within (opFee hCost) (4*n+4) :=
  (sumTree_within V n hCost (.load w) (sumTree V n).initial).bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Cache
