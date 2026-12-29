import BlockFlow.Ipm.Nonlinear.Cache.Service
import BlockFlow.Gen.SparseNaturalSampler
import BlockFlow.Impl.SolverOpt

/-!
# Compact static column trees

The second-level sampler retains the nonzero block indices of
one column in increasing order. Each column gets its own tree of
that length, initialized once from its represented adjacency.
Padding to the entire block dimension would destroy sparsity.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Rbcd SaddleSystem Finset

structure ColumnTree (V : Type) (q : ℕ) where
  len : ℕ
  keys : Vector (Fin q) len
  tree : SumTreeState V len

instance {V : Type} [Inhabited V] {q : ℕ} : Inhabited (ColumnTree V q) :=
  ⟨⟨0, #v[], (sumTree V 0).initial⟩⟩

/-- Exact compressed representation of a static column. -/
structure ColumnTree.Rep (S : SaddleSystem) (j : Fin S.p) (a : ColumnTree ℝ S.q) : Prop where
  ordered : StrictMono a.keys.get
  support : ∀ i, (∀ k, a.keys.get k ≠ i) → S.mBlock i j = 0
  weight : a.tree.weights = fun k => S.mBlock (a.keys.get k) j
  tree : STTreeInv a.len a.tree.weights a.tree.tree

/-- Initialize one compressed column, from a single materialization
of its sparse entry list and the linear tree construction. -/
def columnM {V : Type} [Inhabited V] {q : ℕ} (es : Entries V (Fin q)) :
    Method (OpRet V) (ColumnTree V q) := do
  let xs : Vector (Fin q × V) es.length := ⟨es.toArray, by simp⟩
  let t ← loadLeavesM (fun k => (xs.get k).2)
  pure ⟨es.length, xs.map Prod.fst, t⟩

-- Sketch: Indexed reads of the materialized array agree with the
-- input list, and the tree builder represents precisely its weights.
theorem columnM_spec {S : SaddleSystem} {j : Fin S.p}
    {es : Entries ℝ (Fin S.q)} (h : EntriesRep es (fun i => S.mBlock i j))
    (hord : StrictMono (fun k : Fin es.length => (es.get k).1)) :
    (evalExact (columnM es)).Rep S j := by
  let xs : Vector (Fin S.q × ℝ) es.length := ⟨es.toArray, by simp⟩
  have hread : ∀ k : Fin es.length, xs.get k = es.get k := by
    intro k
    simp [xs, Vector.get, List.get_eq_getElem]
  have hk : (xs.map Prod.fst).get = fun k => (es.get k).1 := by
    funext k
    change (xs.map Prod.fst)[k.val] = (es.get k).1
    rw [Vector.getElem_map]
    exact congrArg Prod.fst (hread k)
  let t := evalExact (loadLeavesM (fun k => (xs.get k).2))
  obtain ⟨hw,ht⟩ := loadLeavesM_spec (fun k => (xs.get k).2)
  have he : evalExact (columnM es) = ⟨es.length,xs.map Prod.fst,t⟩ := by
    simp [columnM, xs, t]
  rw [he]
  constructor
  · exact hk.symm ▸ hord
  · intro i hi
    by_contra hne
    obtain ⟨e,he,hkey⟩ := List.mem_map.mp ((h.keys i).mpr hne)
    obtain ⟨k,hr⟩ := List.mem_iff_get.mp he
    exact hi k (by change (xs.map Prod.fst).get k = i; rw [hk]; change (es.get k).1 = i; rw [hr,hkey])
  · change t.weights = fun k => S.mBlock ((xs.map Prod.fst).get k) j
    rw [hw,hk]
    funext k
    rw [hread]
    exact h.value _ (List.get_mem _ _)
  · exact ht

-- Sketch: All scalar work is the one column's tree initialization.
theorem columnM_within {V : Type} [Inhabited V] {q : ℕ} (es : Entries V (Fin q)) (hCost : ℕ) :
    (columnM es).Within (opFee hCost) (4*es.length+4) := by
  unfold columnM
  exact (loadLeavesM_within _ hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Prepare all compact column trees once. -/
def columnsM {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q) :
    Method (OpRet V) (Fin p → ColumnTree V q) := Method.gather fun j => columnM (d.columns j)

-- Sketch: Every column is independently represented in its static tree.
theorem columnsM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q} (hd : d.Rep S)
    (hord : ∀ j, StrictMono (fun k : Fin (d.columns j).length => ((d.columns j).get k).1)) :
    ∀ j, (evalExact (columnsM d) j).Rep S j := by
  intro j
  rw [columnsM, eval_gather]
  exact columnM_spec (hd.columns j) (hord j)

-- Sketch: The summed bill is linear in the number of stored column entries.
theorem columnsM_within {V : Type} [Inhabited V] {N p q : ℕ} (d : Data V N p q) (hCost : ℕ) :
    (columnsM d).Within (opFee hCost) (∑ j, (4*(d.columns j).length+4)) :=
  gather_within_sum (fun j => columnM_within (d.columns j) hCost)

end BlockFlow.Ipm.Nonlinear.Cache
