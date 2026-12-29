import BlockFlow.Impl.Fair.Rows
import BlockFlow.Impl.Fair.Interface
import BlockFlow.Impl.CMGPrep.Weights

/-!
# Row-local demand and capacity sums

The progress row is inserted by one local vertex and edge scan.
All other rows reuse their stored sparse vertex and crossing-edge
lists. Numerical sums and normalization therefore visit exactly
the represented memberships, including repeated rows at different
positions.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {n m L : ℕ} (G : Digraph n m)

/-- Insert the progress row at position zero, retaining fixed row order. -/
def RowData.extend (d : RowData n m L) (S : Vector Bool n) : RowData n m (L + 1) :=
  let vertices := (List.finRange n).filter (fun v => S[v.val])
  let edges := (List.finRange m).filter (fun e => S[(G.tail e).val] != S[(G.head e).val])
  ⟨Vector.ofFn (Fin.cases vertices (Buckets.row d.vertices)),
    Vector.ofFn (Fin.cases edges (Buckets.row d.edges))⟩

/-- A sparse row's two lists correctly enumerate its vertices and boundary. -/
structure RowData.WellFormed (d : RowData n m L) : Prop where
  nodup : ∀ i, (Buckets.row d.vertices i).Nodup
  edge_nodup : ∀ i, (Buckets.row d.edges i).Nodup
  edge_mem : ∀ i e, e ∈ Buckets.row d.edges i ↔
    G.Crosses (Buckets.row d.vertices i).toFinset e

-- Sketch: Both row representations of the original semantic family
-- identify the same crossing relation.
theorem RowData.Rep.wellFormed {d : RowData n m L} {cuts : List (Finset (Fin n))} {hL : cuts.length = L}
    (h : d.Rep G cuts hL) : d.WellFormed G := by
  subst L
  exact ⟨fun i => (h.vertices i).2, h.edge_nodup, fun i e => by
    have hv := (h.vertices i).1
    change (Buckets.row d.vertices i).toFinset = cuts.get i at hv
    rw [hv]
    exact h.edges i e⟩

-- Sketch: The added vertex list enumerates exactly the progress mask.
theorem extend_vertices_zero (d : RowData n m L) (S : Vector Bool n) :
    (Buckets.row (d.extend G S).vertices 0).toFinset = cutSet S := by
  ext v
  simp [RowData.extend, Buckets.row, cutSet]

-- Sketch: The extra list consists of distinct original indices
-- satisfying exactly the crossing membership predicate.
theorem extend_wellFormed {d : RowData n m L} (h : d.WellFormed G) (S : Vector Bool n) :
    (d.extend G S).WellFormed G := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [RowData.extend, Buckets.row] using (List.nodup_finRange n).filter (fun v => S[v.val])
    · simpa [RowData.extend, Buckets.row] using h.nodup j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [RowData.extend, Buckets.row] using (List.nodup_finRange m).filter (fun e => S[(G.tail e).val] != S[(G.head e).val])
    · simpa [RowData.extend, Buckets.row] using h.edge_nodup j
  · intro i e
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [extend_vertices_zero]
      simp only [RowData.extend, Buckets.row, Vector.getElem_ofFn, Fin.eta, Fin.cases_zero]
      cases ht : S[(G.tail e).val] <;> cases hh : S[(G.head e).val] <;>
        simp [ht, hh, Digraph.Crosses, cutSet]
    · simpa [RowData.extend, Buckets.row] using h.edge_mem j e

/-- Semantic row read associated to arbitrary capacity tables. -/
def RowData.model (d : RowData n m L) (caps : Fin L → Fin m → ℝ) (i : Fin L) : Row n m :=
  ⟨(Buckets.row d.vertices i).toFinset, caps i⟩

/-- Number of vertex memberships in the stored rows. -/
def RowData.vertexSize (d : RowData n m L) : ℕ := ∑ i, (Buckets.row d.vertices i).length

/-- Number of crossing-edge memberships in the stored rows. -/
def RowData.edgeSize (d : RowData n m L) : ℕ := ∑ i, (Buckets.row d.edges i).length

-- Sketch: The added row contains at most n vertex indices.
theorem extend_vertexSize (d : RowData n m L) (S : Vector Bool n) :
    (d.extend G S).vertexSize ≤ n + d.vertexSize := by
  rw [RowData.vertexSize, Fin.sum_univ_succ]
  apply Nat.add_le_add
  · simp only [RowData.extend, Buckets.row, Vector.getElem_ofFn, Fin.eta, Fin.cases_zero]
    simpa using List.length_filter_le (fun v : Fin n => S[v.val]) (List.finRange n)
  · simp [RowData.extend, RowData.vertexSize, Buckets.row]

-- Sketch: The added boundary contains at most m edge indices.
theorem extend_edgeSize (d : RowData n m L) (S : Vector Bool n) :
    (d.extend G S).edgeSize ≤ m + d.edgeSize := by
  rw [RowData.edgeSize, Fin.sum_univ_succ]
  apply Nat.add_le_add
  · simp only [RowData.extend, Buckets.row, Vector.getElem_ofFn, Fin.eta, Fin.cases_zero]
    simpa using List.length_filter_le
      (fun e => S[(G.tail e).val] != S[(G.head e).val]) (List.finRange m)
  · simp [RowData.extend, RowData.edgeSize, Buckets.row]

variable {V X : Type}

/-- Sum an explicitly indexed list using a shared zero cell. -/
def sumListM (zero : V) (f : X → V) (xs : List X) : Method (OpRet V) V :=
  xs.foldlM (fun a i => Method.ask (R := OpRet V) (.add a (f i))) zero

-- Sketch: The fold issues one addition per stored occurrence.
theorem sumListM_within (zero : V) (f : X → V) (xs : List X) (hCost : ℕ) :
    (sumListM zero f xs).Within (opFee hCost) xs.length := by
  have h (a : V) (i : X) :
      (Method.ask (R := OpRet V) (.add a (f i))).Within (opFee hCost) 1 := fun _ => Nat.le_refl _
  simpa [sumListM] using Method.Within.foldlM (fun _ => 1) h zero xs

-- Sketch: Induct on the list, adding its first element to the seed.
theorem sumListM_eval_seed (z : ℝ) (f : X → ℝ) (xs : List X) :
    evalExact (sumListM z f xs) = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp [sumListM]
  | cons x xs ih =>
    rw [sumListM, List.foldlM_cons, evalExact_bind]
    change evalExact (sumListM (z + f x) f xs) = _
    rw [ih]
    simp [add_assoc]

-- Sketch: A zero initial value leaves the ordinary list sum.
theorem sumListM_eval (f : X → ℝ) (xs : List X) :
    evalExact (sumListM 0 f xs) = (xs.map f).sum := by
  simpa using sumListM_eval_seed 0 f xs

-- Sketch: A gather with nonuniform fees uses exactly the sum over
-- its traversed finite range, rather than a dense worst-case row size.
theorem gather_within_sum {V X : Type} [Inhabited X] {f : Fin L → Method (OpRet V) X}
    {fee : Fin L → ℕ} {hCost : ℕ} (h : ∀ i, (f i).Within (opFee hCost) (fee i)) :
    (Method.gather f).Within (opFee hCost) (∑ i, fee i) := by
  rw [Method.gather_eq]
  refine (Method.Within.foldlM fee (fun t i => (h i).bind (m := 0)
    (fun _ => Method.within_pure _ _)) _ _).mono ?_
  rw [← List.sum_toFinset _ (List.nodup_finRange L), List.toFinset_finRange]

end BlockFlow.Impl.Fair
