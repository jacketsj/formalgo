import BlockFlow.Impl.Finite.OuterPoint
import BlockFlow.Impl.Point.EventPlan

/-! Integer boundary weights of the represented cuts. The graph
service and outer price update use the same split weights; no
additional rounding of a boundary weight is necessary. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.GridBracket Engine.Library BlockFlow.Impl BlockFlow.Ipm.PriceRep
open Finset

namespace PointData

variable {n m J : ℕ}

/-- Common-scale numerator of a split half-edge weight. -/
def splitNum (p : PointData n m J) (e : Fin (m+m)) : ℕ :=
  if h : e.val < m then p.flow[e.val] else p.slack[e.val-m]'(by omega)

/-- The graph service can use these integer capacities directly:
all decoded split weights share one scale. -/
-- Sketch: Split by half-edge kind and read the corresponding vector.
theorem splitNum_value {I : BlockInstance} (p : PointData I.n I.m I.J) (S : ℕ)
    (e : Fin (I.m+I.m)) : point S (p.splitNum e) = splitWeights I (p.primal S) e := by
  induction e using Fin.addCases with
  | left e => simp [splitNum,splitWeights,PointData.primal,PointData.primalNum,BlockInstance.flowOf,e.isLt]
  | right e =>
    have he : ¬ I.m + e.val < I.m := by omega
    rw [splitWeights,Fin.addCases_right]
    simp [splitNum,PointData.primal,PointData.primalNum,BlockInstance.slackOf,he]

end PointData

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- An incident half-edge is generated at its original vertex
when the supplied incidence list covers its original edge. -/
-- Sketch: In both half-edge cases the respective endpoint test
-- emits the half-edge in the flatmapped actual incidence list.
theorem mem_incident_original
    (hi : ∀ v e, e ∈ x.inc v ↔ x.tail e=v ∨ x.head e=v) (e : Fin (m+m)) :
    e ∈ Point.incident x (Point.original x e) := by
  induction e using Fin.addCases with
  | left e =>
    simp only [Point.original,Fin.val_castAdd,dif_pos e.isLt,Fin.eta]
    simp only [Point.incident,Fin.val_castAdd,dif_pos (x.tail e).isLt,Fin.eta,
      List.mem_flatMap]
    exact ⟨e,(hi _ _).mpr (Or.inl rfl),by simp⟩
  | right e =>
    have he : ¬ m+e.val < m := by omega
    simp only [Point.original,Fin.val_natAdd,dif_neg he,Nat.add_sub_cancel_left]
    simp only [Point.incident,Fin.val_castAdd,dif_pos (x.head e).isLt,Fin.eta,
      List.mem_flatMap]
    exact ⟨e,(hi _ _).mpr (Or.inr rfl),by simp⟩

/-- Both half-edges are generated at their midpoint. -/
-- Sketch: The midpoint branch returns the two indexed halves.
theorem mem_incident_midpoint (e : Fin (m+m)) :
    e ∈ Point.incident x (Point.midpoint e) := by
  induction e using Fin.addCases with
  | left e =>
    simp only [Point.midpoint,Fin.val_castAdd,dif_pos e.isLt,Fin.eta]
    have he : ¬ n + e.val < n := by omega
    simp [Point.incident,he]
  | right e =>
    have he : ¬ m + e.val < m := by omega
    have hu : ¬ n + e.val < n := by omega
    simp [Point.midpoint,Point.incident,he,hu]

/-- The ordered sparse boundary scan contains exactly the edges
with different endpoint membership bits. -/
-- Sketch: A crossing has a listed endpoint. The corresponding
-- incidence enumeration contains the half-edge, so the candidate
-- filter cannot omit a crossing.
theorem mem_reference
    (hi : ∀ v e, e ∈ x.inc v ↔ x.tail e=v ∨ x.head e=v) (k : Fin L) (e : Fin (m+m)) :
    e ∈ Point.reference x k ↔ Point.crosses x (fun u => decide (u ∈ x.cuts k)) e = true := by
  simp only [Point.reference,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,and_iff_left_iff_imp]
  intro h
  apply List.mem_flatMap.mpr
  by_cases hA : Point.original x e ∈ x.cuts k
  · exact ⟨_,hA,mem_incident_original x hi e⟩
  · have hB : Point.midpoint e ∈ x.cuts k := by
      simpa [Point.crosses,hA] using h
    exact ⟨_,hB,mem_incident_midpoint x e⟩

variable {I : BlockInstance}

/-- For represented graph endpoints and cut rows the event set is
exactly the split-graph boundary, including loops and parallel edges. -/
-- Sketch: Match original and midpoint indices for each half-edge;
-- the boolean crossing test is the undirected boundary predicate.
theorem eventSet (cuts : List (Finset (Fin (I.n+I.m))))
    (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hi : ∀ v e, e ∈ x.inc v ↔ x.tail e=v ∨ x.head e=v)
    (ht : x.tail=I.G.tail) (hh : x.head=I.G.head)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts[k]) (k : Fin cuts.length) :
    (Buckets.row (Point.events x) k).toFinset =
      univ.filter (fun e => (splitGraph I.G).Crosses cuts[k] e) := by
  ext e
  rw [Point.row_events,List.mem_toFinset,mem_reference x hi,mem_filter]
  have hmem (u : Fin (I.n+I.m)) : u ∈ x.cuts k ↔ u ∈ cuts[k] := by
    rw [← hc k,List.mem_toFinset]
  have ho : Point.original x e = (splitGraph I.G).tail e := by
    induction e using Fin.addCases with
    | left e => simp [Point.original,splitGraph,ht,e.isLt]
    | right e =>
      have he : ¬ I.m + e.val < I.m := by omega
      rw [show (splitGraph I.G).tail (Fin.natAdd I.m e) = Fin.castAdd I.m (I.G.head e) from
        by simp only [splitGraph,Fin.addCases_right]]
      simp [Point.original,hh,he]
  have hm : Point.midpoint e = (splitGraph I.G).head e := by
    induction e using Fin.addCases with
    | left e => simp [Point.midpoint,splitGraph,e.isLt]
    | right e =>
      have he : ¬ I.m + e.val < I.m := by omega
      rw [show (splitGraph I.G).head (Fin.natAdd I.m e) = Fin.natAdd I.n e from
        by simp only [splitGraph,Fin.addCases_right]]
      simp [Point.midpoint,he]
  simp only [Point.crosses,ho,hm,hmem,mem_univ,true_and,Digraph.Crosses]
  simp
  tauto

/-- One additive numerator for each actual listed boundary half-edge. -/
def boundarySumPlan (p : PointData n m J) : List (Fin (m+m)) → Charged ℕ
  | [] => Charged.free 0
  | e::es => (boundarySumPlan p es).thenDo fun z => Charged.pay 4 (p.splitNum e+z)

/-- The numerical sum is exact on the common scale. -/
-- Sketch: Induct over the visited half-edges and distribute division.
theorem boundarySumPlan_value (p : PointData n m J) (S : ℕ) (es : List (Fin (m+m))) :
    point S (boundarySumPlan p es).value = (es.map (fun e => point S (p.splitNum e))).sum := by
  induction es with
  | nil => simp [boundarySumPlan,point,Charged.free]
  | cons e es ih =>
    simp only [boundarySumPlan,Charged.thenDo_value,Charged.pay_value,List.map_cons,List.sum_cons]
    rw [←ih]
    simp [point,Nat.cast_add,add_div]

/-- Each boundary visit pays constant structural and integer work. -/
-- Sketch: Sum the charged local addition and indexed read.
theorem boundarySumPlan_cost (p : PointData n m J) (es : List (Fin (m+m))) :
    (boundarySumPlan p es).cost = 4*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [boundarySumPlan,ih,Nat.mul_succ]

/-- Materialize integer boundary sums using the existing metered
sparse event construction and one sum per emitted row. -/
def boundariesPlan (p : PointData n m J) : Charged (Vector ℕ L) :=
  (Point.eventsPlan x).thenDo fun es =>
    tabulatePlan (fun k => boundarySumPlan p (Buckets.row es k))

/-- The output boundary weight equals the mathematical weight of
the corresponding represented cut. -/
-- Sketch: Replace the event list by its nodup boundary set, scale
-- the half-edge weights, and use the filtered boundary sum.
theorem boundariesPlan_value (p : PointData I.n I.m I.J) (S : ℕ)
    (cuts : List (Finset (Fin (I.n+I.m)))) (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hi : ∀ v e, e ∈ x.inc v ↔ x.tail e=v ∨ x.head e=v)
    (ht : x.tail=I.G.tail) (hh : x.head=I.G.head)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts[k]) (k : Fin cuts.length) :
    point S (boundariesPlan x p).value[k.val] =
      (splitGraph I.G).boundary (splitWeights I (p.primal S)) cuts[k] := by
  simp only [boundariesPlan,Charged.thenDo_value,Point.eventsPlan_value,
    tabulatePlan_value,Vector.getElem_ofFn,boundarySumPlan_value,PointData.splitNum_value]
  have hnd : (Buckets.row (Point.events x) k).Nodup := by
    rw [Point.row_events,Point.reference]
    exact (List.nodup_finRange _).filter _
  rw [l3a_list_sum_toFinset _ hnd, eventSet cuts x hi ht hh hc,Finset.sum_filter]
  rfl

/-- Total boundary construction and summation is linear in the
existing incidence volume and the public index counts. -/
-- Sketch: Bound the sum of actual event lengths by twice the
-- visited incidence volume, and add the tabulation work.
theorem boundariesPlan_cost (p : PointData n m J) :
    (boundariesPlan x p).cost ≤ n+9*m+13*L+74*Point.volume x+2 := by
  simp only [boundariesPlan,Charged.thenDo_cost,Point.eventsPlan_value,tabulatePlan_cost,
    boundarySumPlan_cost,←Finset.mul_sum]
  have he := Point.eventsPlan_cost x
  have hv := Point.size_events_le x
  change (∑ k, (Buckets.row (Point.events x) k).length) ≤ _ at hv
  omega

end BlockFlow.Impl.Finite.Outer
