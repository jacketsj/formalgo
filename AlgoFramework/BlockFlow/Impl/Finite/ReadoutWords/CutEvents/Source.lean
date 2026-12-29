import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Correct
import BlockFlow.Impl.Finite.OuterBoundary
import Engine.Library.NaturalIncidenceEndpointCorrect

/-! Link the packed crossing-event machine's exact rows to the
source sparse outer update and rational builder. The split
endpoints are the actual retained graph endpoints and midpoint.
An independently compiled two-endpoint incidence table supplies
the physical split adjacency rows. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library BlockFlow.Impl

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- The original member rows are preserved in their supplied
order, including any repeated vertex entries. -/
def sourceMembers : List (List ℕ) :=
  List.ofFn fun k : Fin L => (x.cuts k).map Fin.val

-- Sketch: Each listed member is the natural index of a finite split vertex.
theorem sourceMembers_bound : ∀ r∈sourceMembers x,∀ u∈r,u < n+m := by
  intro r hr u hu
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact v.isLt

/-- A split original endpoint and midpoint are distinct, even
when the original graph contains a loop. -/
-- Sketch: Original indices lie below n and midpoint indices above.
theorem endpoints_ne (e : Fin (m+m)) :
    Point.original x e≠Point.midpoint e := by
  have ha : (Point.original x e).val < n := by
    unfold Point.original
    split
    · rename_i he
      exact (x.tail ⟨e.val,he⟩).isLt
    · rename_i he
      exact (x.head ⟨e.val-m,by omega⟩).isLt
  have hb : n ≤ (Point.midpoint (n:=n) e).val := by
    unfold Point.midpoint
    simp
  intro he
  have hh := congrArg Fin.val he
  omega

/-- The physical split-incidence backend yields exactly the
canonical ordered incidence rows for these split endpoints. -/
-- Sketch: Use the independently compiled two-endpoint incidence
-- construction at the distinct actual split endpoints.
theorem splitIncidence_exact :
    NaturalIncidence.Endpoint.output
      (NaturalIncidence.Endpoint.finiteInput (Point.original x) (Point.midpoint (n:=n))) =
      Segments.encode (incidenceRows (Point.original x) (Point.midpoint (n:=n))) :=
  NaturalIncidence.Endpoint.output_finite _ _ (endpoints_ne x)

/-- A packed source cut row has exactly the same finite
membership as the list used by the source sparse point builder. -/
-- Sketch: Reading the original row and mapping its finite
-- indices preserves membership by Fin.val injectivity.
theorem sourceMembers_mem (k : Fin L) (u : Fin (n+m)) :
    u.val∈(sourceMembers x)[k.val]'(by simp [sourceMembers]) ↔ u∈x.cuts k := by
  simp [sourceMembers,List.mem_map,Fin.val_inj]

/-- Reference sorted crossing rows coincide with the actual
source event rows whenever the retained incidence input lists
cover exactly the original graph incidences. This premise is
structural and independent of any numerical cut guarantee. -/
-- Sketch: Both are the finite sorted enumeration filtered
-- by the same endpoint bits; valid original incidence lists
-- cannot omit a crossing candidate.
theorem crossingRows_source
    (hi : ∀ v e, e∈x.inc v ↔ x.tail e=v ∨ x.head e=v) :
    crossingRows (Point.original x) (Point.midpoint (n:=n)) (sourceMembers x) =
      List.ofFn (fun k : Fin L => (Buckets.row (Point.events x) k).map Fin.val) := by
  have hL : (sourceMembers x).length=L := by simp [sourceMembers]
  unfold crossingRows
  apply List.ext_getElem
  · simp [hL]
  · intro i hi' hj
    have hi'' : i<L := by simpa using hj
    let k : Fin L := ⟨i,hi''⟩
    simp only [List.getElem_ofFn]
    rw [Point.row_events,Point.reference]
    congr 1
    apply List.filter_congr
    intro e he
    have hmem (u : Fin (n+m)) : u.val∈(sourceMembers x)[i]'(by rw [hL]; exact hi'') ↔ u∈x.cuts k :=
      sourceMembers_mem x k u
    have hc : crosses (Point.original x) (Point.midpoint (n:=n)) (sourceMembers x)
        ⟨i,by rw [hL]; exact hi''⟩ e =
        Point.crosses x (fun u => decide (u∈x.cuts k)) e := by
      unfold crosses Point.crosses
      simp only [hmem]
    rw [hc]
    change Point.crosses x (fun u => decide (u∈x.cuts k)) e =
      (Point.crosses x (fun u => decide (u∈x.cuts k)) e &&
        decide (e∈(x.cuts k).flatMap (Point.incident x)))
    apply Bool.eq_iff_iff.mpr
    have href := mem_reference x hi k e
    simp only [Point.reference,List.mem_filter,List.mem_finRange,true_and] at href
    exact href.symm

/-- Exact complete primitive input of the physical event stage. -/
def sourceInput : Input :=
  ((n,m,L),Segments.encode (sourceMembers x),
    NaturalIncidence.Endpoint.output
      (NaturalIncidence.Endpoint.finiteInput (Point.original x) (Point.midpoint (n:=n))))

/-- The same physical input with its representation erased. -/
-- Sketch: Substitute the exact independently compiled incidence
-- table and original row count.
theorem sourceInput_rep :
    sourceInput x=pack n m (sourceMembers x)
      (incidenceRows (Point.original x) (Point.midpoint (n:=n))) := by
  unfold sourceInput pack
  rw [splitIncidence_exact x]
  simp [sourceMembers]

/-- The exact physical crossing-event table used by the source
builder, including stable ascending half-edge order. -/
-- Sketch: Apply the sparse run-count theorem at the represented
-- source input, then identify the same source event rows.
theorem source_output (hi : ∀ v e, e∈x.inc v ↔ x.tail e=v ∨ x.head e=v) :
    output (sourceInput x)=
      Segments.encode (List.ofFn (fun k : Fin L => (Buckets.row (Point.events x) k).map Fin.val)) := by
  rw [sourceInput_rep,output_pack _ _ _ (sourceMembers_bound x) (endpoints_ne x),crossingRows_source x hi]

end BlockFlow.Impl.Finite.Outer.CutEventsWords
