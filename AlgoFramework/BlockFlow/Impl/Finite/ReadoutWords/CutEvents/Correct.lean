import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Count
import Engine.Library.FlatRuns.CSRSorted
import Engine.Library.FlatRuns.SingleCorrect

/-! Correctness of the actual physical crossing-event table.
Distinct endpoints ensure that exactly one of their cut membership
bits is equivalent to a singleton-frequency labeled half-edge.
The sorted physical encoding therefore matches the canonical
ordered crossing rows used by the source IPM builder. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library.FlatRuns

variable {n m : ℕ} (left right : Fin (m+m) → Fin (n+m))
variable (rs : List (List ℕ)) (hr : ∀ r∈rs,∀ u∈r,u < n+m)

/-- Exact cut crossing predicate in the represented original rows. -/
def crosses (k : Fin rs.length) (e : Fin (m+m)) : Bool :=
  decide ((left e).val∈rs[k.val]) != decide ((right e).val∈rs[k.val])

/-- Canonical ordered crossing rows of the represented split
graph and actual cut membership lists. -/
def crossingRows : List (List ℕ) :=
  List.ofFn fun k : Fin rs.length =>
    ((List.finRange (m+m)).filter (crosses left right rs k)).map Fin.val

/-- Each reference crossing row is in increasing order and
uses only valid half-edge indices. -/
-- Sketch: Filter an increasing enumeration of finite indices.
theorem crossingRows_bound : ∀ r∈crossingRows left right rs,
    r.Pairwise (· < ·) ∧ ∀ e∈r,e < m+m := by
  intro r hr
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
  refine ⟨?_,fun e he => ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).filter _
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact j.isLt

/-- Read one canonical crossing row at a valid edge. -/
-- Sketch: The filtered input contains every half-edge once.
theorem crossingRow_mem (k : Fin rs.length) (e : Fin (m+m)) :
    e.val∈(crossingRows left right rs)[k.val]'(by simp [crossingRows]) ↔
      crosses left right rs k e=true := by
  simp [crossingRows,List.mem_map,List.mem_filter,Fin.val_inj]

include hr in
/-- Every actual emitted candidate key decodes to a valid cut
and half-edge index. -/
-- Sketch: It belongs to one queried member's represented
-- incidence row, so both key coordinates are in range.
theorem candidate_repr (z : ℕ)
    (hz : z∈candidateKeys (pack n m rs (incidenceRows left right))) :
    ∃ k : Fin rs.length, ∃ e : Fin (m+m), z=k.val*(m+m+1)+e.val := by
  rw [candidateKeys_pack left right rs hr] at hz
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,he,hz'⟩ := List.mem_map.mp hz
  obtain ⟨k,hk,hm⟩ := (eventQueries_pack n m rs (incidenceRows left right) hr).2 q |>.mp hq
  have hu := hr _ (List.getElem_mem k.isLt) q.2 hm
  have hl : q.2<(incidenceRows left right).length := by simpa [incidenceRows] using hu
  rw [List.getElem?_eq_getElem hl,Option.getD_some] at he
  have hE := incidenceRows_bound left right _ (List.getElem_mem hl) e he
  exact ⟨k,⟨e,hE⟩,by rw [←hk]; exact hz'.symm⟩

include hr in
/-- An actual encoded key occurs exactly once precisely when
its half-edge crosses the indicated cut. -/
-- Sketch: The occurrence count is the sum of two Booleans,
-- and one of them is true precisely at a crossing.
theorem count_one_iff (k : Fin rs.length) (e : Fin (m+m)) (hdis : left e≠right e) :
    (candidateKeys (pack n m rs (incidenceRows left right))).count (k.val*(m+m+1)+e.val)=1 ↔
      crosses left right rs k e=true := by
  rw [candidate_count left right rs hr k e hdis]
  unfold crosses
  by_cases hl : (left e).val∈rs[k.val] <;> by_cases hright : (right e).val∈rs[k.val] <;>
    simp [hl,hright]

set_option maxHeartbeats 2000000 in
include hr in
/-- The actual sorted crossing keys enumerate exactly those
candidate labels with frequency one. -/
-- Sketch: Sparse run compression returns every distinct
-- candidate with its exact count. Compact its singleton runs.
theorem crossingKey_spec :
    let x := pack n m rs (incidenceRows left right)
    (crossingKeys x).Pairwise (· < ·) ∧
      ∀ z,z∈crossingKeys x ↔ (candidateKeys x).count z=1 := by
  intro x
  have hb : ∀ z∈(candidateRunInput x).2,z≤(candidateRunInput x).1 := by
    change ∀ z∈candidateKeys x,z≤rs.length*(m+m+1)
    exact candidateKeys_bound left right rs hr
  exact singleton_spec (candidateRunInput x) hb

include hr in
/-- The exact sorted physical crossing-key list equals the
canonical labeled encoding of the reference crossing rows. -/
-- Sketch: Both lists are strictly sorted and have identical
-- members, by the actual multiplicity-one test.
theorem crossingKeys_pack (hdis : ∀ e,left e≠right e) :
    crossingKeys (pack n m rs (incidenceRows left right))=
      CSR.encodeRows (m+m+1) 0 (crossingRows left right rs) := by
  let x := pack n m rs (incidenceRows left right)
  let ys := crossingRows left right rs
  have hc := crossingKey_spec left right rs hr
  have hS := CSR.encodeRows_sorted (m+m+1) 0 ys (by omega) (fun r hr' =>
    ⟨(crossingRows_bound left right rs r hr').1,
      fun e he => Nat.lt_succ_of_lt ((crossingRows_bound left right rs r hr').2 e he)⟩)
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => by omega) hc.1 hS
  apply (List.perm_ext_iff_of_nodup hc.1.nodup hS.nodup).mpr
  intro z
  constructor
  · intro hz
    have hcount := (hc.2 z).mp hz
    have hm : z∈candidateKeys x := List.count_pos_iff.mp (by rw [hcount]; decide)
    obtain ⟨k,e,rfl⟩ := candidate_repr left right rs hr z hm
    have he := (count_one_iff left right rs hr k e (hdis e)).mp hcount
    rw [CSR.mem_encodeRows]
    let k' : Fin ys.length := ⟨k.val,by simp [ys,crossingRows]⟩
    exact ⟨k',e.val,(crossingRow_mem left right rs k e).mpr he,by simp [k']⟩
  · intro hz
    obtain ⟨i,j,hj,hz⟩ := (CSR.mem_encodeRows (m+m+1) 0 ys z).mp hz
    have hk : i.val<rs.length := by simpa [ys,crossingRows] using i.isLt
    let k : Fin rs.length := ⟨i.val,hk⟩
    have hE := (crossingRows_bound left right rs _ (List.getElem_mem i.isLt)).2 j hj
    let e : Fin (m+m) := ⟨j,hE⟩
    have he : crosses left right rs k e=true := (crossingRow_mem left right rs k e).mp hj
    apply (hc.2 z).mpr
    rw [hz,Nat.zero_add]
    exact (count_one_iff left right rs hr k e (hdis e)).mpr he

include hr in
/-- The actual sparse physical event output is precisely the
ordered represented crossing-row offset/payload table. -/
-- Sketch: Transfer the exact sorted key encoding through the
-- checked histogram and prefix-offset packing region.
theorem output_pack (hdis : ∀ e,left e≠right e) :
    output (pack n m rs (incidenceRows left right))=
      Segments.encode (crossingRows left right rs) := by
  unfold output crossingInput
  rw [crossingKeys_pack left right rs hr hdis]
  change CSR.output (m+m+1,rs.length,CSR.encodeRows (m+m+1) 0 (crossingRows left right rs))=_
  have hl : (crossingRows left right rs).length=rs.length := by simp [crossingRows]
  rw [←hl]
  exact CSR.output_encodeRows _ _ (by omega) (fun r hr' j hj =>
    Nat.lt_succ_of_lt ((crossingRows_bound left right rs r hr').2 j hj))

end BlockFlow.Impl.Finite.Outer.CutEventsWords
