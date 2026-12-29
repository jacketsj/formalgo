import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalResidual
import Engine.SegmentPackingBounds

/-! # Packed primal rows from compact coefficients
Existing length-prefix scan builds one descriptor per primal
coordinate while retaining the original flat payload. The source
representation uses only original supported matrix entries in each
row; mathematical zero entries are omitted from the canonical input. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem Finset

abbrev PrimalRowInput := List Nat × List Storage.Entry

/-- Read the original row start and length from its prefix ends. -/
def PrimalTable.descriptor (ends : List Nat) (c : Nat) : Nat × Nat :=
  (Segments.start (A:=Storage.Entry) (ends,[]) c,Segments.size (A:=Storage.Entry) (ends,[]) c)

/-- Physical construction from the already compact words. -/
def PrimalTable.pack (x : PrimalRowInput) : PrimalTable :=
  let y := Segments.pack x
  (Coordinates.tabulate y.1.length (PrimalTable.descriptor y.1),y.2)

def PrimalTable.packPlan : Algorithm PrimalTable.pack :=
  (Segments.packPlan Storage.Entry).thenDo
    ((Algorithm.tabulate List.length PrimalTable.descriptor
      (Algorithm.act (fun x : List Nat × Nat => PrimalTable.descriptor x.1 x.2))).first
        (List Storage.Entry))

-- Sketch: the existing prefix scan and fixed-width header fill
-- visit each row once. The shared payload is retained unchanged.
theorem PrimalTable.pack_cost (x : PrimalRowInput) :
    PrimalTable.packPlan.cost x=8*x.1.length+8 := by
  change (Segments.packPlan Storage.Entry).cost x+
    (((List.range (Segments.pack x).1.length).map (fun _ => (1+5:Nat))).sum+
      (Segments.pack x).1.length+5)=_
  rw [Segments.packPlan_cost, List.map_const',List.sum_replicate,List.length_range,
    nsmul_eq_mul,Nat.cast_id]
  simp only [Segments.pack,Segments.prefixEnds_length]
  omega

/-- Canonical constructor from supplied compact lists of entries. -/
def PrimalTable.ofRows (rows : List (List Storage.Entry)) : PrimalTable :=
  PrimalTable.pack (Segments.countEncode rows)

theorem PrimalTable.ofRows_size (rows : List (List Storage.Entry)) :
    (PrimalTable.ofRows rows).1.length=rows.length ∧
    (PrimalTable.ofRows rows).2=rows.flatten := by
  simp [PrimalTable.ofRows,PrimalTable.pack,Segments.encode]

-- Sketch: on a genuine compact payload the length-prefix starts
-- and exact row lengths fit in the retained array. No clamping occurs.
theorem PrimalTable.ofRows_row (rows : List (List Storage.Entry))
    {c : ℕ} (hc : c<rows.length) :
    (PrimalTable.ofRows rows).row c=(Segments.start (Segments.encode rows) c,rows[c].length) := by
  have hfit := Segments.stop_le_payload hc
  rw [Segments.stop_eq_start_add hc] at hfit
  have he : c<(Segments.encode rows).1.length := by simpa using hc
  unfold PrimalTable.ofRows PrimalTable.pack PrimalTable.row
  rw [Segments.pack_countEncode]
  dsimp only
  simp only [Storage.read]
  rw [Coordinates.read_tabulate _ he]
  unfold PrimalTable.descriptor
  change (Segments.start (Segments.encode rows) c,min (Segments.size (Segments.encode rows) c)
    ((Segments.encode rows).2.length-Segments.start (Segments.encode rows) c))=_
  rw [Segments.size_encode hc,min_eq_left (by omega)]

-- Sketch: each indexed cell of the row is the original compact
-- record, by the existing segmented-read lemma. Empty rows use
-- the same proof because their length is zero.
theorem PrimalTable.ofRows_entries (rows : List (List Storage.Entry))
    {c : ℕ} (hc : c<rows.length) :
    (PrimalTable.ofRows rows).entries c=rows[c] := by
  unfold PrimalTable.entries
  rw [PrimalTable.ofRows_row rows hc]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map,List.getElem_range]
    rw [(PrimalTable.ofRows_size rows).2]
    have h := Segments.get_encode hc h2
    rw [Segments.get,Segments.size_encode hc,if_pos h2] at h
    exact h

variable (S : SaddleSystem) (n : ℕ)

/-- Reference compact rows from an externally supplied sparse list
of original matrix keys per primal coordinate. -/
noncomputable def PrimalTable.ofKeys (keys : Fin S.N → List (Fin S.p)) : PrimalTable :=
  PrimalTable.ofRows (List.ofFn fun c =>
    (keys c).map fun j => (j.val,truncateReal n (S.M c j)))

theorem PrimalTable.ofKeys_rep (keys : Fin S.N → List (Fin S.p))
    (hnd : ∀ c, (keys c).Nodup)
    (hcover : ∀ c j, j∉keys c → S.M c j=0) :
    (PrimalTable.ofKeys S n keys).Rep S n := by
  let rows := List.ofFn fun c : Fin S.N =>
    (keys c).map fun j => (j.val,truncateReal n (S.M c j))
  have hl : rows.length=S.N := List.length_ofFn
  refine ⟨(PrimalTable.ofRows_size rows).1.trans hl,?_⟩
  intro c
  refine ⟨keys c,hnd c,hcover c,?_⟩
  change (PrimalTable.ofRows rows).entries c.val=_
  rw [PrimalTable.ofRows_entries rows (hl.symm ▸ c.isLt)]
  simp [rows]

theorem PrimalTable.ofKeys_count (keys : Fin S.N → List (Fin S.p)) :
    (PrimalTable.ofKeys S n keys).2.length=∑ c,(keys c).length := by
  unfold PrimalTable.ofKeys
  rw [(PrimalTable.ofRows_size _).2]
  simp [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]

/-- Mathematical row order of the original nonzero coefficients.
This is a specification of the supplied compact keys, rather than
a dense runtime search over the matrix. -/
noncomputable def PrimalTable.rowKeys (c : Fin S.N) : List (Fin S.p) :=
  (List.finRange S.p).filter fun j=>decide (S.M c j≠0)

theorem PrimalTable.rowKeys_nodup (c : Fin S.N) : (PrimalTable.rowKeys S c).Nodup :=
  (List.nodup_finRange S.p).filter _

theorem PrimalTable.rowKeys_mem (c : Fin S.N) (j : Fin S.p) :
    j∈PrimalTable.rowKeys S c ↔ S.M c j≠0 := by
  simp [PrimalTable.rowKeys]

theorem PrimalTable.rowKeys_count (c : Fin S.N) :
    (PrimalTable.rowKeys S c).length=(univ.filter fun j => S.M c j≠0).card := by
  have he : (PrimalTable.rowKeys S c).toFinset=univ.filter fun j => S.M c j≠0 := by
    ext j
    simp [PrimalTable.rowKeys_mem]
  rw [← he,List.toFinset_card_of_nodup (PrimalTable.rowKeys_nodup S c)]

/-- The canonical static primal residual matrix has no original-zero
entries, even when some supported coefficients truncate to zero. -/
noncomputable def PrimalTable.canonical : PrimalTable :=
  PrimalTable.ofKeys S n (PrimalTable.rowKeys S)

theorem PrimalTable.canonical_rep : (PrimalTable.canonical S n).Rep S n := by
  apply PrimalTable.ofKeys_rep S n _ (PrimalTable.rowKeys_nodup S)
  intro c j h
  exact not_not.mp (fun hz => h ((PrimalTable.rowKeys_mem S c j).mpr hz))

theorem PrimalTable.canonical_count :
    (PrimalTable.canonical S n).2.length=∑ c,(univ.filter fun j => S.M c j≠0).card := by
  rw [PrimalTable.canonical,PrimalTable.ofKeys_count]
  exact sum_congr rfl fun c _ => PrimalTable.rowKeys_count S c

-- Sketch: expand both cardinalities as sums of one over the supported
-- pairs. The finite product sum is precisely the row-wise count.
theorem PrimalTable.canonical_nnz :
    (PrimalTable.canonical S n).2.length=
      (univ.filter fun cj : Fin S.N × Fin S.p => S.M cj.1 cj.2≠0).card := by
  rw [PrimalTable.canonical_count]
  simp only [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]

end BlockFlow.Ipm.Nonlinear.Words.Runtime
