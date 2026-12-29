import BlockFlow.Impl.Fair.TraceRouting
import BlockFlow.Impl.Fair.ProviderData

/-!
# Uniform sparse shape for actual packed fair rows

The represented restricted family has per-vertex overlap L+1.
Transposing its row indices counts precisely those memberships.
The extra progress row adds at most one per vertex, and every
boundary/vertex row is duplicate-free.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Gen BlockFlow.Gen.CutCoords BlockFlow.Gen.IncidentPack
open BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.PackedGraph Finset

variable {n m L r : ℕ} {G : Digraph n m}

-- Sketch: The transpose enumerates row positions containing the
-- vertex. Its duplicate-free count equals the semantic overlap count.
theorem members_length_le {rows : RowData n m L} {cuts : List (Finset (Fin n))}
    {hL : cuts.length = L} (h : rows.Rep G cuts hL) (ho : Overlap cuts r) (v : Fin n) :
    (Buckets.row rows.members v).length ≤ r := by
  subst L
  rw [RowData.members,Buckets.row_transpose]
  let xs := (List.finRange cuts.length).filter (fun k => decide (v ∈ Buckets.row rows.vertices k))
  have hn : xs.Nodup := (List.nodup_finRange _).filter _
  have he : xs.toFinset = univ.filter (fun k => v ∈ cuts.get k) := by
    ext i
    have hi := (h.vertices i).1
    simp only [xs,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,
      decide_eq_true_eq,mem_filter,mem_univ]
    rw [← hi,List.mem_toFinset]
    rfl
  change xs.length ≤ r
  rw [← List.toFinset_card_of_nodup hn,he]
  exact ho v

-- Sketch: The extra progress row is the leading row in the
-- same enumeration. Its membership contributes at most one.
theorem extend_members_length_le (rows : RowData n m L)
    (h : ∀ v, (Buckets.row rows.members v).length ≤ r)
    (S : Vector Bool n) (v : Fin n) :
    (Buckets.row (rows.extend G S).members v).length ≤ r+1 := by
  rw [RowData.members,Buckets.row_transpose,List.finRange_succ,List.filter_cons]
  have htail : (((List.finRange L).map Fin.succ).filter
      (fun k => decide (v ∈ Buckets.row (rows.extend G S).vertices k))).length ≤ r := by
    rw [List.filter_map,List.length_map]
    have he : (fun k : Fin L => decide (v ∈ Buckets.row (rows.extend G S).vertices k.succ)) =
        fun k => decide (v ∈ Buckets.row rows.vertices k) := by
      funext k
      simp [RowData.extend,Buckets.row]
    change ((List.finRange L).filter (fun k => decide (v ∈ Buckets.row (rows.extend G S).vertices k.succ))).length ≤ r
    rw [he]
    simpa only [RowData.members,Buckets.row_transpose] using h v
  split
  · simp only [List.length_cons]; omega
  · omega

-- Sketch: Both row lists remain duplicate-free after extending.
-- Apply the dimension bounds and the inverse-membership count.
theorem extend_shape {rows : RowData n m L} {cuts : List (Finset (Fin n))}
    {hL : cuts.length = L} (h : rows.Rep G cuts hL) (ho : Overlap cuts r)
    (S : Vector Bool n) (b : ℕ) (hn : n ≤ 2^b) (hm : m ≤ 2^b) :
    Shape (rows.extend G S) b (r+1) := by
  have hf := extend_wellFormed G h.wellFormed S
  refine ⟨fun i => (hf.nodup i).length_le_card.trans (by simpa using hn),
    fun i => (hf.edge_nodup i).length_le_card.trans (by simpa using hm), ?_⟩
  exact extend_members_length_le rows (members_length_le h ho) S

variable {a k l : ℕ} {V : Type} {A : Finset (Fin n)}
variable {p : IncidentPack G A k l} {d : Data V n m a k l} {P : Fin n → ℕ}
variable {c : Fin m → V} {cuts : List (Finset (Fin n))}

-- Sketch: Packed restriction has overlap L+1, and the one
-- appended progress row enlarges it to L+2.
theorem packed_shape (h : Rep p d P c cuts L) (b : ℕ)
    (hn : k+3 ≤ 2^b) (hm : l+(k+(k+k)) ≤ 2^b) (S : Vector Bool (k+3)) :
    Shape ((packedRowData d).extend (storedGraph (packedAuxPlan d).value) S) b (L+2) :=
  extend_shape (packedRowData_rep h) h.family.overlap S b hn hm

end BlockFlow.Impl.Fair.Trace
