import Engine.Library.NaturalIncidence
import Mathlib.Data.List.Sort

/-! The physical sorted composite keys are precisely the
canonical labeled encoding of the indexed fibers. The CSR
backend therefore returns the original fiber rows in increasing
source-position order, preserving all occurrences. -/

namespace Engine.Library.NaturalIncidence

open Engine Engine.Library

def row (x : Input) (v : Nat) : List Nat :=
  (List.range (len x)).filter (fun i => label x i = v)

def rows (x : Input) : List (List Nat) := (List.range x.1).map (row x)

/-- A source whose primitive destination keys are in range. -/
def Valid (x : Input) : Prop := ∀ i < len x, label x i < x.1

-- Sketch: Every composite key uses a label below the row count
-- and a source position below its positive radix.
theorem key_le (x : Input) (h : Valid x) (i : Nat) (hi : i < len x) :
    key x i ≤ bound x := by
  have hm := Nat.mul_le_mul_right (radix x) (Nat.le_of_lt (h i hi))
  unfold key bound
  omega

theorem key_injective (x : Input) {i j : Nat} (hi : i < len x) (hj : j < len x)
    (h : key x i = key x j) : i = j := by
  have hB : 0 < radix x := by unfold radix; omega
  have hi' : i < radix x := by unfold radix; omega
  have hj' : j < radix x := by unfold radix; omega
  have h₁ := (FlatRuns.CSR.key_decode (radix x) (label x i) i hB hi').2
  have h₂ := (FlatRuns.CSR.key_decode (radix x) (label x j) j hB hj').2
  unfold key at h
  rw [h] at h₁
  exact h₁.symm.trans h₂

-- Sketch: Within a row, payloads are strictly increasing.
-- Across rows, the positive radix makes every earlier labeled
-- cell smaller than every later labeled cell.
private theorem encoded_sorted (B s : Nat) (rs : List (List Nat)) (hB : 0 < B)
    (h : ∀ r ∈ rs, r.Pairwise (· < ·) ∧ ∀ i ∈ r, i < B) :
    (FlatRuns.CSR.encodeRows B s rs).Pairwise (· < ·) := by
  induction rs generalizing s with
  | nil => simp [FlatRuns.CSR.encodeRows]
  | cons r rs ih =>
    rw [FlatRuns.CSR.encodeRows,List.pairwise_append]
    refine ⟨?_,ih (s+1) (fun r hr => h r (List.mem_cons_of_mem _ hr)),?_⟩
    · rw [List.pairwise_map]
      exact (h r (by simp)).1.imp (fun {_ _} ha => Nat.add_lt_add_left ha _)
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,k,hk,rfl⟩ := (FlatRuns.CSR.mem_encodeRows B (s+1) rs b).mp hb
      have hiB := (h r (by simp)).2 i hi
      have hleft : s*B+i < (s+1)*B := by rw [Nat.add_mul,Nat.one_mul]; omega
      have hright : (s+1)*B ≤ (s+1+j.val)*B := Nat.mul_le_mul_right _ (by omega)
      omega

-- Sketch: Filtering preserves the strict input-index order
-- and every retained source position is below the radix.
theorem rows_valid (x : Input) :
    ∀ r ∈ rows x, r.Pairwise (· < ·) ∧ ∀ i ∈ r, i < radix x := by
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  refine ⟨List.pairwise_lt_range.filter _,?_⟩
  intro i hi
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  unfold radix
  omega

private theorem rows_get (x : Input) {i : Nat} (hi : i < (rows x).length) :
    (rows x)[i] = row x i := by
  simp [rows]

-- Sketch: A labeled fiber cell is just the corresponding
-- source key. Conversely, the bounded primitive label
-- identifies the row of every original source index.
theorem mem_encoded (x : Input) (h : Valid x) (a : Nat) :
    a ∈ FlatRuns.CSR.encodeRows (radix x) 0 (rows x) ↔
      ∃ i < len x, a = key x i := by
  rw [FlatRuns.CSR.mem_encodeRows]
  constructor
  · rintro ⟨v,i,hi,he⟩
    rw [rows_get x v.isLt] at hi
    obtain ⟨hm,hlabel⟩ := List.mem_filter.mp hi
    refine ⟨i,List.mem_range.mp hm,?_⟩
    have hlabel' : label x i = v.val := of_decide_eq_true hlabel
    simpa [key,hlabel'] using he
  · rintro ⟨i,hi,rfl⟩
    have hl : label x i < (rows x).length := by simpa [rows] using h i hi
    refine ⟨⟨label x i,hl⟩,i,?_,by simp [key]⟩
    rw [rows_get x hl]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp⟩

-- Sketch: The radix output and canonical encoded rows are
-- strictly increasing and have the same finite key image.
-- They must agree position for position.
theorem sortedKeys_eq (x : Input) (h : Valid x) :
    sortedKeys x = FlatRuns.CSR.encodeRows (radix x) 0 (rows x) := by
  have hp := Radix.order_perm len bound key x
  have hsort := Radix.order_sorted len bound key x (key_le x h)
  have hn : (Radix.order len bound key x).Nodup := hp.nodup_iff.mpr List.nodup_range
  have hnodup : (sortedKeys x).Nodup := by
    unfold sortedKeys
    apply hn.map_on
    intro i hi j hj he
    exact key_injective x (List.mem_range.mp (hp.mem_iff.mp hi))
      (List.mem_range.mp (hp.mem_iff.mp hj)) he
  have hsorted : (sortedKeys x).Pairwise (· ≤ ·) := by
    unfold sortedKeys
    rw [List.pairwise_map]
    exact hsort.imp (fun h => h.elim Nat.le_of_lt (fun he => he.1.le))
  have hc := encoded_sorted (radix x) 0 (rows x) (by unfold radix; omega) (rows_valid x)
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega) hsorted (hc.imp Nat.le_of_lt)
  apply (List.perm_ext_iff_of_nodup hnodup hc.nodup).mpr
  intro a
  rw [mem_encoded x h]
  unfold sortedKeys
  simp only [List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,List.mem_range.mp (hp.mem_iff.mp hi),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hp.mem_iff.mpr (List.mem_range.mpr hi),rfl⟩

-- Sketch: The shared CSR decoder receives exactly the canonical
-- sorted labeled rows, with every payload position below its radix.
theorem output_eq (x : Input) (h : Valid x) :
    output x = Segments.encode (rows x) := by
  unfold output csrInput
  rw [sortedKeys_eq x h]
  have hlen : (rows x).length = x.1 := by simp [rows]
  rw [← hlen]
  exact FlatRuns.CSR.output_encodeRows (radix x) (rows x)
    (by unfold radix; omega) (fun r hr i hi => (rows_valid x r hr).2 i hi)

end Engine.Library.NaturalIncidence
