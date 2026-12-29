import Engine.Wide.BankPlan

/-! # Represented bank writes and reads

The source list specification agrees with the verified indexed
regions in BankPlan. Representation only constrains the low L bits
of each logical word. Empty widths and empty banks are included.
-/
namespace Engine.Wide.Bank

open Engine MachineKit.Control

private theorem slot_bound {L N i : Nat} (hi : i < N) : i*L+L ≤ N*L := by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right L (Nat.succ_le_of_lt hi)

-- Sketch: The indexed gather reads precisely the finite slice.
theorem read_eq_slice {L i : Nat} {xs : List Nat} (h : i*L+L ≤ xs.length) :
    (read (L,i,xs)).1=(xs.drop (i*L)).take L := by
  apply List.ext_getElem
  · simp only [read,Coordinates.length_tabulate,List.length_take,List.length_drop]
    omega
  · intro j hj hk
    have hj' : j < L := by simpa [read] using hj
    have hxj : i*L+j < xs.length := by omega
    change ((List.range L).map (readCell (L,i,xs)))[j]=((xs.drop (i*L)).take L)[j]
    rw [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
    simp [readCell,Coordinates.read,List.getElem?_eq_getElem hxj]

theorem read_rep {L N : Nat} {f : Nat → Nat} {xs : List Nat}
    (h : Rep L N f xs) (i : Nat) (hi : i < N) :
    read (L,i,xs)=(Bits.encode L (f i),xs) := by
  apply Prod.ext
  · exact (read_eq_slice ((slot_bound (L := L) hi).trans_eq h.1.symm)).trans (h.2 i hi)
  · rfl

private def writePrefix (base : Nat) (word xs : List Nat) (k : Nat) :=
  (List.range k).foldl (writeCell (base,word)) xs

@[simp] private theorem writePrefix_length (base : Nat) (word xs : List Nat) (k : Nat) :
    (writePrefix base word xs k).length=xs.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold writePrefix at *
    rw [List.range_succ,List.foldl_append]
    simpa [writeCell] using ih

private theorem read_set {xs : List Nat} {i j a : Nat} (hi : i < xs.length) :
    Coordinates.read (xs.set i a) j=if j=i then a else Coordinates.read xs j := by
  by_cases h : j=i
  · subst j
    simp [Coordinates.read,List.getElem?_set_self hi]
  · simp [Coordinates.read,h,List.getElem?_set_ne (Ne.symm h)]

-- Sketch: Each iteration changes precisely one new in-range cell.
-- The earlier prefix and every coordinate outside it retain their
-- already established values.
private theorem prefix_cell (base : Nat) (word xs : List Nat) (k j : Nat)
    (h : base+k ≤ xs.length) :
    Coordinates.read (writePrefix base word xs k) j=
      if base ≤ j ∧ j < base+k then Coordinates.read word (j-base) else Coordinates.read xs j := by
  induction k with
  | zero => simp [writePrefix]
  | succ k ih =>
    let ys := writePrefix base word xs k
    have h' : base+k ≤ xs.length := by omega
    have hs : base+k < ys.length := by simp [ys]; omega
    have he : writePrefix base word xs (k+1)=writeCell (base,word) ys k := by
      unfold writePrefix ys
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rfl
    rw [he]
    change Coordinates.read (ys.set (base+k) (Coordinates.read word k)) j=_
    rw [read_set hs]
    by_cases ht : j=base+k
    · subst j
      rw [if_pos rfl,if_pos (by omega : base ≤ base+k ∧ base+k < base+(k+1))]
      simp
    · rw [if_neg ht]
      change Coordinates.read (writePrefix base word xs k) j=_
      rw [ih h']
      have hn : (base ≤ j ∧ j < base+k) ↔ (base ≤ j ∧ j < base+(k+1)) := by omega
      simp only [hn]

theorem write_length (x : WriteInput) : (write x).length=x.2.2.2.length :=
  writePrefix_length _ _ _ _

/-- All cells in one selected word are replaced; every other cell
retains its original value. This lemma concerns the exact compiled
fold and assumes that the selected word is within the bank. -/
theorem write_cell {L i : Nat} {word xs : List Nat} (h : i*L+L ≤ xs.length) (j : Nat) :
    Coordinates.read (write (L,i,word,xs)) j=
      if i*L ≤ j ∧ j < i*L+L then Coordinates.read word (j-i*L) else Coordinates.read xs j :=
  prefix_cell (i*L) word xs L j h

private theorem distinct_slot {L i j t : Nat} (h : j≠i) (ht : t < L) :
    ¬(i*L ≤ j*L+t ∧ j*L+t < i*L+L) := by
  rcases Nat.lt_or_gt_of_ne h with hj | hj
  · have h₀ := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h₀
    omega
  · have h₀ := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at h₀
    omega

-- Sketch: Pointwise equality of every finite cell identifies the
-- updated slice. Distinct logical addresses have disjoint slices.
theorem write_rep {L N : Nat} {f : Nat → Nat} {xs : List Nat}
    (h : Rep L N f xs) {i : Nat} (hi : i < N) (v : Nat) :
    Rep L N (Function.update f i v) (write (L,i,Bits.encode L v,xs)) := by
  let word := Bits.encode L v
  let ys := write (L,i,word,xs)
  have hy : ys.length=N*L := (write_length _).trans h.1
  have hb : i*L+L ≤ xs.length := (slot_bound hi).trans_eq h.1.symm
  refine ⟨hy,?_⟩
  intro j hj
  have hjb : j*L+L ≤ ys.length := (slot_bound hj).trans_eq hy.symm
  change (ys.drop (j*L)).take L=Bits.encode L (Function.update f i v j)
  rw [← read_eq_slice hjb]
  apply Coordinates.ext (n := L) (by simp [read]) (Bits.length_encode _ _)
  funext t
  change Coordinates.read (Coordinates.tabulate L (readCell (L,j,ys))) t.val=_
  rw [Coordinates.read_tabulate _ t.isLt]
  change Coordinates.read (write (L,i,word,xs)) (j*L+t.val)=
    Coordinates.read (Bits.encode L (Function.update f i v j)) t.val
  rw [write_cell hb]
  by_cases ht : j=i
  · subst j
    rw [Function.update_self,if_pos (by omega : i*L ≤ i*L+t.val ∧ i*L+t.val < i*L+L)]
    simp [word]
  · rw [Function.update_of_ne ht,if_neg (distinct_slot ht t.isLt)]
    have he := congrArg (fun z : ReadOutput => Coordinates.read z.1 t.val) (read_rep h j hj)
    change Coordinates.read (Coordinates.tabulate L (readCell (L,j,xs))) t.val=_
      at he
    rw [Coordinates.read_tabulate _ t.isLt] at he
    exact he

-- Sketch: Every stored cell is either an original value or a
-- value fetched from the new word, with zero for a missing cell.
-- This invariant also holds for out-of-range logical addresses.
theorem write_safe (x : WriteInput) (M : Nat)
    (hword : ∀ v∈x.2.2.1,v < M) (hxs : ∀ v∈x.2.2.2,v < M) (hM : 0 < M) :
    (write x).length=x.2.2.2.length ∧ ∀ v∈write x,v < M := by
  refine ⟨write_length x,?_⟩
  have hcell (j : Nat) : Coordinates.read x.2.2.1 j < M := by
    unfold Coordinates.read
    by_cases hj : j < x.2.2.1.length
    · rw [List.getElem?_eq_getElem hj]
      exact hword _ (List.getElem_mem hj)
    · rw [List.getElem?_eq_none (by omega : x.2.2.1.length ≤ j)]
      exact hM
  have hp (k : Nat) : ∀ v∈writePrefix (x.2.1*x.1) x.2.2.1 x.2.2.2 k,v < M := by
    induction k with
    | zero => exact hxs
    | succ k ih =>
      intro v hv
      change v∈(List.range (k+1)).foldl (writeCell (x.2.1*x.1,x.2.2.1)) x.2.2.2 at hv
      rw [List.range_succ,List.foldl_append] at hv
      change v∈(writePrefix (x.2.1*x.1) x.2.2.1 x.2.2.2 k).set (x.2.1*x.1+k)
        (Coordinates.read x.2.2.1 k) at hv
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hv
      rw [List.getElem_set] at he
      split at he
      · rw [← he]
        exact hcell k
      · exact ih _ (he ▸ List.getElem_mem _)
  exact hp x.1

-- Sketch: Zero has every low digit zero, independent of width.
theorem encode_zero (L : Nat) : Bits.encode L 0=List.replicate L 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [Bits.encode,ih,List.replicate_succ]

theorem zero_rep (L N : Nat) : Rep L N (fun _=>0) (zero (L,N)) := by
  constructor
  · simp [zero,Nat.mul_comm]
  · intro i hi
    rw [encode_zero]
    have hb : i*L+L ≤ L*N := (slot_bound hi).trans_eq (Nat.mul_comm _ _)
    simp [zero]
    omega

/-- Every represented read has a cost independent of bank length. -/
theorem read_region_work (x : ReadInput) : readRegion.plan.cost x=3*x.1+5 := rfl
/-- Every represented write has a cost independent of bank length. -/
theorem write_region_work (x : WriteInput) : writeRegion.plan.cost x=2*x.1+5 := rfl
/-- A fresh bank is charged one unit per allocated binary cell. -/
theorem zero_region_work (x : ZeroInput) : zeroRegion.plan.cost x=x.1*x.2+2 := rfl

end Engine.Wide.Bank
