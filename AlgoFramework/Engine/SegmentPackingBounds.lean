import Engine.SegmentPacking
import Engine.SegmentView

/-! The cumulative end table is monotone even when the given length
metadata exceeds the payload. Clamping row lengths therefore never
charges a payload cell twice. -/

namespace Engine.Segments

variable {A : Type}

@[simp] theorem prefixEnds_length (base : Nat) (ns : List Nat) :
    (prefixEnds base ns).length = ns.length := Kernel.scanResult_length _ _ _

private theorem prefixEnds_get (base : Nat) {ns : List Nat} {i : Nat} (hi : i < ns.length) :
    (prefixEnds base ns)[i]? = some (base + (ns.take (i+1)).sum) := by
  induction ns generalizing base i with
  | nil => simp at hi
  | cons n rest ih =>
    cases i with
    | zero => simp [prefixEnds, Kernel.scanResult]
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [prefixEnds, Kernel.scanResult, List.take, Nat.add_assoc] using ih (base+n) hi'

theorem pack_start (x : List Nat × List A) {i : Nat} (hi : i ≤ x.1.length) :
    start (pack x) i = (x.1.take i).sum := by
  cases i with
  | zero => rfl
  | succ i => simp [start, stop, pack, prefixEnds_get 0 (Nat.lt_of_succ_le hi)]

theorem pack_stop (x : List Nat × List A) {i : Nat} (hi : i < x.1.length) :
    stop (pack x) i = (x.1.take (i+1)).sum := by
  simp [stop, pack, prefixEnds_get 0 hi]

theorem pack_size (x : List Nat × List A) {i : Nat} (hi : i < x.1.length) :
    size (pack x) i = x.1[i] := by
  rw [size, pack_stop x hi, pack_start x (Nat.le_of_lt hi), List.take_succ_eq_append_getElem hi]
  simp only [List.sum_append, List.sum_singleton, Nat.add_sub_cancel_left]

/-- The clamped number of payload cells in the first k packed slices
is exactly the sum of their lengths, clamped to the payload length. -/
theorem pack_sum_rowLength (x : List Nat × List A) (k : Nat) :
    ((List.range k).map (rowLength (pack x))).sum = min (x.1.take k).sum x.2.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih]
    by_cases hk : k < x.1.length
    · rw [rowLength, pack_size x hk, pack_start x (Nat.le_of_lt hk),
        List.take_succ_eq_append_getElem hk]
      change min (x.1.take k).sum x.2.length +
        min x.1[k] (x.2.length - (x.1.take k).sum) = min _ _
      simp only [List.sum_append, List.sum_singleton]
      omega
    · have hk' : (pack x).1.length ≤ k := by simpa [pack] using Nat.le_of_not_gt hk
      rw [rowLength_invalid _ hk', Nat.add_zero,
        List.take_of_length_le (by omega : x.1.length ≤ k),
        List.take_of_length_le (by omega : x.1.length ≤ k+1)]

/-- Each length is bounded by its prefix end. Consequently a magnitude
bound on the end table also bounds the original length table. -/
theorem lengths_le_of_ends_le (base cap : Nat) (ns : List Nat)
    (h : ∀ e ∈ prefixEnds base ns, e ≤ cap) : ∀ n ∈ ns, n ≤ cap := by
  induction ns generalizing base with
  | nil => simp
  | cons n rest ih =>
    have h' : ∀ e ∈ (base+n) :: prefixEnds (base+n) rest, e ≤ cap := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have hn := h' (base+a) List.mem_cons_self
      omega
    · exact ih (base+n) (fun e he => h' e (List.mem_cons_of_mem _ he)) a ha

/-- Total row visits are linear in the payload, even for arbitrary sizes
and a traversal requesting more groups than the length table contains. -/
theorem pack_visits_le (x : List Nat × List A) (k : Nat) :
    ((List.range k).map (rowLength (pack x))).sum ≤ x.2.length := by
  rw [pack_sum_rowLength]
  exact Nat.min_le_right _ _

end Engine.Segments
