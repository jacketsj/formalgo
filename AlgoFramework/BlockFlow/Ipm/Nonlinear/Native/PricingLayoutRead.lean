import BlockFlow.Ipm.Nonlinear.Native.PricingLayout

/-! # Read the contiguous pricing layout

All columns have exact lengths, hence a known row offset addresses
one scalar of the corresponding serialized column. The proof uses a
generic equal-sized-column read lemma and the existing single-column
read theorem. No separate copies of the shared columns are needed.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

-- Sketch: Removing a first column increases the front length by
-- exactly m. The logical column index decreases by one, preserving
-- the physical address of the selected scalar.
theorem read_columns {k m : ℕ} (xs : List ℝ) (v : Fin k → Fin m → ℝ) (ys : List ℝ)
    (j : Fin k) (i : Fin m) :
    (Loads.memory (xs ++ (List.ofFn v).flatMap List.ofFn ++ ys)).read
      (xs.length+j.val*m+i.val) = v j i := by
  induction k generalizing xs with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [List.ofFn_succ,List.flatMap_cons]
      simpa only [List.append_assoc,Fin.val_zero,Nat.zero_mul,Nat.add_zero] using
        Loads.read_column xs (v 0) ((List.ofFn fun j : Fin k => v j.succ).flatMap List.ofFn ++ ys) i
    · rw [List.ofFn_succ,List.flatMap_cons]
      have h := ih (xs ++ List.ofFn (v 0)) (fun j => v j.succ) j
      rw [List.length_append,List.length_ofFn] at h
      simpa only [List.append_assoc,Fin.val_succ,Nat.succ_mul,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using h

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)
    (y : Fin I.n → ℝ) (ε δ : ℝ) (r : ℕ)

/-- Read one control cell at its offset within the installed header. -/
theorem input_reg (j : ℕ) (hj : j < 65) :
    (Loads.memory (source I c f y ε δ r)).read (r+j) = (header I c ε δ r).getD j 0 := by
  simp only [Loads.memory,source,columns,front,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [header_length])]

/-- At offset one the leading scalar is exactly the payload length. -/
theorem read_prefix (i : ℕ) (hi : i < r) :
    (Loads.memory (source I c f y ε δ r)).read i = (payloadLength I c : ℝ) := by
  simp only [Loads.memory,source,columns,front,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem read_edge (j : Fin 7) (i : Fin I.m) :
    (Loads.memory (source I c f y ε δ r)).read (edgeAddress I r j.val+i.val) = edgeData I f j i := by
  have h := read_columns (front I c ε δ r) (edgeData I f)
    (List.ofFn y ++ blank I c ++ streamData I c r) j i
  rw [front_length] at h
  simpa only [source,columns,edgeColumns,edgeAddress,List.append_assoc] using h

theorem read_price (i : Fin I.n) :
    (Loads.memory (source I c f y ε δ r)).read (priceAddress I r+i.val) = y i := by
  have h := Loads.read_column (front I c ε δ r ++ edgeColumns I f) y
    (blank I c ++ streamData I c r) i
  rw [List.length_append,front_length,edgeColumns_length] at h
  simpa only [source,columns,priceAddress,edgeAddress,List.append_assoc] using h

/-- The stream is already the circuit program's packed representation
at the correct absolute addresses. -/
theorem packed : Packed (Objective.registers I c (baseAddress I r)) (streamAddress I c r)
    (program c) (Loads.memory (source I c f y ε δ r)) := by
  apply packed_of_words
  intro i _
  change (source I c f y ε δ r).getD (streamAddress I c r+i) 0 = _
  have h : (columns I c f y ε δ r ++ blank I c).length = streamAddress I c r := by
    simp only [List.length_append,columns_length,blank,List.length_replicate,streamAddress]
  simp only [source,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]
  rfl

end BlockFlow.Ipm.Nonlinear.Native.Pricing
