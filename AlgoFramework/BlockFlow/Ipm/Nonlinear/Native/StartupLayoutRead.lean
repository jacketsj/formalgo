import BlockFlow.Ipm.Nonlinear.Native.StartupLayout

/-! # Read the startup serialization

The original edge columns precede the objective bank. The proof
reuses the pricing layout's equal-length column read theorem.
Every control word and circuit record is read at its installed
absolute address, including when the header has an offset.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad : ℕ)

theorem input_reg (j : ℕ) (hj : j < 80+pad) :
    (Loads.memory (source I c f L ε δ r pad)).read (r+j) = (header I c L ε δ r pad).getD j 0 := by
  simp only [Loads.memory,source,columns,front,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [header_length])]

theorem read_prefix (i : ℕ) (hi : i < r) :
    (Loads.memory (source I c f L ε δ r pad)).read i = (payloadLength I c pad : ℝ) := by
  simp only [Loads.memory,source,columns,front,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem read_edge (j : Fin 5) (i : Fin I.m) :
    (Loads.memory (source I c f L ε δ r pad)).read (edgeAddress I r pad j.val+i.val) =
      edgeData I f j i := by
  have h := Pricing.read_columns (front I c L ε δ r pad) (edgeData I f)
    (blank I c ++ streamData I c r pad) j i
  rw [front_length] at h
  simpa only [source,columns,edgeColumns,edgeAddress,List.append_assoc] using h

theorem packed : Packed (Objective.registers I c (bankAddress I r pad)) (streamAddress I c r pad)
    (program c) (Loads.memory (source I c f L ε δ r pad)) := by
  apply packed_of_words
  intro i _
  change (source I c f L ε δ r pad).getD (streamAddress I c r pad+i) 0 = _
  have h : (columns I c f L ε δ r pad ++ blank I c).length = streamAddress I c r pad := by
    simp only [List.length_append,columns_length,blank,List.length_replicate,streamAddress]
  simp only [source,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]
  rfl

end BlockFlow.Ipm.Nonlinear.Native.Startup
