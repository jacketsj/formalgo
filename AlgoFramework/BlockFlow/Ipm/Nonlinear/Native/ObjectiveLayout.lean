import BlockFlow.Ipm.Nonlinear.Native.Objective

/-! # Contiguous memory for a graph and a cost circuit

The source contains two small control records, four edge columns,
an empty register bank and the packed program for the cost DAG.
No loads, cost values or derivatives are supplied by the caller. -/
namespace BlockFlow.Ipm.Nonlinear.Native.Objective

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit Circuit.Reverse Circuit.Reverse.Native
open Spec Gen.Curvature

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)

def baseAddress := 28+4*I.m
def streamAddress := baseAddress I + bankSize I.J c.size

def header : List ℝ :=
  let p := streamAddress I c
  let q := p+4*(program c).length
  [(0:ℝ),I.m,1,28,↑(28+I.m),↑(28+2*I.m),↑(28+3*I.m),baseAddress I,I.J] ++
    List.replicate 8 0 ++ [(p:ℝ),↑q,1] ++ List.replicate 8 0

theorem header_length : (header I c).length = 28 := by simp [header]

def columns : List ℝ :=
  header I c ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower ++
    List.ofFn I.coeff ++ List.ofFn f

def blank : List ℝ := List.replicate (bankSize I.J c.size) 0

def streamData : List ℝ := words (registers I c (baseAddress I)) (program c)

def source : List ℝ := columns I c f ++ blank I c ++ streamData I c

theorem columns_length : (columns I c f).length = baseAddress I := by
  simp only [columns,List.length_append,List.length_ofFn,header_length,baseAddress]
  omega

theorem source_bound : (source I c f).length ≤ 4*I.m + 30*c.size + 6*I.J + 31 := by
  have h : (program c).length ≤ 7*c.size+I.J := gradient_length c _ _
  simp only [source,List.length_append,columns_length,blank,List.length_replicate,
    streamData,words_length,baseAddress,bankSize]
  change 28+4*I.m+(2*I.J+2*c.size+3)+4*(program c).length ≤ _
  omega

theorem input_reg (j : ℕ) (hj : j < 28) :
    (Loads.memory (source I c f)).read j = (header I c).getD j 0 := by
  simp only [Loads.memory,source,columns,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rwa [header_length])]

theorem input_column (j : ℕ) (hj : 3 ≤ j) (hj' : j ≤ 6) (v : Fin I.m → ℝ)
    (xs ys : List ℝ) (h : source I c f = xs ++ List.ofFn v ++ ys)
    (hb : (header I c).getD j 0 = xs.length)
    (hs : 28 ≤ xs.length) (he : xs.length ≤ 28+3*I.m) :
    Column (Loads.plan 0) ⟨baseAddress I,I.J⟩ (Loads.memory (source I c f)) j v := by
  refine ⟨?_,xs.length,(input_reg I c f j (by omega)).trans hb,?_⟩
  · simp only [Scatter.Plan.writeSet,Loads.plan,IndexedExpr.scratch,Segment.contains,baseAddress]
    omega
  intro i
  refine ⟨?_,?_⟩
  · simp only [Scatter.Plan.writeSet,Loads.plan,IndexedExpr.scratch,Segment.contains,baseAddress]
    omega
  · rw [h]
    exact Loads.read_column _ _ _ _

theorem packed : Packed (registers I c (baseAddress I)) (streamAddress I c)
    (program c) (Loads.memory (source I c f)) := by
  apply packed_of_words
  intro i _
  change (source I c f).getD (streamAddress I c+i) 0 = _
  have h : (columns I c f ++ blank I c).length = streamAddress I c := by
    simp only [List.length_append,columns_length,blank,List.length_replicate,streamAddress]
  simp only [source,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),h,Nat.add_sub_cancel_left]
  rfl

end BlockFlow.Ipm.Nonlinear.Native.Objective
