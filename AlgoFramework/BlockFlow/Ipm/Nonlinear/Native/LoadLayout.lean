import BlockFlow.Ipm.Nonlinear.Native.Load

/-! # Flat input and the group-load routine used by the field driver

The register block occupies 17 cells. Four columns of length m
hold group indices, lower bounds, coefficients and the current
flow. The J-cell result follows those columns and is initialized
by the code. -/
namespace BlockFlow.Ipm.Nonlinear.Native

open Engine NativeReal IndexedExpr IndexLoop

namespace Loads

open Spec Concrete

def output (I : BlockInstance) : Segment := ⟨17+4*I.m,I.J⟩

def header (I : BlockInstance) : List ℝ :=
  [(0:ℝ), I.m, 1, 17, ↑(17+I.m), ↑(17+2*I.m), ↑(17+3*I.m), ↑(17+4*I.m), I.J] ++
    List.replicate 8 0

theorem header_length (I : BlockInstance) : (header I).length = 17 := by simp [header]

def words (I : BlockInstance) (f : Fin I.m → ℝ) : List ℝ :=
  header I ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower ++
    List.ofFn I.coeff ++ List.ofFn f

theorem words_length (I : BlockInstance) (f : Fin I.m → ℝ) :
    (words I f).length = 17+4*I.m := by
  simp only [words,List.length_append,List.length_ofFn,header_length]
  omega

def memory (xs : List ℝ) : Memory := ⟨fun i => xs.getD i 0⟩

theorem read_column {m : ℕ} (xs : List ℝ) (v : Fin m → ℝ) (ys : List ℝ)
    (i : Fin m) :
    (memory (xs ++ List.ofFn v ++ ys)).read (xs.length+i.val) = v i := by
  simp only [memory,List.getD_eq_getElem?_getD,List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn]
  rfl

variable (I : BlockInstance) (f : Fin I.m → ℝ)

theorem input_reg (j : ℕ) (hj : j < 17) :
    (memory (words I f)).read j = (header I).getD j 0 := by
  simp only [memory,words,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rwa [header_length])]

theorem input_column (j : ℕ) (hj : 3 ≤ j) (hj' : j ≤ 6) (v : Fin I.m → ℝ)
    (xs ys : List ℝ) (h : words I f = xs ++ List.ofFn v ++ ys)
    (hb : (header I).getD j 0 = xs.length)
    (hs : 17 ≤ xs.length) (he : xs.length ≤ 17+3*I.m) :
    Column (plan 0) (output I) (memory (words I f)) j v := by
  refine ⟨?_,xs.length,(input_reg I f j (by omega)).trans hb,?_⟩
  · simp only [Scatter.Plan.writeSet,plan,IndexedExpr.scratch,Segment.contains,output]
    omega
  intro i
  refine ⟨?_,?_⟩
  · simp only [Scatter.Plan.writeSet,plan,IndexedExpr.scratch,Segment.contains,output]
    omega
  · rw [h]
    exact read_column _ _ _ _

end Loads
end BlockFlow.Ipm.Nonlinear.Native
