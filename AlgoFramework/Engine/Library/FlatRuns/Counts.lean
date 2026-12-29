import Engine.PlanAllocation
import Engine.Coordinates
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch
import Mathlib.Data.List.Count

/-! A dense histogram over already compressed key indices.
Allocate the count table once and increment precisely one indexed
cell per input key. An out-of-range key has no effect. -/

namespace Engine.Library.FlatRuns
open Engine

/-- The local mutable count update. -/
def countStep (xs : List ℕ) (i : ℕ) : List ℕ :=
  xs.set i (Coordinates.read xs i+1)

/-- The physically counted dense histogram. -/
def counts (x : ℕ × List ℕ) : List ℕ :=
  x.2.foldl countStep (List.replicate x.1 0)

/-- One allocation and one complete indexed scatter. -/
def countsPlan : Algorithm counts :=
  ((Algorithm.appendRowsNat Prod.fst (fun _ => 0)).map
    (fun z => (z.1.2,z.2))).thenDo (Algorithm.foldFrom countStep)

-- Sketch: The allocation and actual fold count sum to the two
-- independent input lengths and a fixed framing fee.
theorem countsPlan_cost (x : ℕ × List ℕ) : countsPlan.cost x=x.1+x.2.length+4 := by
  change (x.1+1+1)+(x.2.length+1+1)=_
  omega

-- Sketch: Each indexed replacement preserves the table length.
theorem countStep_length (xs : List ℕ) (i : ℕ) : (countStep xs i).length=xs.length := by
  simp [countStep]

/-- Even malformed key lists retain the allocated output length. -/
-- Sketch: Induct on the actual scatter list.
theorem counts_length (x : ℕ × List ℕ) : (counts x).length=x.1 := by
  have h (ys xs : List ℕ) : (ys.foldl countStep xs).length=xs.length := by
    induction ys generalizing xs with
    | nil => rfl
    | cons i ys ih => rw [List.foldl_cons,ih,countStep_length]
  rw [counts,h,List.length_replicate]

/-- Every valid histogram index reads the actual occurrence count
of that key, even when other input keys are out of range. -/
-- Sketch: The scatter changes precisely the selected counter.
-- Induct over the list, adding its head occurrence once.
theorem counts_read (x : ℕ × List ℕ) (i : Fin x.1) :
    Coordinates.read (counts x) i.val=x.2.count i.val := by
  have h (ys xs : List ℕ) (hl : xs.length=x.1) :
      Coordinates.vector x.1 (ys.foldl countStep xs) i =
        Coordinates.vector x.1 xs i+ys.count i.val := by
    induction ys generalizing xs with
    | nil => simp
    | cons j ys ih =>
      rw [List.foldl_cons,ih _ ((countStep_length xs j).trans hl)]
      by_cases hj : j<x.1
      · let k : Fin x.1 := ⟨j,hj⟩
        change Coordinates.vector x.1 (xs.set k.val (Coordinates.vector x.1 xs k+1)) i+
          ys.count i.val = _
        rw [Coordinates.vector_set hl]
        by_cases he : i=k
        · have hv : j=i.val := (congrArg Fin.val he).symm
          rw [if_pos he,←he]
          simp [List.count_cons,hv]
          omega
        · have hne : j ≠ i.val := fun eq => he (Fin.ext eq.symm)
          simp [he,List.count_cons,hne]
      · rw [show countStep xs j=xs by unfold countStep; rw [List.set_eq_of_length_le]; omega]
        have hne : j≠i.val := by omega
        simp [List.count_cons,hne]
  exact (h x.2 (List.replicate x.1 0) (by simp)).trans (by simp)

def countsWork (x : ℕ × List ℕ) := x.1+x.2.length+4

-- Sketch: The compiled plan uses the exact checked source fold.
theorem countsSolves : countsPlan.kernel.Solves (fun x y => y=counts x) countsWork := by
  apply countsPlan.correct.bound
  intro x
  rw [countsPlan_cost]
  rfl

open MachineKit.Control
instance : Growth countsWork := by unfold countsWork; infer_instance

build_word countsCompiled from countsSolves

end Engine.Library.FlatRuns
