import Engine.TreeShape
import Mathlib.Tactic.Ring

/-! Compute exact heap cell counts for a whole forest
without requiring any precomputed shapes or size metadata. -/

namespace Engine.TreeShape

def sizes (ds : List Shape) := ds.map fun d => 2 * d.2

def sizesPlan : Algorithm (fun ds => (ds, sizes ds)) :=
  (Algorithm.appendEntries (fun ds : List Shape => ds.length)
    (fun ds i => 2 * (ds.getD i (0, 0)).2)
    (Algorithm.act (fun z : List Shape × Nat => 2 * (z.1.getD z.2 (0, 0)).2))).congr (by
      intro ds
      refine Prod.ext rfl ?_
      dsimp only
      apply List.ext_getElem
      · simp [sizes]
      · intro i hi _
        have h : i < ds.length := by simpa using hi
        simp [sizes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])

def totalPlan : Algorithm (fun xs : List Nat => (xs, xs.sum)) :=
  ((Algorithm.rangeFold (fun z : List Nat × Nat => fun i =>
    (z.1, z.2 + z.1.getD i 0))).prepare
    (fun xs : List Nat => (xs.length, xs, 0))).congr (by
      intro xs
      have he : (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
        apply List.ext_getElem
        · simp
        · intro i _ hj
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [Kernel.foldl_captured (fun xs : List Nat => fun acc i => acc + xs.getD i 0)]
      refine Prod.ext rfl ?_
      dsimp only
      rw [← List.foldl_map (f := fun i => xs.getD i 0) (g := ((· + ·) : Nat → Nat → Nat)), he]
      exact List.sum_eq_foldl.symm)

abbrev Layout := List Shape × List Nat × Nat

def layout (x : Input) : Layout :=
  let ds := table x
  (ds, sizes ds, (sizes ds).sum)

def layoutPlan : Algorithm (fun x => (x, layout x)) :=
  let keep := Algorithm.appendEntries (fun x : Input => x.2.length) entry entryPlan
  keep.thenDo ((sizesPlan.thenDo (totalPlan.second (List Shape))).second Input)

theorem layout_cost (x : Input) : layoutPlan.cost x =
    x.2.length * (1 + (2 * x.1 + 4) + 5) + 10 * x.2.length + 13 := by
  change x.2.length + 1 + (((List.range x.2.length).map
    (fun _ => 1 + (1 + (2 * x.1 + 4)) + 1 + 3)).sum + 3) +
    ((table x).length + 1 + (((List.range (table x).length).map
      (fun _ => (6 : Nat))).sum + 3) + (1 + (2 * (sizes (table x)).length + 4))) = _
  simp only [sizes, table, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  ring

end Engine.TreeShape
