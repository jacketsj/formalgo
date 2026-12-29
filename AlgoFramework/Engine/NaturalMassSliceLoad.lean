import Engine.NaturalMassTreeLoad

/-! Load an unpadded slice directly from shared immutable storage. -/

namespace Engine.NaturalMassTree.SliceLoad

abbrev Input := Nat × Nat × List Nat × Nat × Nat

def value (x : Input) (j : Nat) :=
  if j < x.2.2.2.2 then x.2.2.1.getD (x.2.2.2.1 + j) 0 else 0

def arg (x : Input) : LoadInput :=
  (x.1, x.2.1, (List.range x.2.2.2.2).map (value x))

def step (x : Input) (t : List Nat) (i : Nat) :=
  replace (x.1, x.2.1, t, i, value x i)

-- Sketch: The read past the slice agrees with zero padding, so
-- even the point updates agree at every natural index.
theorem step_eq (x : Input) : step x = loadStep (arg x) := by
  funext t i
  have hr : read (arg x).2.2 i = value x i := by
    by_cases h : i < x.2.2.2.2
    · simp [arg, read, List.getD_eq_getElem?_getD, List.getElem?_range h]
    · have hi : (arg x).2.2.length ≤ i := by simpa [arg] using Nat.le_of_not_gt h
      simp [read, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, value, h]
  unfold step loadStep
  rw [hr]
  rfl

def plan : Algorithm (fun x => load (arg x)) :=
  let alloc := Algorithm.appendRowsNat (fun x : Input => 2 * x.2.1) (fun _ => 0)
  let body := replacePlan.prepare (fun z : Input × List Nat × Nat =>
    (z.1.1, z.1.2.1, z.2.1, z.2.2, value z.1 z.2.2))
  let loop := Algorithm.rangeCallsBounded (fun x : Input => x.2.2.2.2) step body
    (fun x _ => 2 * (x.1 + 1) + 7) (by
      intro z
      let a : ReplaceInput := (z.1.1, z.1.2.1, z.2.1, z.2.2, value z.1 z.2.2)
      change 1 + replacePlan.cost a ≤ 2 * (a.1 + 1) + 7
      have h := replacePlan_cost_le a
      unfold replaceWork at h
      omega)
  ((alloc.thenDo loop).map Prod.snd).congr (fun x => by
    simp only [load, step_eq, arg, List.length_map, List.length_range])

theorem cost (x : Input) : plan.cost x =
    2 * x.2.1 + 5 + x.2.2.2.2 * (2 * (x.1 + 1) + 10) := by
  change 2 * x.2.1 + 1 + (((List.range x.2.2.2.2).map
    (fun _ => 2 * (x.1 + 1) + 7 + 3)).sum + 3) + 1 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id]
  ring

end Engine.NaturalMassTree.SliceLoad
