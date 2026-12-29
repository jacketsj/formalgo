import BlockFlow.Impl.Hierarchy.SuffixWords

/-! # Universal shape of a backward layer

Clipping the paired inputs lets us use the exact layer theorem
on every machine state. In particular a new layer contributes
exactly N entries and at most N cumulative ends.
-/

namespace BlockFlow.Impl.Hierarchy.SuffixWords

open Engine Engine.Library MachineKit.Control

variable (s : State)

def key (v : Fin (width s)) := Nat.pair (labelAt s v.val) (rankAt s v.val)

theorem request_key (v : Fin (width s)) :
    LayerWords.key (request s) v.val = key s v := by
  rw [LayerWords.key_eq]
  exact congrArg₂ Nat.pair (Coordinates.read_tabulate (labelAt s) v.isLt)
    (Coordinates.read_tabulate (rankAt s) v.isLt)

theorem request_bound (v : Fin (width s)) : key s v ≤ LayerWords.bound (request s) := by
  have h : max (labelAt s v.val) (rankAt s v.val) ≤ width s + cap s := by
    unfold labelAt rankAt
    omega
  apply (Nat.pair_lt_max_add_one_sq _ _).le.trans
  rw [sq]
  exact Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)

def current := (layerPlan (key s)).value
def records := LayerWords.rows (current s)

theorem out :
    LayerWords.output (request s) =
      (List.ofFn (Stable.rank (key s)),Segments.encode (records s)) :=
  LayerWords.exact_output (key s) (request s) rfl (request_key s) (request_bound s)

theorem count_le : (records s).length ≤ width s := by
  rw [records,LayerWords.rows,List.length_map]
  exact (current s).partition.length_le

theorem volume_eq : (records s).flatten.length = width s := by
  simp only [records, LayerWords.rows, ← List.map_flatten, List.length_map]
  simpa using (current s).partition.perm.length_eq

-- Sketch: Every stored payload element is a finite vertex number.
theorem valid (v : Nat) (hv : v ∈ (records s).flatten) : v < width s := by
  obtain ⟨r,hr,hv⟩ := List.mem_flatten.mp hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact j.isLt

def add (a : Table) (xs : List (List Nat)) : Table :=
  JoinSegments.output (Segments.encode xs,a)

theorem step_eq : step s =
    (List.ofFn (Stable.rank (key s)), (fuel s-1,s.2.1.2),add (table s) (records s)) := by
  rw [step,out]
  rfl

theorem add_eq (a : Table) (xs : List (List Nat)) :
    add a xs = ((Segments.encode xs).1 ++ a.1.map (xs.flatten.length + ·),
      xs.flatten ++ a.2) := by
  simp only [add,JoinSegments.output,JoinSegments.count,JoinSegments.volume,
    JoinSegments.cell_eq, Nat.zero_add]
  simp [Segments.encode]

end BlockFlow.Impl.Hierarchy.SuffixWords
