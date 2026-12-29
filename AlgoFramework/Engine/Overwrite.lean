import Engine.Focus
import Engine.Tabulate

/-! Copy the entries of a read-only vector into an existing destination,
using its fixed layout and original length. -/

namespace Engine.Focus

variable {S : Type}

/-- Overwrite an existing vector in place, retaining the source. Any
missing source entry is read as zero. -/
def overwrite (dst : Focus S (List Nat)) : Algorithm (fun z : S × List Nat =>
    (dst.put z.1 ((List.range (dst.get z.1).length).map fun i => (z.2[i]?).getD 0), z.2)) where
  kernel := Kernel.forRange (fun z => (dst.get z.1).length)
    (fun z i => (dst.put z.1 ((dst.get z.1).set i ((z.2[i]?).getD 0)), z.2))
  cost z := 2 * (dst.get z.1).length + 3
  correct := by
    intro z
    let entries (i : Nat) := (z.2[i]?).getD 0
    let filled (i : Nat) := (List.range i).foldl (fun xs j => xs.set j (entries j)) (dst.get z.1)
    let I (i : Nat) (y : S × List Nat) := y.1 = dst.put z.1 (filled i) ∧ y.2 = z.2
    have initial : I 0 z := by simp [I, filled]
    have work := Kernel.meets_forRange (fun y : S × List Nat => (dst.get y.1).length)
      (fun y i => (dst.put y.1 ((dst.get y.1).set i ((y.2[i]?).getD 0)), y.2)) I initial (by
        intro i y hy hlen _
        obtain ⟨hfst, hsnd⟩ := hy
        refine ⟨?_, ?_, hsnd⟩
        · simpa only [get_put, List.length_set] using hlen
        · change dst.put y.1 ((dst.get y.1).set i ((y.2[i]?).getD 0)) = dst.put z.1 (filled (i + 1))
          rw [hfst, hsnd, get_put, put_put]
          simp only [filled, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            entries])
    refine work.weaken ?_ le_rfl
    intro y hy
    change y = (dst.put z.1 ((List.range (dst.get z.1).length).map entries), z.2)
    refine Prod.ext ?_ hy.2
    have hf := hy.1
    change y.1 = dst.put z.1 (filled (dst.get z.1).length) at hf
    dsimp only [filled] at hf
    rw [Kernel.fold_range_set _ _ _ le_rfl] at hf
    simpa [entries] using hf

@[simp] theorem overwrite_cost (dst : Focus S (List Nat)) (z : S × List Nat) :
    (overwrite dst).cost z = 2 * (dst.get z.1).length + 3 := rfl

/-- With equal lengths, copying indexed entries reproduces the source list. -/
theorem copy_eq {xs : List Nat} {n : Nat} (h : xs.length = n) :
    ((List.range n).map fun i => (xs[i]?).getD 0) = xs := by
  subst n
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

end Engine.Focus
