import Engine.Rebuild

/-! Defer writing a rebuilt vector until other updates have seen the old
state. A single scratch vector retains the computed entries. -/

namespace Engine.Focus

variable {S T : Type}

/-- Compute the new vector from the original state, run the remaining
updates, and finally overwrite the destination vector. The remaining
updates must preserve the original vector in its destination field. -/
def deferred (src : Focus S (List Nat)) (dst : Focus T (List Nat))
    (entry : S → Nat → Nat) (inner : Algorithm (fun z : S × Nat => entry z.1 z.2))
    {rest : S → T} (others : Algorithm rest) (saved : ∀ s, dst.get (rest s) = src.get s) :
    Algorithm (fun s => dst.put (rest s) ((List.range (src.get s).length).map (entry s))) := by
  let n (s : S) := (src.get s).length
  let fill := Algorithm.fillEntries n entry inner
  let body := (fill.thenDo (others.first (List Nat))).thenDo dst.overwrite
  let run := Algorithm.withScratch n (fun _ => 0) body
  refine run.congr ?_
  intro s
  let ys := (List.range (n s)).foldl (fun xs i => xs.set i (entry s i))
    (List.replicate (n s) 0)
  change dst.put (rest s) ((List.range (dst.get (rest s)).length).map fun i => (ys[i]?).getD 0) =
    dst.put (rest s) ((List.range (n s)).map (entry s))
  have hy : ys = (List.range (n s)).map (entry s) := by
    unfold ys
    rw [Kernel.fold_range_set _ _ _ (by simp)]
    simp
  rw [saved s, hy, Focus.copy_eq (by simp [n])]

@[simp] theorem deferred_cost (src : Focus S (List Nat)) (dst : Focus T (List Nat))
    (entry : S → Nat → Nat) (inner : Algorithm (fun z : S × Nat => entry z.1 z.2))
    {rest : S → T} (others : Algorithm rest) (saved : ∀ s, dst.get (rest s) = src.get s)
    (s : S) :
    (deferred src dst entry inner others saved).cost s =
      (src.get s).length + 1 +
        ((Algorithm.fillEntries (fun x => (src.get x).length) entry inner).cost
          (s, List.replicate (src.get s).length 0) + others.cost s +
          (2 * (dst.get (rest s)).length + 3)) := rfl

end Engine.Focus
