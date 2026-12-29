import Engine.Library.GroupRuns.Correct

/-! The stable finite-key grouping preserves an already
nondecreasing payload order within each equal-key run. If
the records are distinct, that order is strict in each row. -/

namespace Engine.Library.GroupRuns

variable {u k : Nat}

abbrev Pair := Fin u × Fin k

-- Sketch: The radix comparator is key order followed by the
-- original position. Within equal-key ties, the original
-- nondecreasing payload order and record uniqueness give
-- strict payload order.
theorem sorted_lex (xs : List (Fin u × Fin k)) (hm : xs.Pairwise (fun a b => a.2 ≤ b.2))
    (hn : xs.Nodup) :
    (sorted xs).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    let ys := a :: xs
    let arr := ys.toArray
    let os := Radix.order Array.size (fun _ => u) (key a) arr
    have hp : os.Perm (List.range arr.size) := Radix.order_perm _ _ _ _
    have ho : os.Pairwise (Radix.Prior (key a arr)) :=
      Radix.order_sorted _ _ _ _ (fun _ _ => (fetch a arr _).1.isLt.le)
    change (os.map (fetch a arr)).Pairwise _
    rw [List.pairwise_map]
    apply ho.imp_of_mem
    intro i j hi hj hij
    have hi' : i < ys.length := by simpa [arr] using List.mem_range.mp (hp.mem_iff.mp hi)
    have hj' : j < ys.length := by simpa [arr] using List.mem_range.mp (hp.mem_iff.mp hj)
    have hfi : fetch a arr i = ys[i] := by simp [fetch,arr,hi']
    have hfj : fetch a arr j = ys[j] := by simp [fetch,arr,hj']
    unfold Radix.Prior key at hij
    rw [hfi,hfj] at hij ⊢
    rcases hij with hlt | ⟨heq,idx⟩
    · exact Or.inl hlt
    · have hk : ys[i].1 = ys[j].1 := Fin.ext heq
      have hp := List.pairwise_iff_getElem.mp hm i j hi' hj' idx
      have hv : ys[i].2 ≠ ys[j].2 := by
        intro h
        have he : ys[i] = ys[j] := Prod.ext hk h
        have hsame := (List.getElem_inj hn).mp he
        omega
      exact Or.inr ⟨hk,lt_of_le_of_ne hp hv⟩

-- Sketch: Expand the grouped rows into the sorted records.
-- Every single group is a constant-key subsequence, so its
-- lexicographic order is strict payload order.
theorem payload_sorted (xs : List (Fin u × Fin k))
    (hm : xs.Pairwise (fun a b => a.2 ≤ b.2)) (hn : xs.Nodup)
    (r : Fin u × List (Fin k)) (hr : r ∈ group xs) :
    r.2.Pairwise (· < ·) := by
  have h : ((group xs).flatMap expand).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
    rw [group,expand_runs]
    exact sorted_lex xs hm hn
  have hh := (List.pairwise_flatMap.mp h).1 r hr
  unfold expand at hh
  rw [List.pairwise_map] at hh
  exact hh.imp (fun h => h.elim (fun h => (lt_irrefl _ h).elim) (fun h => h.2))

end Engine.Library.GroupRuns
