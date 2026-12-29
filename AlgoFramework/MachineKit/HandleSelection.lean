import MachineKit.HandleHeap
import Batteries.Data.List.Perm

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

/-- A selection retains distinct blocks in the given order. -/
structure Selection (order : List Nat) (before after : FullHeap) : Prop where
  nodup : order.Nodup
  valid : ∀ i ∈ order, i < before.length
  length : after.length = order.length
  read : ∀ j, ∀ h : j < order.length, after[j]? = before[order[j]]?

namespace Selection

variable {order : List Nat} {before after : FullHeap}

/-- The selected indices form a subpermutation of the original indices. -/
private theorem indices (sel : Selection order before after) :
    order.Subperm (List.range before.length) :=
  List.subperm_of_subset sel.nodup (fun _ hi => List.mem_range.mpr (sel.valid _ hi))

/-- Selecting blocks does not increase their number. -/
theorem le (sel : Selection order before after) : after.length ≤ before.length := by
  simpa only [sel.length, List.length_range] using sel.indices.length_le

/-- Selecting blocks does not increase the number of heap words. -/
theorem words (sel : Selection order before after) : heapWords after ≤ heapWords before := by
  let cell (i : Nat) : Array Nat := before[i]?.getD #[]
  have mapped : order.map cell = after := by
    apply List.ext_getElem (by simp [sel.length])
    intro i hi hj
    have h := sel.read i (by simpa using hi)
    rw [List.getElem_map]
    rw [List.getElem?_eq_getElem hj] at h
    simp [cell, ← h]
  have full : (List.range before.length).map cell = before := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [cell, List.getElem?_eq_getElem hj]
  obtain ⟨is, perm, sub⟩ := sel.indices
  have hp := perm.map (fun i => (cell i).size + 1)
  have hs := sub.map (fun i => (cell i).size + 1)
  have sum_le {a b : List Nat} (h : a.Sublist b) : a.sum ≤ b.sum := by
    induction h with
    | slnil => simp
    | cons x h ih => simp only [List.sum_cons]; omega
    | cons_cons x h ih => simp only [List.sum_cons]; omega
  have hs' := sum_le hs
  rw [hp.sum_nat] at hs'
  unfold heapWords
  rw [← mapped, ← full]
  simpa only [List.map_map, Function.comp_def] using hs'

/-- Retaining all original indices in order leaves the heap unchanged. -/
theorem identity (xs : FullHeap) : Selection (List.range xs.length) xs xs := by
  refine ⟨List.nodup_range, fun _ h => List.mem_range.mp h, by simp, ?_⟩
  intro j hj
  simp

/-- Truncating a heap selects its first n blocks. -/
theorem take (xs : FullHeap) (n : Nat) (hn : n ≤ xs.length) :
    Selection (List.range n) xs (xs.take n) := by
  refine ⟨List.nodup_range, fun _ h => Nat.lt_of_lt_of_le (List.mem_range.mp h) hn, ?_, ?_⟩
  · simp [Nat.min_eq_left hn]
  · intro j hj
    have hj' : j < n := by simpa using hj
    simp [hj']

/-- Rebind the handles to a selection, retiring the other blocks in the physical
heap while preserving the consecutive allocation suffix. -/
theorem view {n : Nat} {s t : State} {ys : FullHeap} {e : Env}
    (sel : Selection order s.heap ys) (v : View n s t)
    (vars : ∀ j, e (reg j) = t.env (reg j))
    (offset : e gap = t.env gap + (s.heap.length - order.length))
    (ptrs : ∀ j, ∀ h : j < order.length, e (ptr j) = address n t.env order[j]) :
    View order.length {s with heap := ys} {t with env := e} := by
  have hlen : order.length ≤ s.heap.length := by
    rw [← sel.length]
    exact sel.le
  have size : t.heap.length = order.length + e gap := by
    rw [v.size, offset]
    omega
  have named (j : Nat) (hj : j < order.length) :
      address order.length e j = address n t.env order[j] := by
    simp [address, hj, ptrs j hj]
  have prefix_lt (j : Nat) (hj : j < order.length) :
      address order.length e j < t.heap.length := by
    rw [named j hj]
    exact v.address_lt (sel.valid _ (List.getElem_mem hj))
  have suffix (j : Nat) (hj : ¬ j < order.length) :
      address order.length e j = j + e gap := if_neg hj
  have suffix_ge (j : Nat) (hj : ¬ j < order.length) :
      t.heap.length ≤ address order.length e j := by
    rw [suffix j hj, size]
    omega
  refine ⟨fun j => (vars j).trans (v.vars j), v.input, v.output,
    by rw [sel.length], ?_, ?_, ?_⟩
  · change t.heap.length = ys.length + e gap
    rw [sel.length]
    exact size
  · intro i j hij
    change address order.length e i = address order.length e j at hij
    by_cases hi : i < order.length <;> by_cases hj : j < order.length
    · rw [named i hi, named j hj] at hij
      exact (List.getElem_inj sel.nodup).mp (v.unique hij)
    · have h₁ := prefix_lt i hi
      have h₂ := suffix_ge j hj
      omega
    · have h₁ := suffix_ge i hi
      have h₂ := prefix_lt j hj
      omega
    · rw [suffix i hi, suffix j hj] at hij
      omega
  · intro j
    change t.heap[address order.length e j]? = ys[j]?
    by_cases hj : j < order.length
    · rw [named j hj, v.block, sel.read j hj]
    · rw [List.getElem?_eq_none (suffix_ge j hj),
          List.getElem?_eq_none (by rw [sel.length]; omega)]

end Selection
end MachineKit.Control.Handles
