import Engine.Library.Compression.Invariant
import Engine.Library.Radix.Correct

/-!
# Dense ranks and their sorted inverse on sparse inputs

The output includes the distinct count, inverse labels at every valid
rank and the rank at every original position. The unused inverse suffix
consists only of padding. Keys need not be distinct or contiguous.
-/

namespace Engine.Library.Compression

open Radix

-- Sketch: At each step the suffix inherits sortedness and the bound
-- on original indices. Apply the dictionary invariant to the head.
theorem scan (n : Nat) (f : Nat → Nat) (xs ys rs : List Nat)
    (hb : ∀ i ∈ xs, i < n) (hs : xs.Pairwise (Prior f)) (h : Ready n f xs ys rs) :
    ∃ zs ts, xs.foldl (record f) (padded n ys, rs) = (padded n zs, ts) ∧
      Ready n f [] zs ts := by
  induction xs generalizing ys rs with
  | nil => exact ⟨ys, rs, rfl, h⟩
  | cons i xs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    have hu (j : Nat) (hj : j ∈ xs) : f i ≤ f j :=
      (hh j hj).elim Nat.le_of_lt fun he => Nat.le_of_eq he.1
    obtain ⟨zs, ts, he, hr⟩ := advance n f (hb i (by simp)) hu h
    rw [List.foldl_cons, he]
    exact ih zs ts (fun j hj => hb j (List.mem_cons_of_mem i hj)) ht hr

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

-- Sketch: The read permutation has exactly the public length, so a
-- range iteration visits it once in its stored order.
theorem compress_eq (x : X) :
    compress len bound key x =
      (order len bound key x).foldl (record (key x)) (empty (len x)) := by
  have hn := (order_perm len bound key x).length_eq.trans List.length_range
  have hr := read_all (order len bound key x)
  rw [hn] at hr
  refine Eq.trans ?_ (congrArg
    (fun is => List.foldl (record (key x)) (empty (len x)) is) hr)
  rw [List.foldl_map]
  rfl

-- Sketch: Use both radix theorems and initialize the rank invariant.
theorem compress_spec (x : X) (h : ∀ i, i < len x → key x i ≤ bound x) :
    ∃ ys rs, compress len bound key x = (padded (len x) ys, rs) ∧
      Ready (len x) (key x) [] ys rs := by
  have hp := order_perm len bound key x
  have hb (i) (hi : i ∈ order len bound key x) := List.mem_range.mp (hp.mem_iff.mp hi)
  rw [compress_eq]
  exact scan _ _ _ _ _ hb (order_sorted len bound key x h) (initial _ _ hp)

end Engine.Library.Compression
