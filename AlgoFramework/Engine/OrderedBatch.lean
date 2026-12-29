import Init.Data.List.Pairwise

/-! Ordering facts for extending an ordered sequence by a batch of items. -/
namespace Engine.OrderedBatch

universe u v
variable {A : Type u} {B : Type v} {R : A → A → Prop}

/-- Appending a mapped batch requires only order within the old and new
items and comparisons across the boundary. -/
theorem appendMap {old : List A} (h : old.Pairwise R) (ys : List B) (f : B → A)
    (sorted : ys.Pairwise (fun a b => R (f a) (f b)))
    (cross : ∀ a ∈ old, ∀ b ∈ ys, R a (f b)) : (old ++ ys.map f).Pairwise R :=
  List.pairwise_append.mpr ⟨h, List.pairwise_map.mpr sorted,
    fun a ha => List.forall_mem_map.mpr (cross a ha)⟩

/-- Appending one mapped item per iteration is a single mathematical batch. -/
theorem foldAppend (ys : List B) (f : B → A) (old : List A) :
    ys.foldl (fun acc a => acc ++ [f a]) old = old ++ ys.map f := by
  induction ys generalizing old with
  | nil => simp
  | cons a rest ih => simp [ih, List.append_assoc]

theorem foldAppend_length (ys : List B) (f : B → A) (old : List A) :
    (ys.foldl (fun acc a => acc ++ [f a]) old).length = old.length + ys.length := by
  rw [foldAppend, List.length_append, List.length_map]

theorem foldAppend_mem (ys : List B) (f : B → A) (old : List A) (y : A) :
    y ∈ ys.foldl (fun acc a => acc ++ [f a]) old ↔ y ∈ old ∨ ∃ b ∈ ys, f b = y := by
  rw [foldAppend, List.mem_append, List.mem_map]

theorem foldAppend_pairwise {old : List A} (h : old.Pairwise R) (ys : List B) (f : B → A)
    (sorted : ys.Pairwise (fun a b => R (f a) (f b)))
    (cross : ∀ a ∈ old, ∀ b ∈ ys, R a (f b)) :
    (ys.foldl (fun acc a => acc ++ [f a]) old).Pairwise R := by
  rw [foldAppend]
  exact appendMap h ys f sorted cross

end Engine.OrderedBatch

namespace Engine

/-- Keys are nondecreasing and every later key is within a fixed distance
of each earlier key. -/
abbrev Band {A : Type u} (k : A → Nat) (width : Nat) (xs : List A) : Prop :=
  xs.Pairwise (fun a b => k a ≤ k b ∧ k b ≤ k a + width)

namespace Band

variable {A : Type u} {B : Type v} {k : A → Nat} {width : Nat} {xs : List A} {x : A}

theorem empty (k : A → Nat) (width : Nat) : Band k width [] := .nil

theorem single (k : A → Nat) (width : Nat) (x : A) : Band k width [x] :=
  List.pairwise_singleton _ _

theorem tail (h : Band k width xs) : Band k width xs.tail := List.Pairwise.tail h

/-- The first key bounds all keys, including its own, from both sides. -/
theorem bounds (h : Band k width (x :: xs)) {y : A} (mem : y ∈ x :: xs) :
    k x ≤ k y ∧ k y ≤ k x + width := by
  rcases List.mem_cons.mp mem with rfl | hy
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · exact (List.pairwise_cons.mp h).1 y hy

theorem append (h : Band k width xs) {ys : List A} (sortedBatch : Band k width ys)
    (cross : ∀ a ∈ xs, ∀ b ∈ ys, k a ≤ k b ∧ k b ≤ k a + width) :
    Band k width (xs ++ ys) :=
  List.pairwise_append.mpr ⟨h, sortedBatch, cross⟩

/-- Removing the first item and appending items at its upper band boundary
preserves the band. -/
theorem advance (h : Band k width (x :: xs)) (new : List A)
    (levels : ∀ y ∈ new, k y = k x + width) : Band k width (xs ++ new) := by
  refine append (tail h) ?_ ?_
  · apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    rw [levels a ha, levels b hb]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · intro a ha b hb
    have old := bounds h (List.mem_cons_of_mem x ha)
    rw [levels b hb]
    exact ⟨old.2, Nat.add_le_add_right old.1 width⟩

/-- The old first key remains a lower bound for the extended sequence. -/
theorem lower (h : Band k width (x :: xs)) (new : List A)
    (levels : ∀ y ∈ new, k y = k x + width) : ∀ y ∈ xs ++ new, k x ≤ k y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact (bounds h (List.mem_cons_of_mem x hy)).1
  · rw [levels y hy]
    exact Nat.le_add_right _ _

theorem advanceMap (h : Band k width (x :: xs)) (ys : List B) (f : B → A)
    (levels : ∀ y ∈ ys, k (f y) = k x + width) : Band k width (xs ++ ys.map f) :=
  advance h (ys.map f) (List.forall_mem_map.mpr levels)

theorem lowerMap (h : Band k width (x :: xs)) (ys : List B) (f : B → A)
    (levels : ∀ y ∈ ys, k (f y) = k x + width) : ∀ y ∈ xs ++ ys.map f, k x ≤ k y :=
  lower h (ys.map f) (List.forall_mem_map.mpr levels)

end Band
end Engine
