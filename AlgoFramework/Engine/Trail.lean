import Mathlib.Data.List.Perm.Subperm

/-! A successor trail in a list of rows, terminating at a distinguished
index. Its visited indices are valid and pairwise distinct. -/

namespace Engine

/-- Follow the stored successors up to (and excluding) the stop index. -/
inductive Trail {A : Type} [Inhabited A] (xs : List A) (next : A → Nat)
    (stop : Nat) : Nat → List Nat → Prop
  | nil : Trail xs next stop stop []
  | cons {i is} (active : i ≠ stop) (inside : i < xs.length) (fresh : i ∉ is)
      (rest : Trail xs next stop (next ((xs[i]?).getD default)) is) :
      Trail xs next stop i (i :: is)

namespace Trail

variable {A : Type} [Inhabited A] {xs ys : List A} {next : A → Nat}
  {stop p i : Nat} {is js : List Nat}

theorem head (h : Trail xs next stop p (i :: is)) : p = i := by
  cases h
  rfl

theorem active (h : Trail xs next stop p (i :: is)) : i ≠ stop := by
  cases h with
  | cons ha _ _ _ => exact ha

theorem inside (h : Trail xs next stop p (i :: is)) : i < xs.length := by
  cases h with
  | cons _ hi _ _ => exact hi

theorem fresh (h : Trail xs next stop p (i :: is)) : i ∉ is := by
  cases h with
  | cons _ _ hf _ => exact hf

theorem tail (h : Trail xs next stop p (i :: is)) :
    Trail xs next stop (next ((xs[i]?).getD default)) is := by
  cases h with
  | cons _ _ _ hr => exact hr

theorem empty (h : Trail xs next stop p []) : p = stop := by
  cases h
  rfl

theorem nodup (h : Trail xs next stop p is) : is.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ _ hf _ ih => exact List.nodup_cons.mpr ⟨hf, ih⟩

theorem mem_inside (h : Trail xs next stop p is) {j : Nat} (hj : j ∈ is) :
    j < xs.length := by
  induction h with
  | nil => simp at hj
  | cons _ hi _ _ ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact ih hj

theorem mem_active (h : Trail xs next stop p is) {j : Nat} (hj : j ∈ is) :
    j ≠ stop := by
  induction h with
  | nil => simp at hj
  | cons ha _ _ _ ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ha
    · exact ih hj

theorem stop_not_mem (h : Trail xs next stop p is) : stop ∉ is :=
  fun hm => h.mem_active hm rfl

/-- The trail uses at most the available number of rows. -/
theorem length_le (h : Trail xs next stop p is) : is.length ≤ xs.length := by
  have subset : is ⊆ List.range xs.length := fun _ hm => List.mem_range.mpr (h.mem_inside hm)
  simpa only [List.length_range] using (h.nodup.subperm subset).length_le

/-- Determinism fixes the visited list for a given starting index. -/
theorem unique (h : Trail xs next stop p is) (k : Trail xs next stop p js) : is = js := by
  induction h generalizing js with
  | nil =>
    cases k with
    | nil => rfl
    | cons ha _ _ _ => exact (ha rfl).elim
  | cons ha _ _ _ ih =>
    cases k with
    | nil => exact (ha rfl).elim
    | cons _ _ _ hr => exact congrArg (List.cons _) (ih hr)

/-- Preserve a trail by retaining the list length and all rows at
the visited positions. -/
theorem frame (h : Trail xs next stop p is) (size : ys.length = xs.length)
    (agree : ∀ j ∈ is, ys[j]? = xs[j]?) : Trail ys next stop p is := by
  induction h with
  | nil => exact .nil
  | @cons i is ha hi hf _ ih =>
    refine .cons ha (by omega) hf ?_
    rw [agree i (by simp)]
    exact ih (fun j hj => agree j (List.mem_cons_of_mem _ hj))

/-- Replacing a row outside the trail leaves it intact. -/
theorem set (h : Trail xs next stop p is) {i : Nat} (outside : i ∉ is) (v : A) :
    Trail (xs.set i v) next stop p is :=
  h.frame (by simp) (fun j hj => List.getElem?_set_ne (i := i) (j := j) (by
    rintro rfl
    exact outside hj))

/-- Set a fresh row to a successor of the old start, obtaining a new
trail with that row prepended. -/
theorem prepend (h : Trail xs next stop p is) {i : Nat} (v : A)
    (active : i ≠ stop) (inside : i < xs.length) (fresh : i ∉ is) (link : next v = p) :
    Trail (xs.set i v) next stop i (i :: is) := by
  refine .cons active (by simpa using inside) fresh ?_
  rw [List.getElem?_set_self inside, Option.getD_some, link]
  exact h.set fresh v

end Trail
end Engine
