import BlockFlow.Gen.Shortcut.Store.Adjacency

/-!
# Lazy incidence-stack cleanup

When selecting an incoming or outgoing record, inspect and drop dead
handles at the front of the stack until a live handle or the empty list
is found. The cleanup returns its exact number of skipped handles.
No live handle is dropped; the same selected live record can be marked
dead by a subsequent pairing without searching either endpoint stack.
-/

namespace BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V]

/-- Remove only the dead prefix of a stack, counting each skipped handle. -/
def trimDead (s : SlotTable V) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | i :: rest => match s.get i with
    | none => let r := trimDead s rest; (r.1, r.2 + 1)
    | some _ => (i :: rest, 0)

/-- Cleanup specification: an exact removed dead prefix, and a live head
on the remaining suffix if it is nonempty. -/
structure TrimSpec (s : SlotTable V) (xs : List ℕ) (ys : List ℕ) (k : ℕ) : Prop where
  removed : ∃ pre, xs = pre ++ ys ∧ pre.length = k ∧ ∀ i ∈ pre, s.get i = none
  head_live : ∀ i rest, ys = i :: rest → ∃ a, s.get i = some a

-- Sketch: Inspect the head slot. A live record stops the cleanup immediately;
-- a dead record extends the removed prefix by one. Induct on the stack.
omit [DecidableEq V] in
theorem trimDead_spec (s : SlotTable V) (xs : List ℕ) :
    TrimSpec s xs (trimDead s xs).1 (trimDead s xs).2 := by
  induction xs with
  | nil => exact ⟨⟨[], rfl, rfl, by simp⟩, by intro i r h; cases h⟩
  | cons i rest ih =>
    cases he : s.get i with
    | none =>
      simp only [trimDead, he]
      obtain ⟨pre, hp, hk, hd⟩ := ih.removed
      refine ⟨⟨i :: pre, congrArg (List.cons i) hp, by simp [hk], ?_⟩, ih.head_live⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact he
      · exact hd j hj
    | some a =>
      simp only [trimDead, he]
      refine ⟨⟨[], rfl, rfl, by simp⟩, ?_⟩
      intro j tail h
      cases h
      exact ⟨a, he⟩

namespace TrimSpec

variable {s : SlotTable V} {xs ys : List ℕ} {k : ℕ} (h : TrimSpec s xs ys k)

include h

-- Sketch: The retained suffix is a sublist of the original stack.
omit [DecidableEq V] in
theorem subset : ∀ i ∈ ys, i ∈ xs := by
  obtain ⟨pre, rfl, _, _⟩ := h.removed
  intro i hi
  exact List.mem_append.mpr (Or.inr hi)

-- Sketch: Every removed handle is dead, so no present live handle can be in
-- the removed prefix. Thus membership of live handles is unchanged.
omit [DecidableEq V] in
theorem live_mem_iff {i : ℕ} {a : Arc V} (hi : s.get i = some a) : i ∈ ys ↔ i ∈ xs := by
  refine ⟨h.subset i, ?_⟩
  obtain ⟨pre, he, _, hd⟩ := h.removed
  intro hm
  rw [he, List.mem_append] at hm
  rcases hm with hp | hv
  · rw [hd i hp] at hi
    contradiction
  · exact hv

-- Sketch: Dropping a prefix preserves uniqueness of the remaining handles.
omit [DecidableEq V] in
theorem nodup (hn : xs.Nodup) : ys.Nodup := by
  obtain ⟨pre, rfl, _, _⟩ := h.removed
  exact (List.nodup_append.mp hn).2.1

-- Sketch: The count is the removed prefix's length.
omit [DecidableEq V] in
theorem length_eq : ys.length + k = xs.length := by
  obtain ⟨pre, he, hk, _⟩ := h.removed
  rw [he, List.length_append, hk, add_comm]

end TrimSpec

namespace ArcStore

/-- Replace one incidence stack. The slot table and live-degree table are shared. -/
def replaceAdj (s : ArcStore V) (dir : Bool) (v : V) (xs : List ℕ) : ArcStore V :=
  { s with adj := Function.update s.adj dir (Function.update (s.adj dir) v xs) }

-- Sketch: Reading the modified stack returns its replacement.
theorem replaceAdj_here (s : ArcStore V) (dir : Bool) (v : V) (xs : List ℕ) :
    (s.replaceAdj dir v xs).adj dir v = xs := by simp [replaceAdj]

-- Sketch: A different direction or vertex reads the unmodified stack.
theorem replaceAdj_other (s : ArcStore V) {dir dir' : Bool} {v v' : V} (xs : List ℕ)
    (h : dir' ≠ dir ∨ v' ≠ v) : (s.replaceAdj dir v xs).adj dir' v' = s.adj dir' v' := by
  rcases h with hd | hv
  · simp [replaceAdj, Function.update_of_ne hd]
  · by_cases hd : dir' = dir
    · subst dir'; simp [replaceAdj, Function.update_of_ne hv]
    · simp [replaceAdj, Function.update_of_ne hd]

/-- Clean one stack by inspecting only its dead prefix. -/
def trimAdj (s : ArcStore V) (dir : Bool) (v : V) : ArcStore V :=
  s.replaceAdj dir v (trimDead s.slots (s.adj dir v)).1

/-- Number of stale handles removed by this cleanup. -/
def skipped (s : ArcStore V) (dir : Bool) (v : V) : ℕ := (trimDead s.slots (s.adj dir v)).2

-- Sketch: Stack cleanup leaves the handle table, view, and degree table
-- unchanged. Membership of live handles and uniqueness are preserved,
-- and the shortened stack retains the allocation-range bounds.
theorem valid_trimAdj {s : ArcStore V} (h : s.Valid) (dir : Bool) (v : V) : (s.trimAdj dir v).Valid := by
  have hs := trimDead_spec s.slots (s.adj dir v)
  let ys := (trimDead s.slots (s.adj dir v)).1
  constructor
  · intro d w i hi
    by_cases hd : d = dir ∧ w = v
    · obtain ⟨rfl, rfl⟩ := hd
      rw [trimAdj, replaceAdj_here] at hi
      exact h.stack_bounds _ _ _ (hs.subset _ hi)
    · have hn : d ≠ dir ∨ w ≠ v := by tauto
      rw [trimAdj, replaceAdj_other _ _ hn] at hi
      exact h.stack_bounds _ _ _ hi
  · intro d w
    by_cases hd : d = dir ∧ w = v
    · obtain ⟨rfl, rfl⟩ := hd
      rw [trimAdj, replaceAdj_here]
      exact hs.nodup (h.stack_nodup _ _)
    · have hn : d ≠ dir ∨ w ≠ v := by tauto
      rw [trimAdj, replaceAdj_other _ _ hn]
      exact h.stack_nodup _ _
  · intro i hi a ha d w
    by_cases hd : d = dir ∧ w = v
    · obtain ⟨rfl, rfl⟩ := hd
      rw [trimAdj, replaceAdj_here]
      exact (hs.live_mem_iff ha).trans (h.coverage _ hi _ ha _ _)
    · have hn : d ≠ dir ∨ w ≠ v := by tauto
      rw [trimAdj, replaceAdj_other _ _ hn]
      exact h.coverage _ hi _ ha _ _
  · exact h.degrees_eq

/-- Head lookup on a cleaned incidence stack. -/
def headRecord (s : ArcStore V) (dir : Bool) (v : V) : Option (ℕ × Arc V) :=
  (s.adj dir v).head?.bind (fun i => (s.slots.get i).map fun a => (i, a))

-- Sketch: If a head lookup succeeds, its handle belongs to the stack and
-- is live, so coverage identifies its endpoint and range.
theorem headRecord_spec {s : ArcStore V} (h : s.Valid) {dir : Bool} {v : V} {i : ℕ} {a : Arc V}
    (hr : s.headRecord dir v = some (i, a)) : i < s.slots.next ∧ s.slots.get i = some a ∧ a.endpoint dir = v := by
  unfold headRecord at hr
  cases he : s.adj dir v with
  | nil => simp [he] at hr
  | cons j tail =>
    simp only [he, List.head?_cons] at hr
    change (s.slots.get j).map (fun x => (j, x)) = some (i, a) at hr
    cases hv : s.slots.get j with
    | none => simp [hv] at hr
    | some b =>
      simp [hv] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hmem : j ∈ s.adj dir v := by rw [he]; simp
      have hi := h.stack_bounds dir v j hmem
      exact ⟨hi, hv, (h.coverage j hi b hv dir v).mp hmem⟩

-- Sketch: A cleaned nonempty stack has a live head. If that stack's lookup
-- is none, the stack is empty; coverage then excludes any live incidence
-- in the requested direction.
theorem trimAdj_head_none {s : ArcStore V} (h : s.Valid) (dir : Bool) (v : V)
    (hn : (s.trimAdj dir v).headRecord dir v = none) :
    ∀ a ∈ s.view, a.endpoint dir ≠ v := by
  have hs := trimDead_spec s.slots (s.adj dir v)
  have he : (trimDead s.slots (s.adj dir v)).1 = [] := by
    cases heq : (trimDead s.slots (s.adj dir v)).1 with
    | nil => rfl
    | cons i rest =>
      obtain ⟨a, ha⟩ := hs.head_live i rest heq
      unfold headRecord at hn
      rw [trimAdj, replaceAdj_here, heq] at hn
      change (some i).bind _ = none at hn
      simp [replaceAdj, ha] at hn
  intro a ha hv
  obtain ⟨i, hi, hi'⟩ := (SlotTable.mem_view s.slots a).mp ha
  have hmem := (h.coverage i hi a hi' dir v).mpr hv
  have hp := (hs.live_mem_iff hi').mpr hmem
  simp [he] at hp

end ArcStore
end BlockFlow.Gen.Shortcut
