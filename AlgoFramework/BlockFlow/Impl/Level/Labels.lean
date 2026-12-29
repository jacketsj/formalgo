import BlockFlow.Approx.Level.Join
import Engine.MethodGather

/-!
# Restricted label records for binary clustering

A recursion leaf returns one zero label per supplied vertex.
Merging children changes their labels by the two branches of join,
retaining only their own vertex records. The root scatters these
records into one original-size vector. No intermediate node allocates
a dense original-domain label array.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Approx.Level Finset

variable {n : ℕ}

/-- Records carried by one recursive parent. -/
abbrev Labels (n : ℕ) := List (Fin n × ℕ)

/-- Exact labels of a represented parent subset. -/
structure Labels.Rep (xs : Labels n) (A : Finset (Fin n)) (Q : Fin n → ℕ) : Prop where
  nodup : (xs.map Prod.fst).Nodup
  vertices : (xs.map Prod.fst).toFinset = A
  values : ∀ x ∈ xs, x.2 = Q x.1

/-- A completed cell has constant label zero. -/
def Labels.leaf (vs : List (Fin n)) : Labels n := vs.map fun v => (v, 0)

/-- Combine disjoint child records by the even and odd label encodings. -/
def Labels.merge (l r : Labels n) : Labels n :=
  (l.map fun x => (x.1, 2 * x.2)) ++ (r.map fun x => (x.1, 2 * x.2 + 1))

-- Sketch: The leaf preserves exactly the original vertex enumeration.
theorem Labels.leaf_rep (vs : List (Fin n)) (hn : vs.Nodup) :
    (Labels.leaf vs).Rep vs.toFinset (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Labels.leaf, List.map_map, Function.comp_def] using hn
  · simp [Labels.leaf, List.map_map, Function.comp_def]
  · intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    rfl

-- Sketch: The child key lists are disjoint, and their union covers A.
-- The encoded labels are exactly join's corresponding branch.
theorem Labels.merge_rep {l r : Labels n} {A U : Finset (Fin n)} {Q R : Fin n → ℕ}
    (hl : l.Rep (A ∩ U) Q) (hr : r.Rep (A \ U) R) :
    (Labels.merge l r).Rep A (join U Q R) := by
  have hkeys : ((Labels.merge l r).map Prod.fst) = l.map Prod.fst ++ r.map Prod.fst := by
    simp [Labels.merge, List.map_map, Function.comp_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hkeys, List.nodup_append]
    refine ⟨hl.nodup, hr.nodup, ?_⟩
    intro v hv w hw he
    subst w
    have h1 := List.mem_toFinset.mpr hv
    have h2 := List.mem_toFinset.mpr hw
    rw [hl.vertices] at h1
    rw [hr.vertices] at h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  · rw [hkeys, List.toFinset_append, hl.vertices, hr.vertices]
    ext v
    simp
    tauto
  · intro x hx
    rw [Labels.merge, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hmem : y.1 ∈ (l.map Prod.fst).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [hl.vertices] at hmem
      simp [join, (mem_inter.mp hmem).2, hl.values y hy]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hmem : y.1 ∈ (r.map Prod.fst).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      rw [hr.vertices] at hmem
      simp [join, (mem_sdiff.mp hmem).2, hr.values y hy]

-- Sketch: The two maps and concatenation preserve the total record count.
theorem Labels.merge_length (l r : Labels n) :
    (Labels.merge l r).length = l.length + r.length := by
  simp [Labels.merge]

-- Sketch: Since vertex keys are distinct and cover exactly A,
-- each represented record is charged to one parent vertex.
theorem Labels.Rep.length {xs : Labels n} {A : Finset (Fin n)} {Q : Fin n → ℕ}
    (h : xs.Rep A Q) : xs.length = A.card := by
  rw [← h.vertices, List.toFinset_card_of_nodup h.nodup, List.length_map]

/-- Write the restricted labels into one supplied indexed array. -/
def Labels.scatter (xs : Labels n) (seed : Vector ℕ n) : Vector ℕ n :=
  xs.foldl (fun a x => a.set x.1.val x.2) seed

-- Sketch: A vertex that is not a listed key is untouched.
theorem Labels.scatter_absent (xs : Labels n) (seed : Vector ℕ n) (v : Fin n)
    (hv : v ∉ xs.map Prod.fst) : (xs.scatter seed)[v.val] = seed[v.val] := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    change (Labels.scatter xs (seed.set x.1.val x.2))[v.val] = _
    rw [ih _ hv.2, Vector.getElem_set]
    simp [show x.1.val ≠ v.val from fun e => hv.1 (Fin.ext e.symm)]

-- Sketch: Induction on the duplicate-free record stream. A present
-- key receives its prescribed label; later writes affect other keys.
theorem Labels.Rep.scatter {xs : Labels n} {A : Finset (Fin n)} {Q : Fin n → ℕ}
    (h : xs.Rep A Q) (seed : Vector ℕ n) (v : Fin n) (hv : v ∈ A) :
    (xs.scatter seed)[v.val] = Q v := by
  rw [← h.vertices, List.mem_toFinset] at hv
  have hn := h.nodup
  have hq := h.values
  clear h
  induction xs generalizing seed with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    change (Labels.scatter xs (seed.set x.1.val x.2))[v.val] = _
    by_cases he : x.1 = v
    · subst v
      rw [Labels.scatter_absent _ _ _ hn.1]
      simpa using hq x (by simp)
    · apply ih
      · exact (List.mem_cons.mp hv).resolve_left (Ne.symm he)
      · exact hn.2
      · exact fun y hy => hq y (List.mem_cons_of_mem _ hy)

-- Sketch: Root coverage makes the one final scatter a full function
-- representation of the certified output partition.
theorem Labels.Rep.root_read {xs : Labels n} {Q : Fin n → ℕ} (h : xs.Rep univ Q) :
    Method.readVector (xs.scatter (Vector.replicate n 0)) = Q := by
  funext v
  exact h.scatter _ v (mem_univ v)

end BlockFlow.Impl.Level
