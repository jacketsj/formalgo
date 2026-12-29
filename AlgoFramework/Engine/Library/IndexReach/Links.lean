import Engine.Library.IndexReach.Rows

/-!
# Correctness of the flat link construction

Pointer i+1 denotes record i and zero ends a row. Appending a new
edge changes one vertex head and a fresh next slot. Each old chain
therefore still decodes to precisely its old suffix.
-/

namespace Engine.Library.IndexReach.Network

open Engine.Library.Frontier

/-- Decode a linked row, without traversing it in the implementation. -/
def Follows (next : List Nat) : Nat → List Nat → Prop
  | p, [] => p = 0
  | p, i :: l => p = i + 1 ∧ Follows next (next.getD i 0) l

-- Sketch: A link outside the path cannot influence any next read.
theorem Follows.set_other {next : List Nat} {p k : Nat} {l : List Nat}
    (h : Follows next p l) (hk : k ∉ l) (v : Nat) :
    Follows (next.set k v) p l := by
  induction l generalizing p with
  | nil => exact h
  | cons i l ih =>
    rw [Follows] at h ⊢
    have hn : k ≠ i := fun he => hk (by simp [he])
    have he : (next.set k v).getD i 0 = next.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, hn]
    rw [he]
    exact ⟨h.1, ih h.2 (fun hm => hk (by simp [hm]))⟩

variable (g : Network)

/-- Each vertex points to its reversed outgoing prefix. -/
structure Built (k : Nat) (a : Links) : Prop where
  first : a.1.length = g.n
  next : a.2.length = g.m
  chain : ∀ u, u < g.n → Follows a.2 (a.1.getD u 0) (g.outgoing k u)

-- Sketch: Initially every pointer and every prefix is empty.
theorem built_zero : g.Built 0 g.vacant := by
  refine ⟨by simp [vacant], by simp [vacant], ?_⟩
  intro u hu
  simp [outgoing, Follows, vacant, List.getD_eq_getElem?_getD, hu]

-- Sketch: At the edited vertex, follow one freshly initialized
-- pointer, then the old chain. Other vertices are unchanged.
theorem built_succ {k : Nat} {a : Links} (ha : g.Built k a) (hk : k < g.m) :
    g.Built (k+1) (g.link a k) := by
  refine ⟨by simp [link, ha.first], by simp [link, ha.next], ?_⟩
  intro u hu
  have ho := (ha.chain u hu).set_other
    (k := k) (by simp [mem_outgoing]) (a.1.getD (g.tail k) 0)
  rw [outgoing_succ]
  by_cases he : g.tail k = u
  · subst u
    have hs : g.tail k < a.1.length := ha.first.symm ▸ hu
    have ht : k < a.2.length := ha.next.symm ▸ hk
    simp only [link, ↓reduceIte, Follows, List.getD_eq_getElem?_getD, List.getElem?_set,
      hs, ht, Option.getD_some, true_and]
    simpa only [List.getD_eq_getElem?_getD] using ho
  · rw [if_neg he]
    simpa only [link, List.getD_eq_getElem?_getD, List.getElem?_set, he, ↓reduceIte] using ho

-- Sketch: The range fold visits the successive unused slots.
theorem built_prefix (k : Nat) (hk : k ≤ g.m) :
    g.Built k ((List.range k).foldl g.link g.vacant) := by
  induction k with
  | zero => exact g.built_zero
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    exact g.built_succ (ih (by omega)) hk

-- Sketch: Read through the final prefix invariant.
theorem follows_row (u : Nat) (hu : u < g.n) :
    Follows g.build.2 (g.build.1.getD u 0) (row g.rows u) := by
  rw [g.row_eq _ hu]
  exact (g.built_prefix g.m le_rfl).chain u hu

end Engine.Library.IndexReach.Network
