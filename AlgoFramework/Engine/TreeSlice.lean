import Engine.TreeComposition

/-! Selection models normalized into a filter on a shared source and a set
of additional entries. -/

namespace Engine.Tree

variable {α : Type*} {L R : α → α → Prop} {s t u v : BinaryTree α}
  {S A B extra : Set α} {P Q : α → Prop}

/-- A tree models a selection from a source, together with additional entries. -/
structure Slice (L R : α → α → Prop) (t : BinaryTree α) (S : Set α)
    (P : α → Prop) (extra : Set α) : Prop where
  model : Model L R t ({x ∈ S | P x} ∪ extra)

/-- Interpret a selection as a slice with no additional entries. -/
theorem Selection.slice (h : Selection L R P s t) (hs : Model L R s S) :
    Slice L R t S P ∅ :=
  ⟨(h.on hs).cast (by simp)⟩

/-- Combine two slices from one source, merging their filters and extras. -/
theorem UnionModel.combine (h : UnionModel L R t u v)
    (a : Slice L R t S P A) (b : Slice L R u S Q B) :
    Slice L R v S (fun x => P x ∨ Q x) (A ∪ B) := by
  refine ⟨(h.on a.model b.model).cast ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_sep_iff]
  tauto

/-- Add a model to the extra entries of a slice. -/
theorem UnionModel.addRight (h : UnionModel L R t u v)
    (a : Slice L R t S P A) (b : Model L R u B) :
    Slice L R v S P (A ∪ B) :=
  ⟨(h.on a.model b).cast (Set.union_assoc _ _ _)⟩

/-- Add a model on the left of a slice. -/
theorem UnionModel.addLeft (h : UnionModel L R t u v)
    (a : Model L R t A) (b : Slice L R u S P B) :
    Slice L R v S P (A ∪ B) := by
  refine ⟨(h.on a b.model).cast ?_⟩
  ac_rfl

/-- Interpret a slice using an equivalent filter and set of extras. -/
theorem Slice.union (h : Slice L R t S P extra) {Q : α → Prop} {A : Set α}
    (equiv : ∀ x, P x ↔ Q x) (eq : extra = A := by simp) :
    Model L R t ({x ∈ S | Q x} ∪ A) :=
  h.model.cast (by simp only [eq, equiv])

/-- Interpret a slice without extras using an equivalent filter. -/
theorem Slice.filter (h : Slice L R t S P extra) {Q : α → Prop}
    (equiv : ∀ x, P x ↔ Q x) (empty : extra = ∅ := by simp) :
    Model L R t {x ∈ S | Q x} :=
  (h.union equiv empty).cast (by simp)

/-- Interpret a slice with singleton extras as an insertion. -/
theorem Slice.insert (h : Slice L R t S P extra) {Q : α → Prop} {a : α}
    (equiv : ∀ x, P x ↔ Q x) (single : extra = {a} := by simp) :
    Model L R t (insert a {x ∈ S | Q x}) :=
  (h.union equiv single).cast (by rw [Set.union_comm, Set.singleton_union])

end Engine.Tree

