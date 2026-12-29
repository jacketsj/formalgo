import Engine.TreeSelection
import Engine.TreeUnion
import Engine.TreeCount

/-! Selection and union compose at the level of abstract set models,
independently of the algorithms that construct the trees. -/

namespace Engine.Tree

variable {α β : Type*} {L R : α → α → Prop} {L' R' : β → β → Prop}
  {P : α → Prop} {Q : β → Prop} {D : α → β → Prop}
  {s t : BinaryTree α} {S T : Set α}

/-- A singleton is valid for any relations on the children. -/
theorem Model.one (L R : α → α → Prop) (a : α) :
    Model L R (.node a .nil .nil) {a} := ⟨by simp, by simp⟩

/-- Interpret a selection using the source's abstract set. -/
theorem Selection.on (h : Selection L R P s t) (hs : Model L R s S) :
    Model L R t {x ∈ S | P x} :=
  h.model.cast (by rw [hs.eq])

/-- Interpret a union using the abstract sets of both sources. -/
theorem UnionModel.on {u : BinaryTree α} (h : UnionModel L R s t u)
    (hs : Model L R s S) (ht : Model L R t T) : Model L R u (S ∪ T) :=
  h.model.cast (by rw [hs.eq, ht.eq])

/-- Selections whose predicates imply a cross relation satisfy that
relation throughout their resulting trees. -/
theorem Selection.across {u v : BinaryTree β} (h : Selection L R P s t)
    (k : Selection L' R' Q u v) (rel : ∀ x y, P x → Q y → D x y) : Across D t v :=
  fun x hx y hy => rel x y (h.all x hx) (k.all y hy)

/-- Combining two selections from the same source realizes disjunction. -/
theorem Selection.union {Q : α → Prop} {u v : BinaryTree α} (h : Selection L R P s t)
    (k : Selection L R Q s u) (join : UnionModel L R t u v) :
    Model L R v {x ∈ contents s | P x ∨ Q x} := by
  refine (join.on h.model k.model).cast ?_
  ext x
  simp only [Set.mem_union, Set.mem_sep_iff]
  exact and_or_left.symm

/-- Complementary selections reconstruct exactly the original contents. -/
theorem Selection.partition {u v : BinaryTree α} (h : Selection L R P s t)
    (k : Selection L R (fun x => ¬ P x) s u) (join : UnionModel L R t u v) :
    Model L R v (contents s) :=
  (join.on h.model k.model).cast (Set.sep_partition _ _)

end Engine.Tree
