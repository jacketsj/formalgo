import Engine.TreeCount
import Mathlib.Data.Set.Card

/-! A size bound can be proved about abstract sets. Local separation
of a value from its children, and of the two children from each other,
is enough to relate cardinality to the number of nodes. -/
namespace Engine.Tree

variable {α : Type*} {L R : α → α → Prop} {s t : BinaryTree α} {A B : Set α}

theorem contents_finite (t : BinaryTree α) : (contents t).Finite := by
  induction t with
  | nil => exact Set.finite_empty
  | node x _ _ il ir => exact (il.union ir).insert x

theorem Valid.nodes_eq_card (h : Valid L R t) (sep : Separated L R) :
    t.numNodes = (contents t).ncard := by
  induction t with
  | nil => simp
  | node x l r il ir =>
    have fresh : x ∉ contents l ∪ contents r := by
      rintro (hl | hr)
      · exact sep.left x (h.all_left x hl)
      · exact sep.right x (h.all_right x hr)
    have apart : Disjoint (contents l) (contents r) :=
      Set.disjoint_left.mpr fun y hl hr => sep.apart x y (h.all_left y hl) (h.all_right y hr)
    have fl := contents_finite l
    have fr := contents_finite r
    rw [contents_node, Set.ncard_insert_of_notMem fresh (fl.union fr),
      Set.ncard_union_eq apart fl fr, ← il h.left, ← ir h.right]
    simp [BinaryTree.numNodes, Nat.add_assoc]

namespace Model

theorem finite (h : Model L R t A) : A.Finite := h.eq ▸ contents_finite t

theorem nodes_eq_card (h : Model L R t A) (sep : Separated L R) :
    t.numNodes = A.ncard := by rw [h.valid.nodes_eq_card sep, h.eq]

end Model
end Engine.Tree
