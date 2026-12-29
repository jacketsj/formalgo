import Engine.TreeModel

/-! The union of two represented sets, independent of the algorithm
used to build it. The node rules work in either order and on either
child, carrying the relational bound and the height estimate together. -/
namespace Engine.Tree

variable {α : Type*}

structure UnionModel (L R : α → α → Prop) (s t u : BinaryTree α) : Prop where
  model : Model L R u (contents s ∪ contents t)
  height : u.height ≤ s.height + t.height

namespace UnionModel
variable {L R : α → α → Prop} {s t u : BinaryTree α}

theorem nil_left (h : Valid L R t) : UnionModel L R .nil t t :=
  ⟨h.model.cast (by simp), by simp⟩

theorem nil_right (h : Valid L R s) : UnionModel L R s .nil s :=
  ⟨h.model.cast (by simp), by simp⟩

theorem comm (h : UnionModel L R s t u) : UnionModel L R t s u :=
  ⟨h.model.cast (Set.union_comm _ _), by simpa [Nat.add_comm] using h.height⟩

theorem all_iff (h : UnionModel L R s t u) {P : α → Prop} :
    All P u ↔ All P s ∧ All P t :=
  all_union_iff h.model.eq

theorem all (h : UnionModel L R s t u) {P : α → Prop}
    (hs : All P s) (ht : All P t) : All P u :=
  h.all_iff.mpr ⟨hs, ht⟩

theorem node_left {x : α} {l r : BinaryTree α}
    (h : UnionModel L R r t u) (hv : Valid L R (.node x l r))
    (ht : All (R x) t) :
    UnionModel L R (.node x l r) t (.node x l u) := by
  refine ⟨⟨valid_node.mpr
    ⟨hv.left, h.model.valid, hv.all_left, h.all hv.all_right ht⟩, ?_⟩, ?_⟩
  · simp [h.model.eq, Set.union_assoc, Set.insert_union]
  · have hh := h.height
    simp only [BinaryTree.height]
    omega

theorem node_left_other {x : α} {l r : BinaryTree α}
    (h : UnionModel L R l t u) (hv : Valid L R (.node x l r))
    (ht : All (L x) t) :
    UnionModel L R (.node x l r) t (.node x u r) := by
  refine ⟨⟨valid_node.mpr
    ⟨h.model.valid, hv.right, h.all hv.all_left ht, hv.all_right⟩, ?_⟩, ?_⟩
  · simp [h.model.eq, Set.union_assoc, Set.union_comm]
  · have hh := h.height
    simp only [BinaryTree.height]
    omega

theorem node_right {x : α} {l r : BinaryTree α}
    (h : UnionModel L R s l u) (hv : Valid L R (.node x l r))
    (hs : All (L x) s) :
    UnionModel L R s (.node x l r) (.node x u r) :=
  (h.comm.node_left_other hv hs).comm

theorem node_right_other {x : α} {l r : BinaryTree α}
    (h : UnionModel L R s r u) (hv : Valid L R (.node x l r))
    (hs : All (R x) s) :
    UnionModel L R s (.node x l r) (.node x l u) :=
  (h.comm.node_left hv hs).comm

end UnionModel
end Engine.Tree
