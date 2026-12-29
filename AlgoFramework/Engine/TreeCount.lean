import Engine.TreeModel
import Mathlib.Data.List.Perm.Subperm

/-! Compare node counts using only list inclusion. Cardinality identities
for sets, with their extra arithmetic dependencies, live in TreeSize. -/
namespace Engine.Tree

variable {α : Type*} {L R : α → α → Prop} {s t : BinaryTree α} {A B : Set α}

/-- The two regions at each node exclude the node itself and are disjoint. -/
structure Separated (L R : α → α → Prop) : Prop where
  left : ∀ x, ¬ L x x
  right : ∀ x, ¬ R x x
  apart : ∀ x y, L x y → R x y → False

/-- A mathematical enumeration, independent of any traversal order
chosen by an implementation. -/
def labels : BinaryTree α → List α
  | .nil => []
  | .node x l r => x :: (labels l ++ labels r)

theorem labels_length (t : BinaryTree α) : (labels t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node x l r il ir => simp [labels, il, ir, BinaryTree.numNodes, Nat.add_assoc]

theorem mem_labels {x : α} : x ∈ labels t ↔ x ∈ contents t := by
  induction t with
  | nil => simp [labels]
  | node y l r il ir => simp [labels, il, ir]

theorem Valid.nodup (h : Valid L R t) (sep : Separated L R) : (labels t).Nodup := by
  induction t with
  | nil => exact List.nodup_nil
  | node x l r il ir =>
    rw [labels, List.nodup_cons, List.mem_append, List.nodup_append]
    refine ⟨?_, il h.left, ir h.right, ?_⟩
    · rintro (hl | hr)
      · exact sep.left x (h.all_left x (mem_labels.mp hl))
      · exact sep.right x (h.all_right x (mem_labels.mp hr))
    · rintro y hl _ hr rfl
      exact sep.apart x _ (h.all_left _ (mem_labels.mp hl)) (h.all_right _ (mem_labels.mp hr))

namespace Model

theorem nodes_le_list (h : Model L R t A) (sep : Separated L R) (xs : List α)
    (sub : ∀ a ∈ A, a ∈ xs) : t.numNodes ≤ xs.length := by
  rw [← labels_length]
  exact ((h.valid.nodup sep).subperm (fun a ha => sub a (h.mem.mp (mem_labels.mp ha)))).length_le

theorem nodes_le (h : Model L R t A) (prev : Model L R s B)
    (sep : Separated L R) (sub : A ⊆ B) : t.numNodes ≤ s.numNodes := by
  rw [← labels_length s]
  exact h.nodes_le_list sep _ fun _ ha => mem_labels.mpr (prev.mem.mpr (sub ha))

theorem nodes_le_insert (h : Model L R t A) (prev : Model L R s B)
    (sep : Separated L R) {x : α} (sub : A ⊆ insert x B) :
    t.numNodes ≤ s.numNodes + 1 := by
  rw [← labels_length s, ← List.length_cons (a := x)]
  apply h.nodes_le_list sep
  intro a ha
  exact List.mem_cons.mpr ((sub ha).imp_right fun hb => mem_labels.mpr (prev.mem.mpr hb))

end Model
end Engine.Tree
