import Engine.TreeSelection

/-! Binary tree partitions into complementary selections. -/
namespace Engine.Tree

variable {α : Type*}

/-- Two valid representations of complementary parts of the original tree,
each with height bounded by the original tree. -/
structure Partition (L R : α → α → Prop) (P : α → Prop)
    (s : BinaryTree α) (z : BinaryTree α × BinaryTree α) : Prop where
  first : Selection L R P s z.1
  second : Selection L R (fun x => ¬ P x) s z.2

namespace Partition

variable {L R Q : α → α → Prop} {P : α → Prop}
  {s l r : BinaryTree α} {x : α} {z : BinaryTree α × BinaryTree α}

theorem nil (L R : α → α → Prop) (P : α → Prop) :
    Partition L R P .nil (.nil, .nil) :=
  ⟨Selection.nil L R P, Selection.nil L R _⟩

/-- If the root and its left subtree satisfy the predicate, retain them
with the first selection of the right subtree. -/
theorem keep_left (h : Partition L R P r z)
    (hv : Valid L R (.node x l r)) (hx : P x) (left : ∀ y, L x y → P y) :
    Partition L R P (.node x l r) (.node x l z.1, z.2) :=
  ⟨h.first.keep_left hv hx (fun y hy => left y (hv.all_left y hy)),
    h.second.omit_left (fun hn => hn hx) (fun y hy hn => hn (left y (hv.all_left y hy)))⟩

/-- If the root and its right subtree fail the predicate, retain them
with the second selection of the left subtree. -/
theorem keep_right (h : Partition L R P l z)
    (hv : Valid L R (.node x l r)) (hx : ¬ P x) (right : ∀ y, R x y → ¬ P y) :
    Partition L R P (.node x l r) (z.1, .node x z.2 r) :=
  ⟨h.first.omit_right hx (fun y hy => right y (hv.all_right y hy)),
    h.second.keep_right hv hx (fun y hy => right y (hv.all_right y hy))⟩

theorem heights (h : Partition L R P s z) :
    max z.1.height z.2.height ≤ s.height :=
  Nat.max_le.mpr ⟨h.first.height, h.second.height⟩

/-- A relation that holds between complementary predicate classes
holds across the two output trees. -/
theorem across (h : Partition L R P s z) (imp : ∀ a b, P a → ¬ P b → Q a b) :
    Across Q z.1 z.2 :=
  fun a ha b hb => imp a b (h.first.all a ha) (h.second.all b hb)

/-- Exchanging the two selections partitions by the complementary predicate. -/
theorem complement (h : Partition L R P s z) :
    Partition L R (fun x => ¬ P x) s (z.2, z.1) :=
  ⟨h.second, h.first.congr (fun _ _ => Classical.not_not.symm)⟩

end Partition
end Engine.Tree

