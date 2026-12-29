import Engine.TreeComposition

/-! Observations and cross-tree relations compose with finite tree
selection and union. -/

namespace Engine.Tree

variable {α β : Type*} {P : α → Prop} {Q : β → Prop} {D : α → β → Prop}

/-- A property of the root extends to every entry when each child
relation implies it. There is no need to open the representation. -/
theorem Valid.all_of_root {a : α} {l r : BinaryTree α} (h : Valid L R (.node a l r))
    {P : α → Prop} (root : P a) (left : ∀ b, L a b → P b) (right : ∀ b, R a b → P b) :
    All P (.node a l r) :=
  all_node.mpr ⟨root, h.all_left.mono left, h.all_right.mono right⟩

/-- Disjoint regions can be witnessed by any strictly ordered projection. -/
theorem Separated.by_key [Preorder β] (key : α → β)
    (left : ∀ a b, L a b → key b < key a) (right : ∀ a b, R a b → key a < key b) :
    Separated L R :=
  ⟨fun a h => lt_irrefl _ (left a a h), fun a h => lt_irrefl _ (right a a h),
    fun a b h k => lt_asymm (left a b h) (right a b k)⟩

/-- Combine independent predicate bounds into a cross-tree relation. -/
theorem All.combineAcross {s : BinaryTree α} {t : BinaryTree β}
    (h : All P s) (k : All Q t) (combine : ∀ x y, P x → Q y → D x y) :
    Across D s t :=
  fun x hx y hy => combine x y (h x hx) (k y hy)

/-- Give the goal's relation after the bounds have been chosen. The
strict implicit lets `apply` recover the relation before unfolding the
universal quantifiers in `Across`. -/
theorem Across.of_all {s : BinaryTree α} {t : BinaryTree β}
    (h : All P s) (k : All Q t) ⦃D : α → β → Prop⦄
    (combine : ∀ x y, P x → Q y → D x y) : Across D s t :=
  h.combineAcross k combine

/-- The singleton tree satisfies the predicate of its sole value. -/
theorem All.one (x : α) (h : P x) : All P (.node x .nil .nil) := by
  simp [h]

/-- With a singleton on the right the second predicate is unnecessary. -/
theorem Across.one_right {s : BinaryTree α} {y : β}
    (h : All P s) ⦃D : α → β → Prop⦄
    (rel : ∀ x, P x → D x y) : Across D s (.node y .nil .nil) := by
  intro x hx b hb
  have : b = y := by simpa using hb
  subst b
  exact rel x (h x hx)

/-- With a singleton on the left the first predicate is unnecessary. -/
theorem Across.one_left {t : BinaryTree β} {x : α}
    (h : All Q t) ⦃D : α → β → Prop⦄
    (rel : ∀ y, Q y → D x y) : Across D (.node x .nil .nil) t := by
  intro a ha y hy
  have : a = x := by simpa using ha
  subst a
  exact rel y (h y hy)

/-- A union on the left retains the cross relation of its two operands. -/
theorem UnionModel.across_left {L R : α → α → Prop} {s t u : BinaryTree α}
    {v : BinaryTree β} (h : UnionModel L R s t u)
    (hs : Across D s v) (ht : Across D t v) : Across D u v :=
  (across_union_left_iff h.model.eq).mpr ⟨hs, ht⟩

/-- A union on the right retains the cross relation of its two operands. -/
theorem UnionModel.across_right {L R : β → β → Prop} {s t u : BinaryTree β}
    {v : BinaryTree α} (h : UnionModel L R s t u)
    (hs : Across D v s) (ht : Across D v t) : Across D v u :=
  (across_union_right_iff h.model.eq).mpr ⟨hs, ht⟩

/-- Restrict the left side of a cross relation to a selection. -/
theorem Selection.across_left {L R : α → α → Prop} {s t : BinaryTree α}
    {u : BinaryTree β} (h : Selection L R P s t)
    (hs : Across D s u) : Across D t u :=
  hs.of_subset_left h.subset

/-- Restrict the right side of a cross relation to a selection. -/
theorem Selection.across_right {L R : β → β → Prop} {s : BinaryTree α}
    {t u : BinaryTree β} (h : Selection L R Q t u)
    (hs : Across D s t) : Across D s u :=
  hs.of_subset_right h.subset

/-- A tree is occupied exactly when it has a root. -/
def occupied : BinaryTree α → Bool
  | .nil => false
  | .node _ _ _ => true

@[simp] theorem occupied_nil : occupied (.nil : BinaryTree α) = false := rfl

@[simp] theorem occupied_node (x : α) (l r : BinaryTree α) :
    occupied (.node x l r) = true := rfl

/-- Occupancy observes nonemptiness of the abstract set. -/
theorem Model.occupied_iff {L R : α → α → Prop} {t : BinaryTree α} {S : Set α}
    (h : Model L R t S) : occupied t = true ↔ S.Nonempty := by
  rw [← h.eq]
  cases t with
  | nil => simp
  | node x l r =>
    exact ⟨fun _ => ⟨x, mem_contents_node.mpr (Or.inl rfl)⟩, fun _ => rfl⟩

/-- The Boolean observation agrees with deciding abstract nonemptiness. -/
theorem Model.occupied_eq {L R : α → α → Prop} {t : BinaryTree α} {S : Set α}
    [Decidable S.Nonempty] (h : Model L R t S) :
    occupied t = decide S.Nonempty := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact h.occupied_iff

end Engine.Tree

