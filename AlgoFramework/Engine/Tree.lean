import Mathlib.Data.Tree.Basic
import Mathlib.Data.Set.Image

/-!
# Binary tree invariants

Relations between each node and the contents of its left and right subtrees
describe several common tree invariants. For example, taking the left
relation to be `fun x y => y < x` and the right relation to be `(· < ·)`
expresses strict search ordering. Taking both relations to be `(· ≤ ·)`
expresses min-heap ordering. The relations may also inspect distinct
components of a node value.
-/

namespace Engine.Tree

variable {α β : Type*}

/-- The set of values occurring in a tree. -/
def contents : BinaryTree α → Set α
  | .nil => ∅
  | .node x l r => insert x (contents l ∪ contents r)

@[simp] theorem contents_nil : contents (.nil : BinaryTree α) = ∅ := rfl

@[simp] theorem contents_node (x : α) (l r : BinaryTree α) :
    contents (.node x l r) = insert x (contents l ∪ contents r) := rfl

@[simp] theorem mem_contents_node {x y : α} {l r : BinaryTree α} :
    y ∈ contents (.node x l r) ↔ y = x ∨ y ∈ contents l ∨ y ∈ contents r := by
  simp [Set.mem_insert_iff]

theorem contents_left_subset (t : BinaryTree α) : contents t.left ⊆ contents t := by
  cases t with
  | nil => exact Set.Subset.rfl
  | node x l r => exact Set.subset_union_left.trans (Set.subset_insert _ _)

theorem contents_right_subset (t : BinaryTree α) : contents t.right ⊆ contents t := by
  cases t with
  | nil => exact Set.Subset.rfl
  | node x l r => exact Set.subset_union_right.trans (Set.subset_insert _ _)

theorem contents_node_mono {x : α} {l l' r r' : BinaryTree α}
    (hl : contents l' ⊆ contents l) (hr : contents r' ⊆ contents r) :
    contents (.node x l' r') ⊆ contents (.node x l r) := by
  intro y hy
  rcases mem_contents_node.mp hy with h | h | h
  · exact mem_contents_node.mpr (Or.inl h)
  · exact mem_contents_node.mpr (Or.inr (Or.inl (hl h)))
  · exact mem_contents_node.mpr (Or.inr (Or.inr (hr h)))

theorem contents_map (f : α → β) (t : BinaryTree α) :
    contents (t.map f) = f '' contents t := by
  induction t with
  | nil => simp [BinaryTree.map]
  | node x l r il ir => simp [BinaryTree.map, il, ir, Set.image_insert_eq, Set.image_union]

/-- A predicate holds at every value occurring in the tree. -/
def All (P : α → Prop) (t : BinaryTree α) : Prop :=
  ∀ x ∈ contents t, P x

@[simp] theorem all_nil (P : α → Prop) : All P (.nil : BinaryTree α) := by
  simp [All]

@[simp] theorem all_node {P : α → Prop} {x : α} {l r : BinaryTree α} :
    All P (.node x l r) ↔ P x ∧ All P l ∧ All P r := by
  constructor
  · intro h
    exact ⟨h x (mem_contents_node.mpr (Or.inl rfl)),
      fun y hy => h y (mem_contents_node.mpr (Or.inr (Or.inl hy))),
      fun y hy => h y (mem_contents_node.mpr (Or.inr (Or.inr hy)))⟩
  · rintro ⟨hx, hl, hr⟩ y hy
    rcases mem_contents_node.mp hy with rfl | hy | hy
    · exact hx
    · exact hl _ hy
    · exact hr _ hy

theorem All.of_subset {P : α → Prop} {s t : BinaryTree α}
    (h : All P t) (hs : contents s ⊆ contents t) : All P s :=
  fun x hx => h x (hs hx)

theorem All.mono {P Q : α → Prop} {t : BinaryTree α}
    (h : All P t) (hp : ∀ x, P x → Q x) : All Q t :=
  fun x hx => hp x (h x hx)

theorem all_and_iff {P Q : α → Prop} {t : BinaryTree α} :
    All (fun x => P x ∧ Q x) t ↔ All P t ∧ All Q t :=
  ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun ⟨hp, hq⟩ x hx => ⟨hp x hx, hq x hx⟩⟩

@[simp] theorem all_map_iff (P : β → Prop) (f : α → β) (t : BinaryTree α) :
    All P (t.map f) ↔ All (fun x => P (f x)) t := by
  unfold All
  rw [contents_map]
  constructor
  · intro h x hx
    exact h (f x) ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- At each node, every value in its left subtree is related to the node by
`L` and every value in its right subtree is related to the node by `R`. -/
def Valid (L R : α → α → Prop) : BinaryTree α → Prop
  | .nil => True
  | .node x l r => Valid L R l ∧ Valid L R r ∧ All (L x) l ∧ All (R x) r

variable {L R L' R' : α → α → Prop}

@[simp] theorem valid_nil (L R : α → α → Prop) : Valid L R .nil := trivial

@[simp] theorem valid_node {x : α} {l r : BinaryTree α} :
    Valid L R (.node x l r) ↔
      Valid L R l ∧ Valid L R r ∧ All (L x) l ∧ All (R x) r := Iff.rfl

theorem Valid.left {t : BinaryTree α} (h : Valid L R t) : Valid L R t.left := by
  cases t with
  | nil => exact h
  | node _ _ _ => exact h.1

theorem Valid.right {t : BinaryTree α} (h : Valid L R t) : Valid L R t.right := by
  cases t with
  | nil => exact h
  | node _ _ _ => exact h.2.1

theorem Valid.all_left {x : α} {l r : BinaryTree α}
    (h : Valid L R (.node x l r)) : All (L x) l := h.2.2.1

theorem Valid.all_right {x : α} {l r : BinaryTree α}
    (h : Valid L R (.node x l r)) : All (R x) r := h.2.2.2

/-- A valid child can replace either child when its contents are a subset
of the original child's contents. -/
theorem Valid.replace_left {x : α} {l l' r : BinaryTree α}
    (h : Valid L R (.node x l r)) (hl : Valid L R l')
    (hs : contents l' ⊆ contents l) : Valid L R (.node x l' r) :=
  valid_node.mpr ⟨hl, h.right, h.all_left.of_subset hs, h.all_right⟩

theorem Valid.replace_right {x : α} {l r r' : BinaryTree α}
    (h : Valid L R (.node x l r)) (hr : Valid L R r')
    (hs : contents r' ⊆ contents r) : Valid L R (.node x l r') :=
  valid_node.mpr ⟨h.left, hr, h.all_left, h.all_right.of_subset hs⟩

/-- A relational invariant implies any invariant with weaker relations. -/
theorem Valid.mono {t : BinaryTree α} (h : Valid L R t)
    (hL : ∀ x y, L x y → L' x y) (hR : ∀ x y, R x y → R' x y) :
    Valid L' R' t := by
  induction t with
  | nil => exact valid_nil _ _
  | node x l r il ir =>
    exact valid_node.mpr ⟨il h.left, ir h.right,
      h.all_left.mono (hL x), h.all_right.mono (hR x)⟩

theorem Valid.and {t : BinaryTree α} (h : Valid L R t) (h' : Valid L' R' t) :
    Valid (fun x y => L x y ∧ L' x y) (fun x y => R x y ∧ R' x y) t := by
  induction t with
  | nil => exact valid_nil _ _
  | node x l r il ir =>
    exact valid_node.mpr ⟨il h.left h'.left, ir h.right h'.right,
      all_and_iff.mpr ⟨h.all_left, h'.all_left⟩,
      all_and_iff.mpr ⟨h.all_right, h'.all_right⟩⟩

theorem valid_and_iff {t : BinaryTree α} :
    Valid (fun x y => L x y ∧ L' x y) (fun x y => R x y ∧ R' x y) t ↔
      Valid L R t ∧ Valid L' R' t :=
  ⟨fun h => ⟨h.mono (fun _ _ h => h.1) (fun _ _ h => h.1),
      h.mono (fun _ _ h => h.2) (fun _ _ h => h.2)⟩,
    fun ⟨h, h'⟩ => h.and h'⟩

/-- A node map that preserves each relation transports the invariant. -/
theorem Valid.map {S T : β → β → Prop} {t : BinaryTree α}
    (h : Valid L R t) (f : α → β)
    (hL : ∀ x y, L x y → S (f x) (f y))
    (hR : ∀ x y, R x y → T (f x) (f y)) : Valid S T (t.map f) := by
  induction t with
  | nil => exact valid_nil _ _
  | node x l r il ir =>
    exact valid_node.mpr ⟨il h.left, ir h.right,
      (all_map_iff _ _ _).mpr (h.all_left.mono (hL x)),
      (all_map_iff _ _ _).mpr (h.all_right.mono (hR x))⟩

/-! ## Height and size -/

theorem height_left_lt (x : α) (l r : BinaryTree α) :
    l.height < (BinaryTree.node x l r).height :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem height_right_lt (x : α) (l r : BinaryTree α) :
    r.height < (BinaryTree.node x l r).height :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem height_left_le (t : BinaryTree α) : t.left.height ≤ t.height := by
  cases t with
  | nil => exact Nat.le_refl _
  | node x l r => exact Nat.le_of_lt (height_left_lt x l r)

theorem height_right_le (t : BinaryTree α) : t.right.height ≤ t.height := by
  cases t with
  | nil => exact Nat.le_refl _
  | node x l r => exact Nat.le_of_lt (height_right_lt x l r)

theorem height_node_le {x : α} {l r : BinaryTree α} {h : ℕ}
    (hl : l.height ≤ h) (hr : r.height ≤ h) :
    (BinaryTree.node x l r).height ≤ h + 1 :=
  Nat.succ_le_succ (Nat.max_le.mpr ⟨hl, hr⟩)

@[simp] theorem height_map (f : α → β) (t : BinaryTree α) :
    (t.map f).height = t.height := by
  induction t <;> simp [BinaryTree.map, *]

@[simp] theorem numNodes_map (f : α → β) (t : BinaryTree α) :
    (t.map f).numNodes = t.numNodes := by
  induction t <;> simp [BinaryTree.map, *]

/-- A binary tree of height `h` has at most `2^h` leaves. -/
theorem numLeaves_le_two_pow_height (t : BinaryTree α) :
    t.numLeaves ≤ 2 ^ t.height := by
  induction t with
  | nil => simp
  | node x l r il ir =>
    have hl : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    simpa [Nat.pow_succ, Nat.mul_two] using Nat.add_le_add (il.trans hl) (ir.trans hr)

theorem numNodes_add_one_le_two_pow_height (t : BinaryTree α) :
    t.numNodes + 1 ≤ 2 ^ t.height := by
  rw [← BinaryTree.numLeaves_eq_numNodes_succ]
  exact numLeaves_le_two_pow_height t

end Engine.Tree
