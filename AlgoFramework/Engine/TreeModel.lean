import Engine.Separation

/-! Abstract sets of tree values and local structural invariants. -/

namespace Set

variable {α : Type*} {s t : Set α} {P Q : α → Prop} {a : α}

/-- Selection commutes with insertion of a value satisfying the predicate. -/
@[simp] theorem sep_insert_of_pos (h : P a) :
    {x ∈ insert a s | P x} = insert a {x ∈ s | P x} :=
  insert_inter_of_mem (show a ∈ {x | P x} from h)

/-- A value failing the predicate contributes nothing to a selection. -/
@[simp] theorem sep_insert_of_neg (h : ¬ P a) :
    {x ∈ insert a s | P x} = {x ∈ s | P x} :=
  insert_inter_of_notMem (show a ∉ {x | P x} from h)

/-- The explicit set-union form of `Set.sep_union` also matches direct rewrites. -/
theorem sep_union_eq (s t : Set α) (P : α → Prop) :
    {x ∈ s ∪ t | P x} = {x ∈ s | P x} ∪ {x ∈ t | P x} :=
  Set.sep_union

/-- Select from a larger set while weakening the predicate. -/
theorem sep_mono (h : s ⊆ t) (imp : ∀ x ∈ s, P x → Q x) :
    {x ∈ s | P x} ⊆ {x ∈ t | Q x} :=
  fun x hx => ⟨h hx.1, imp x hx.1 hx.2⟩

/-- Selection by two successive predicates is their conjunction. -/
theorem sep_sep : {x ∈ {y ∈ s | P y} | Q x} = {x ∈ s | P x ∧ Q x} := by
  ext x
  simp only [mem_sep_iff, and_assoc]

/-- A predicate and its complement partition a set. -/
theorem sep_partition (s : Set α) (P : α → Prop) :
    {x ∈ s | P x} ∪ {x ∈ s | ¬ P x} = s := by
  classical
  ext x
  by_cases h : P x <;> simp [h]

/-- Complementary parts of a selection are disjoint. -/
theorem sep_disjoint_compl (s : Set α) (P : α → Prop) :
    Disjoint {x ∈ s | P x} {x ∈ s | ¬ P x} := by
  rw [Set.disjoint_left]
  exact fun _ hp hnp => hnp.2 hp.2

/-- Selection from a union retains exactly one side if the predicate
holds throughout that side and fails throughout the other. -/
theorem sep_union_left (hp : ∀ x ∈ s, P x) (hq : ∀ x ∈ t, ¬ P x) :
    {x ∈ s ∪ t | P x} = s := by
  rw [sep_union_eq, sep_eq_self_iff_mem_true.mpr hp, sep_eq_empty_iff_mem_false.mpr hq, union_empty]

theorem sep_union_right (hp : ∀ x ∈ s, ¬ P x) (hq : ∀ x ∈ t, P x) :
    {x ∈ s ∪ t | P x} = t := by
  rw [union_comm s t]
  exact sep_union_left hq hp

end Set

namespace Engine.Tree

variable {α β : Type*}

/-- A tree realizes an abstract set while maintaining both local relations. -/
structure Model (L R : α → α → Prop) (t : BinaryTree α) (S : Set α) : Prop where
  valid : Valid L R t
  eq : contents t = S

variable {L R L' R' : α → α → Prop} {t : BinaryTree α} {S T : Set α}

theorem Valid.model (h : Valid L R t) : Model L R t (contents t) := ⟨h, rfl⟩

namespace Model

@[simp] theorem nil (L R : α → α → Prop) : Model L R .nil ∅ :=
  ⟨valid_nil _ _, rfl⟩

/-- Change the abstract model by a set equality. -/
theorem cast (h : Model L R t S) (he : S = T) : Model L R t T :=
  ⟨h.valid, h.eq.trans he⟩

theorem mem (h : Model L R t S) {a : α} : a ∈ contents t ↔ a ∈ S := by rw [h.eq]

theorem all_iff (h : Model L R t S) (P : α → Prop) :
    All P t ↔ ∀ a ∈ S, P a := by simp only [All, h.eq]

theorem all (h : Model L R t S) {P : α → Prop} (hp : ∀ a ∈ S, P a) : All P t :=
  (h.all_iff P).2 hp

theorem across_iff {U V : β → β → Prop} {u : BinaryTree β} {A : Set β}
    (h : Model L R t S) (hu : Model U V u A) (Q : α → β → Prop) :
    Across Q t u ↔ ∀ a ∈ S, ∀ b ∈ A, Q a b := by simp only [Across, h.eq, hu.eq]

/-- Build a node from abstract child models and its relational bounds on
the child sets. -/
theorem node {x : α} {l r : BinaryTree α} {A B : Set α}
    (hl : Model L R l A) (hr : Model L R r B)
    (hleft : ∀ a ∈ A, L x a) (hright : ∀ b ∈ B, R x b) :
    Model L R (.node x l r) (insert x (A ∪ B)) :=
  ⟨valid_node.mpr ⟨hl.valid, hr.valid, hl.all hleft, hr.all hright⟩,
    by simp only [contents_node, hl.eq, hr.eq]⟩

theorem left (h : Model L R t S) : Model L R t.left (contents t.left) := h.valid.left.model

theorem right (h : Model L R t S) : Model L R t.right (contents t.right) := h.valid.right.model

theorem root_mem {x : α} {l r : BinaryTree α} (h : Model L R (.node x l r) S) : x ∈ S :=
  h.mem.mp (mem_contents_node.mpr (Or.inl rfl))

theorem left_subset (h : Model L R t S) : contents t.left ⊆ S := by
  rw [← h.eq]
  exact contents_left_subset t

theorem right_subset (h : Model L R t S) : contents t.right ⊆ S := by
  rw [← h.eq]
  exact contents_right_subset t

/-- Read off the node's abstract union using the models of its children. -/
theorem node_eq {x : α} {l r : BinaryTree α} {A B : Set α}
    (h : Model L R (.node x l r) S) (hl : Model L R l A) (hr : Model L R r B) :
    S = insert x (A ∪ B) := by rw [← h.eq, contents_node, hl.eq, hr.eq]

theorem left_bound {x : α} {l r : BinaryTree α} {A : Set α}
    (h : Model L R (.node x l r) S) (hl : Model L R l A) : ∀ a ∈ A, L x a :=
  (hl.all_iff _).1 h.valid.all_left

theorem right_bound {x : α} {l r : BinaryTree α} {B : Set α}
    (h : Model L R (.node x l r) S) (hr : Model L R r B) : ∀ b ∈ B, R x b :=
  (hr.all_iff _).1 h.valid.all_right

/-- Substitute children whose new abstract sets restrict the original
child sets. The new model is computed from the replacement sets. -/
theorem replace_children {x : α} {l r l' r' : BinaryTree α} {A B : Set α}
    (h : Model L R (.node x l r) S) (hl : Model L R l' A) (hr : Model L R r' B)
    (hleft : A ⊆ contents l) (hright : B ⊆ contents r) :
    Model L R (.node x l' r') (insert x (A ∪ B)) :=
  hl.node hr (fun a ha => h.valid.all_left a (hleft ha))
    (fun b hb => h.valid.all_right b (hright hb))

theorem replace_left {x : α} {l r l' : BinaryTree α} {A : Set α}
    (h : Model L R (.node x l r) S) (hl : Model L R l' A) (hleft : A ⊆ contents l) :
    Model L R (.node x l' r) (insert x (A ∪ contents r)) :=
  h.replace_children hl h.right hleft Set.Subset.rfl

theorem replace_right {x : α} {l r r' : BinaryTree α} {B : Set α}
    (h : Model L R (.node x l r) S) (hr : Model L R r' B) (hright : B ⊆ contents r) :
    Model L R (.node x l r') (insert x (contents l ∪ B)) :=
  h.replace_children h.left hr Set.Subset.rfl hright

/-- Equal-set replacements preserve the entire parent's model. -/
theorem replace_children_eq {x : α} {l r l' r' : BinaryTree α}
    (h : Model L R (.node x l r) S) (hl : Model L R l' (contents l))
    (hr : Model L R r' (contents r)) : Model L R (.node x l' r') S :=
  (h.replace_children hl hr Set.Subset.rfl Set.Subset.rfl).cast h.eq

theorem replace_left_eq {x : α} {l r l' : BinaryTree α}
    (h : Model L R (.node x l r) S) (hl : Model L R l' (contents l)) :
    Model L R (.node x l' r) S := h.replace_children_eq hl h.right

theorem replace_right_eq {x : α} {l r r' : BinaryTree α}
    (h : Model L R (.node x l r) S) (hr : Model L R r' (contents r)) :
    Model L R (.node x l r') S := h.replace_children_eq h.left hr

theorem mono (h : Model L R t S) (hL : ∀ x y, L x y → L' x y)
    (hR : ∀ x y, R x y → R' x y) : Model L' R' t S := ⟨h.valid.mono hL hR, h.eq⟩

/-- Map a tree through a relation-preserving function, transporting the
abstract set by the corresponding image. -/
theorem map {U V : β → β → Prop} (h : Model L R t S) (f : α → β)
    (hL : ∀ x y, L x y → U (f x) (f y)) (hR : ∀ x y, R x y → V (f x) (f y)) :
    Model U V (t.map f) (f '' S) :=
  ⟨h.valid.map f hL hR, by rw [contents_map, h.eq]⟩

end Model
end Engine.Tree
