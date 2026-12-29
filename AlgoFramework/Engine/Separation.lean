import Engine.Tree

/-! Relations between all values in two containers, with rules for
restricting and replacing their contents. -/

namespace Engine.Tree

variable {α β γ : Type*}

/-- Every value in the first tree is related to every value in the second tree. -/
def Across (R : α → β → Prop) (s : BinaryTree α) (t : BinaryTree β) : Prop :=
  ∀ a ∈ contents s, ∀ b ∈ contents t, R a b

variable {R Q : α → β → Prop} {s s' : BinaryTree α} {t t' : BinaryTree β}

@[simp] theorem across_nil_left (R : α → β → Prop) (t : BinaryTree β) :
    Across R .nil t := by simp [Across]

@[simp] theorem across_nil_right (R : α → β → Prop) (s : BinaryTree α) :
    Across R s .nil := by simp [Across]

@[simp] theorem across_node_left {x : α} {l r : BinaryTree α} :
    Across R (.node x l r) t ↔ All (R x) t ∧ Across R l t ∧ Across R r t :=
  all_node (P := fun a => All (R a) t)

/-- Swap the two containers and reverse the relation. -/
theorem Across.flip (h : Across R s t) : Across (fun b a => R a b) t s :=
  fun b hb a ha => h a ha b hb

@[simp] theorem across_node_right {x : β} {l r : BinaryTree β} :
    Across R s (.node x l r) ↔ All (fun a => R a x) s ∧ Across R s l ∧ Across R s r := by
  constructor
  · intro h
    exact ⟨fun a ha => h a ha x (mem_contents_node.mpr (Or.inl rfl)),
      fun a ha b hb => h a ha b (mem_contents_node.mpr (Or.inr (Or.inl hb))),
      fun a ha b hb => h a ha b (mem_contents_node.mpr (Or.inr (Or.inr hb)))⟩
  · rintro ⟨hx, hl, hr⟩ a ha b hb
    rcases mem_contents_node.mp hb with rfl | hb | hb
    · exact hx a ha
    · exact hl a ha b hb
    · exact hr a ha b hb

/-- Relations are preserved by taking subsets on both sides. -/
theorem Across.of_subset (h : Across R s t) (hs : contents s' ⊆ contents s)
    (ht : contents t' ⊆ contents t) : Across R s' t' :=
  fun a ha b hb => h a (hs ha) b (ht hb)

theorem Across.of_subset_left (h : Across R s t) (hs : contents s' ⊆ contents s) :
    Across R s' t := h.of_subset hs Set.Subset.rfl

theorem Across.of_subset_right (h : Across R s t) (ht : contents t' ⊆ contents t) :
    Across R s t' := h.of_subset Set.Subset.rfl ht

theorem Across.mono (h : Across R s t) (imp : ∀ a b, R a b → Q a b) : Across Q s t :=
  fun a ha b hb => imp a b (h a ha b hb)

theorem Across.left_left (h : Across R s t) : Across R s.left t :=
  h.of_subset_left (contents_left_subset s)

theorem Across.left_right (h : Across R s t) : Across R s.right t :=
  h.of_subset_left (contents_right_subset s)

theorem Across.right_left (h : Across R s t) : Across R s t.left :=
  h.of_subset_right (contents_left_subset t)

theorem Across.right_right (h : Across R s t) : Across R s t.right :=
  h.of_subset_right (contents_right_subset t)

theorem Across.root_left {x : α} {l r : BinaryTree α} (h : Across R (.node x l r) t) :
    All (R x) t := (across_node_left.mp h).1

theorem Across.root_right {x : β} {l r : BinaryTree β} (h : Across R s (.node x l r)) :
    All (fun a => R a x) s := (across_node_right.mp h).1

/-- Compose two bounds through a fixed pivot value. The relations and
container types on the two sides can differ. -/
theorem All.across {U : α → γ → Prop} {V : γ → β → Prop} {pivot : γ}
    (hs : All (fun a => U a pivot) s) (ht : All (V pivot) t)
    (comp : ∀ a b, U a pivot → V pivot b → R a b) : Across R s t :=
  fun a ha b hb => comp a b (hs a ha) (ht b hb)

/-- Compose two relations through any value in their shared container. -/
theorem Across.trans {U : α → γ → Prop} {V : γ → β → Prop} {m : BinaryTree γ}
    (hs : Across U s m) (ht : Across V m t) {pivot : γ} (hp : pivot ∈ contents m)
    (comp : ∀ a b c, U a b → V b c → R a c) : Across R s t :=
  (show All (fun a => U a pivot) s from fun a ha => hs a ha pivot hp).across
    (fun b hb => ht pivot hp b hb) (fun a c => comp a pivot c)

/-- Two old containers may jointly supply the contents of a replacement. -/
theorem All.of_union_subset {P : α → Prop} {a b c : BinaryTree α}
    (ha : All P a) (hb : All P b) (hc : contents c ⊆ contents a ∪ contents b) : All P c := by
  intro x hx
  rcases hc hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem all_union_iff {P : α → Prop} {a b c : BinaryTree α}
    (hc : contents c = contents a ∪ contents b) : All P c ↔ All P a ∧ All P b := by
  constructor
  · intro h
    exact ⟨h.of_subset (by rw [hc]; exact Set.subset_union_left),
      h.of_subset (by rw [hc]; exact Set.subset_union_right)⟩
  · rintro ⟨ha, hb⟩
    exact ha.of_union_subset hb (by rw [hc])

theorem Across.of_union_subset_left {a b c : BinaryTree α}
    (ha : Across R a t) (hb : Across R b t) (hc : contents c ⊆ contents a ∪ contents b) :
    Across R c t :=
  All.of_union_subset (P := fun x => All (R x) t) ha hb hc

theorem Across.of_union_subset_right {a b c : BinaryTree β}
    (ha : Across R s a) (hb : Across R s b) (hc : contents c ⊆ contents a ∪ contents b) :
    Across R s c := (ha.flip.of_union_subset_left hb.flip hc).flip

theorem across_union_left_iff {a b c : BinaryTree α}
    (hc : contents c = contents a ∪ contents b) :
    Across R c t ↔ Across R a t ∧ Across R b t :=
  all_union_iff (P := fun x => All (R x) t) hc

theorem across_union_right_iff {a b c : BinaryTree β}
    (hc : contents c = contents a ∪ contents b) :
    Across R s c ↔ Across R s a ∧ Across R s b := by
  constructor
  · intro h
    exact ⟨h.of_subset_right (by rw [hc]; exact Set.subset_union_left),
      h.of_subset_right (by rw [hc]; exact Set.subset_union_right)⟩
  · rintro ⟨ha, hb⟩
    exact ha.of_union_subset_right hb (by rw [hc])

variable {L M : α → α → Prop}

/-- Replace a valid left child with another valid tree whose values come
from the old child and an additional container bounded by the same root. -/
theorem Valid.replace_left_union {x : α} {l r l' a : BinaryTree α}
    (h : Valid L M (.node x l r)) (hl : Valid L M l') (ha : All (L x) a)
    (hs : contents l' ⊆ contents l ∪ contents a) : Valid L M (.node x l' r) :=
  valid_node.mpr ⟨hl, h.right, h.all_left.of_union_subset ha hs, h.all_right⟩

/-- The corresponding right-child replacement. -/
theorem Valid.replace_right_union {x : α} {l r r' a : BinaryTree α}
    (h : Valid L M (.node x l r)) (hr : Valid L M r') (ha : All (M x) a)
    (hs : contents r' ⊆ contents r ∪ contents a) : Valid L M (.node x l r') :=
  valid_node.mpr ⟨h.left, hr, h.all_left, h.all_right.of_union_subset ha hs⟩

/-- Both children may be replaced simultaneously, with a separate old
container supplying additional values for each child. -/
theorem Valid.replace_children_union {x : α} {l r l' r' a b : BinaryTree α}
    (h : Valid L M (.node x l r)) (hl : Valid L M l') (hr : Valid L M r')
    (ha : All (L x) a) (hb : All (M x) b)
    (hleft : contents l' ⊆ contents l ∪ contents a)
    (hright : contents r' ⊆ contents r ∪ contents b) : Valid L M (.node x l' r') :=
  (h.replace_left_union hl ha hleft).replace_right_union hr hb hright

end Engine.Tree
