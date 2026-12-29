import Engine.TreeModel

/-! A selection specifies an arbitrary subset of a tree by a predicate
on values. The new representation need only be valid and no taller.
These are local rules for reasoning about changes to a structure. -/
namespace Engine.Tree
variable {α : Type*}

/-- Valid representation of the selected contents, with bounded height. -/
structure Selection (L R : α → α → Prop) (P : α → Prop)
    (s t : BinaryTree α) : Prop where
  model : Model L R t {a ∈ contents s | P a}
  height : t.height ≤ s.height

namespace Selection
variable {L R : α → α → Prop} {P Q : α → Prop}
  {x : α} {s t u l r l' r' : BinaryTree α}

theorem mem (h : Selection L R P s t) {a : α} :
    a ∈ contents t ↔ a ∈ contents s ∧ P a := h.model.mem

theorem subset (h : Selection L R P s t) : contents t ⊆ contents s :=
  fun _ ha => (h.mem.mp ha).1

theorem all (h : Selection L R P s t) : All P t := fun _ ha => (h.mem.mp ha).2

theorem congr (h : Selection L R P s t) (equiv : ∀ a ∈ contents s, P a ↔ Q a) :
    Selection L R Q s t := by
  refine ⟨h.model.cast ?_, h.height⟩
  exact Set.ext fun a => and_congr_right (equiv a)

theorem trans (h : Selection L R P s t) (k : Selection L R Q t u) :
    Selection L R (fun a => P a ∧ Q a) s u :=
  ⟨k.model.cast (by rw [h.model.eq, Set.sep_sep]), k.height.trans h.height⟩

theorem keep (hv : Valid L R s) (hp : All P s) : Selection L R P s s :=
  ⟨hv.model.cast (Set.ext fun a => ⟨fun ha => ⟨ha, hp a ha⟩, And.left⟩), le_rfl⟩

theorem discard (hp : All (fun y => ¬ P y) s) : Selection L R P s .nil := by
  refine ⟨(Model.nil L R).cast ?_, Nat.zero_le _⟩
  exact Set.ext fun a => ⟨False.elim, fun ha => hp a ha.1 ha.2⟩

@[simp] theorem nil (L R : α → α → Prop) (P : α → Prop) :
    Selection L R P .nil .nil := keep (valid_nil L R) (all_nil P)

/-- Retaining a node permits independent selections in both children. -/
theorem node (hl : Selection L R P l l') (hr : Selection L R P r r')
    (hv : Valid L R (.node x l r)) (hx : P x) :
    Selection L R P (.node x l r) (.node x l' r') := by
  refine ⟨(hv.model.replace_children hl.model hr.model (fun _ h => h.1)
    (fun _ h => h.1)).cast ?_, ?_⟩
  · rw [contents_node, Set.sep_insert_of_pos hx, Set.sep_union_eq]
  · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hl.height.trans (Nat.le_max_left _ _),
      hr.height.trans (Nat.le_max_right _ _)⟩)

theorem keep_left (hr : Selection L R P r r')
    (hv : Valid L R (.node x l r)) (hx : P x) (allL : All P l) :
    Selection L R P (.node x l r) (.node x l r') :=
  (keep hv.left allL).node hr hv hx

theorem keep_right (hl : Selection L R P l l')
    (hv : Valid L R (.node x l r)) (hx : P x) (allR : All P r) :
    Selection L R P (.node x l r) (.node x l' r) :=
  hl.node (keep hv.right allR) hv hx

/-- When a node is omitted and one child contributes nothing, the
other selection already represents all the desired elements. -/
theorem omit_left (hr : Selection L R P r r')
    (hx : ¬ P x) (allL : All (fun a => ¬ P a) l) :
    Selection L R P (.node x l r) r' := by
  refine ⟨hr.model.cast ?_, hr.height.trans (height_right_lt x l r).le⟩
  rw [contents_node, Set.sep_insert_of_neg hx, Set.sep_union_eq,
    ← (discard (L := L) (R := R) allL).model.eq, contents_nil, Set.empty_union]

theorem omit_right (hl : Selection L R P l l')
    (hx : ¬ P x) (allR : All (fun a => ¬ P a) r) :
    Selection L R P (.node x l r) l' := by
  refine ⟨hl.model.cast ?_, hl.height.trans (height_left_lt x l r).le⟩
  rw [contents_node, Set.sep_insert_of_neg hx, Set.sep_union_eq,
    ← (discard (L := L) (R := R) allR).model.eq, contents_nil, Set.union_empty]

end Selection
end Engine.Tree
