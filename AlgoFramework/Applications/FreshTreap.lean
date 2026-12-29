import Engine.Tree

namespace FreshTreap
open Engine.Tree

/-- A binary treap of caller-supplied key-priority pairs. -/
abbrev Treap := BinaryTree (Nat × Nat)

/-- Membership records both the key and its supplied priority. -/
def Has (t : Treap) (k p : Nat) : Prop := (k, p) ∈ contents t

/-- Strict binary search ordering and non-strict min-heap ordering. -/
abbrev Valid : Treap → Prop :=
  Engine.Tree.Valid (fun x y => y.1 < x.1 ∧ x.2 ≤ y.2)
    (fun x y => x.1 < y.1 ∧ x.2 ≤ y.2)

/-- Every key in the first tree is strictly smaller than every key in the second. -/
def Ordered (a b : Treap) : Prop :=
  ∀ ⦃x y : Nat × Nat⦄, x ∈ contents a → y ∈ contents b → x.1 < y.1

def Fresh (k : Nat) (t : Treap) : Prop :=
  ∀ p, ¬ Has t k p

private theorem root_priority {x : Nat × Nat} {l r : Treap}
    (h : Valid (.node x l r)) : All (fun y => x.2 ≤ y.2) (.node x l r) :=
  all_node.mpr ⟨le_rfl, h.all_left.mono (fun _ hy => hy.2),
    h.all_right.mono (fun _ hy => hy.2)⟩

structure SplitResult where
  below : Treap
  above : Treap
  comparisons : Nat

/-- Split at a pivot, keeping keys equal to the pivot in the second tree.
The counter records one key comparison at each visited node. -/
def split (pivot : Nat) : Treap → SplitResult
  | .nil => ⟨.nil, .nil, 0⟩
  | .node x l r =>
    if x.1 < pivot then
      let s := split pivot r
      ⟨.node x l s.below, s.above, s.comparisons + 1⟩
    else
      let s := split pivot l
      ⟨s.below, .node x s.above r, s.comparisons + 1⟩

theorem split_comparisons_le_height (pivot : Nat) (t : Treap) :
    (split pivot t).comparisons ≤ t.height := by
  induction t with
  | nil => simp [split]
  | node x l r il ir =>
    by_cases h : x.1 < pivot
    · simpa only [split, if_pos h] using
        Nat.succ_le_of_lt (lt_of_le_of_lt ir (height_right_lt x l r))
    · simpa only [split, if_neg h] using
        Nat.succ_le_of_lt (lt_of_le_of_lt il (height_left_lt x l r))

structure IsSplit (t : Treap) (pivot : Nat) (s : SplitResult) : Prop where
  belowValid : Valid s.below
  aboveValid : Valid s.above
  belowMembership : contents s.below = contents t ∩ {x | x.1 < pivot}
  aboveMembership : contents s.above = contents t ∩ {x | pivot ≤ x.1}
  comparisonBound : s.comparisons ≤ t.height

theorem split_spec (pivot : Nat) (t : Treap) (hv : Valid t) :
    IsSplit t pivot (split pivot t) := by
  induction t with
  | nil => exact ⟨by simp [split], by simp [split], by simp [split],
      by simp [split], split_comparisons_le_height pivot _⟩
  | node x l r il ir =>
    have cost := split_comparisons_le_height pivot (.node x l r)
    by_cases h : x.1 < pivot
    · have sr := ir hv.right
      rw [split, if_pos h] at cost ⊢
      refine ⟨hv.replace_right sr.belowValid ?_, sr.aboveValid, ?_, ?_, cost⟩
      · rw [sr.belowMembership]
        exact Set.inter_subset_left
      · ext y
        simp only [mem_contents_node, sr.belowMembership, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hx : y = x → y.1 < pivot := by rintro rfl; exact h
        have hl : y ∈ contents l → y.1 < pivot := fun hy => (hv.all_left y hy).1.trans h
        tauto
      · ext y
        simp only [mem_contents_node, sr.aboveMembership, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hx : y = x → ¬ pivot ≤ y.1 := by rintro rfl; exact not_le_of_gt h
        have hl : y ∈ contents l → ¬ pivot ≤ y.1 :=
          fun hy => not_le_of_gt ((hv.all_left y hy).1.trans h)
        tauto
    · have sl := il hv.left
      rw [split, if_neg h] at cost ⊢
      refine ⟨sl.belowValid, hv.replace_left sl.aboveValid ?_, ?_, ?_, cost⟩
      · rw [sl.aboveMembership]
        exact Set.inter_subset_left
      · ext y
        simp only [mem_contents_node, sl.belowMembership, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hx : y = x → ¬ y.1 < pivot := by rintro rfl; exact h
        have hr : y ∈ contents r → ¬ y.1 < pivot :=
          fun hy => not_lt_of_ge ((le_of_not_gt h).trans (hv.all_right y hy).1.le)
        tauto
      · ext y
        simp only [mem_contents_node, sl.aboveMembership, Set.mem_inter_iff, Set.mem_setOf_eq]
        have hx : y = x → pivot ≤ y.1 := by rintro rfl; exact le_of_not_gt h
        have hr : y ∈ contents r → pivot ≤ y.1 :=
          fun hy => (le_of_not_gt h).trans (hv.all_right y hy).1.le
        tauto

structure MergeResult where
  tree : Treap
  comparisons : Nat

/-- Join ordered trees, taking the smaller of their root priorities.
The counter records the priority comparison when both trees are nonempty. -/
def merge : Treap → Treap → MergeResult
  | .nil, b => ⟨b, 0⟩
  | a, .nil => ⟨a, 0⟩
  | .node x l r, .node y s t =>
    if x.2 ≤ y.2 then
      let m := merge r (.node y s t)
      ⟨.node x l m.tree, m.comparisons + 1⟩
    else
      let m := merge (.node x l r) s
      ⟨.node y m.tree t, m.comparisons + 1⟩
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

structure IsMerge (a b : Treap) (m : MergeResult) : Prop where
  membership : contents m.tree = contents a ∪ contents b
  comparisonBound : m.comparisons ≤ a.height + b.height
  valid : Valid a → Valid b → Ordered a b → Valid m.tree

theorem merge_spec : ∀ a b : Treap, IsMerge a b (merge a b)
  | .nil, b => by
    rw [merge]
    exact ⟨by simp, Nat.zero_le _, fun _ hb _ => hb⟩
  | .node x l r, .nil => by
    rw [merge]
    · exact ⟨by simp, Nat.zero_le _, fun ha _ _ => ha⟩
    · intro e
      cases e
  | .node x l r, .node y s t => by
    rw [merge]
    by_cases h : x.2 ≤ y.2
    · rw [if_pos h]
      have ih := merge_spec r (.node y s t)
      refine ⟨?_, ?_, ?_⟩
      · simp only [contents_node, ih.membership, Set.insert_union, Set.union_assoc]
      · change (merge r (.node y s t)).comparisons + 1 ≤
          (BinaryTree.node x l r).height + (BinaryTree.node y s t).height
        have hc := ih.comparisonBound
        have hr := height_right_lt x l r
        omega
      · intro va vb ord
        have subord : Ordered r (.node y s t) :=
          fun _ _ hi hj => ord (contents_right_subset (.node x l r) hi) hj
        refine valid_node.mpr ⟨va.left, ih.valid va.right vb subord, va.all_left, ?_⟩
        have hb : All (fun z => x.1 < z.1 ∧ x.2 ≤ z.2) (.node y s t) :=
          all_and_iff.mpr ⟨fun z hz => ord (mem_contents_node.mpr (Or.inl rfl)) hz,
            (root_priority vb).mono (fun _ hp => h.trans hp)⟩
        change contents (merge r (.node y s t)).tree ⊆ {z | x.1 < z.1 ∧ x.2 ≤ z.2}
        rw [ih.membership]
        exact Set.union_subset va.all_right hb
    · rw [if_neg h]
      have ih := merge_spec (.node x l r) s
      refine ⟨?_, ?_, ?_⟩
      · simp only [contents_node, ih.membership, Set.union_insert, Set.union_assoc]
      · change (merge (.node x l r) s).comparisons + 1 ≤
          (BinaryTree.node x l r).height + (BinaryTree.node y s t).height
        have hc := ih.comparisonBound
        have hs := height_left_lt y s t
        omega
      · intro va vb ord
        have subord : Ordered (.node x l r) s :=
          fun _ _ hi hj => ord hi (contents_left_subset (.node y s t) hj)
        refine valid_node.mpr ⟨ih.valid va vb.left subord, vb.right, ?_, vb.all_right⟩
        have ha : All (fun z => z.1 < y.1 ∧ y.2 ≤ z.2) (.node x l r) :=
          all_and_iff.mpr ⟨fun z hz => ord hz (mem_contents_node.mpr (Or.inl rfl)),
            (root_priority va).mono (fun _ hp => (le_of_not_ge h).trans hp)⟩
        change contents (merge (.node x l r) s).tree ⊆ {z | z.1 < y.1 ∧ y.2 ≤ z.2}
        rw [ih.membership]
        exact Set.union_subset ha vb.all_left
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; omega)

theorem merge_comparisons_le_sum_heights (a b : Treap) :
    (merge a b).comparisons ≤ a.height + b.height :=
  (merge_spec a b).comparisonBound

def singleton (k p : Nat) : Treap := .node (k, p) .nil .nil

theorem singleton_valid (k p : Nat) : Valid (singleton k p) := by
  simp [singleton]

theorem singleton_mem (k p i q : Nat) :
    Has (singleton k p) i q ↔ i = k ∧ q = p := by
  simp [singleton, Has]

/-- Insert a fresh key and its supplied priority by splitting and joining. -/
def insertFresh (k p : Nat) (t : Treap) : Treap :=
  let s := split k t
  (merge (merge s.below (singleton k p)).tree s.above).tree

theorem insertFresh_spec (k p : Nat) (t : Treap) (hv : Valid t) (hf : Fresh k t) :
    Valid (insertFresh k p t) ∧
      ∀ i q, Has (insertFresh k p t) i q ↔ (i = k ∧ q = p) ∨ Has t i q := by
  let s := split k t
  have hs : IsSplit t k s := split_spec k t hv
  let m := merge s.below (singleton k p)
  have hm : IsMerge s.below (singleton k p) m := merge_spec _ _
  have ord₁ : Ordered s.below (singleton k p) := by
    intro x y hx hy
    rw [hs.belowMembership] at hx
    have he : y = (k, p) := by simpa [singleton] using hy
    subst y
    exact hx.2
  have ord₂ : Ordered m.tree s.above := by
    intro x y hx hy
    rw [hs.aboveMembership] at hy
    have hne : y.1 ≠ k := by
      intro he
      exact hf y.2 (by simpa [Has, ← he] using hy.1)
    rw [hm.membership, hs.belowMembership] at hx
    rcases hx with hx | hx
    · exact lt_of_lt_of_le hx.2 hy.2
    · have he : x = (k, p) := by simpa [singleton] using hx
      subst x
      exact lt_of_le_of_ne hy.2 (Ne.symm hne)
  let n := merge m.tree s.above
  have hn : IsMerge m.tree s.above n := merge_spec _ _
  refine ⟨hn.valid (hm.valid hs.belowValid (singleton_valid k p) ord₁) hs.aboveValid ord₂, ?_⟩
  intro i q
  change (i, q) ∈ contents n.tree ↔ (i = k ∧ q = p) ∨ (i, q) ∈ contents t
  rw [hn.membership, hm.membership, hs.belowMembership, hs.aboveMembership]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, singleton, mem_contents_node,
    contents_nil, Set.mem_empty_iff_false, or_false, Prod.mk.injEq]
  have cover : i < k ∨ k ≤ i := lt_or_ge _ _
  tauto

/-- Remove the binding with key k by isolating it between two split pivots.
If k is absent the same bindings are retained. -/
def erase (k : Nat) (t : Treap) : Treap :=
  let s := split k t
  let u := split (k + 1) s.above
  (merge s.below u.above).tree

theorem erase_spec (k : Nat) (t : Treap) (hv : Valid t) :
    Valid (erase k t) ∧
      ∀ i q, Has (erase k t) i q ↔ Has t i q ∧ i ≠ k := by
  let s := split k t
  have hs : IsSplit t k s := split_spec k t hv
  let u := split (k + 1) s.above
  have hu : IsSplit s.above (k + 1) u := split_spec _ _ hs.aboveValid
  have ord : Ordered s.below u.above := by
    intro x y hx hy
    rw [hs.belowMembership] at hx
    rw [hu.aboveMembership] at hy
    exact lt_trans hx.2 (Nat.lt_of_succ_le hy.2)
  let m := merge s.below u.above
  have hm : IsMerge s.below u.above m := merge_spec _ _
  refine ⟨hm.valid hs.belowValid hu.aboveValid ord, ?_⟩
  intro i q
  change (i, q) ∈ contents m.tree ↔ (i, q) ∈ contents t ∧ i ≠ k
  rw [hm.membership, hs.belowMembership, hu.aboveMembership, hs.aboveMembership]
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro (⟨ht, hlo⟩ | ⟨⟨ht, hge⟩, hhi⟩)
    · exact ⟨ht, by omega⟩
    · exact ⟨ht, by omega⟩
  · rintro ⟨ht, hne⟩
    by_cases hlo : i < k
    · exact Or.inl ⟨ht, hlo⟩
    · exact Or.inr ⟨⟨ht, by omega⟩, by omega⟩

end FreshTreap
