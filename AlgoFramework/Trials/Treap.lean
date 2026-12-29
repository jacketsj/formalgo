import CompilerLab.Work

namespace TreapTrial

open CompilerLab

inductive Tree where
  | empty
  | node (key priority : Nat) (left right : Tree)
  deriving Repr

open Tree

def Has (e : Nat × Nat) : Tree → Prop
  | empty => False
  | node k p l r => e = (k, p) ∨ Has e l ∨ Has e r

/-- Strict BST order and a min-heap on priorities. -/
def Valid : Tree → Prop
  | empty => True
  | node k p l r =>
    Valid l ∧ Valid r ∧
    (∀ e, Has e l → e.1 < k ∧ p ≤ e.2) ∧
    (∀ e, Has e r → k < e.1 ∧ p ≤ e.2)

def height : Tree → Nat
  | empty => 0
  | node _ _ l r => max (height l) (height r) + 1

/-- Partition at q. One unit of work represents one key comparison. -/
def split (q : Nat) : Tree → Job (Tree × Tree)
  | empty => ⟨(empty, empty), 0⟩
  | node k p l r =>
    if k < q then
      let s := split q r
      ⟨(node k p l s.result.1, s.result.2), s.work + 1⟩
    else
      let s := split q l
      ⟨(s.result.1, node k p s.result.2 r), s.work + 1⟩

theorem split_spec (q : Nat) (t : Tree) (hv : Valid t) :
    let s := split q t
    Valid s.result.1 ∧ Valid s.result.2 ∧
    (∀ e, Has e s.result.1 ↔ Has e t ∧ e.1 < q) ∧
    (∀ e, Has e s.result.2 ↔ Has e t ∧ q ≤ e.1) ∧
    s.work ≤ height t := by
  induction t with
  | empty => simp [split, Has, Valid, height]
  | node k p l r il ir =>
    obtain ⟨vl, vr, bl, br⟩ := hv
    by_cases hk : k < q
    · obtain ⟨va, vb, below, above, cost⟩ := ir vr
      simp only [split, if_pos hk]
      refine ⟨⟨vl, va, bl, ?_⟩, vb, ?_, ?_, ?_⟩
      · intro e he
        exact br e ((below e).mp he).1
      · intro e
        simp only [Has, below]
        constructor
        · rintro (rfl | hl | ⟨hr, hq⟩)
          · exact ⟨Or.inl rfl, hk⟩
          · have := (bl e hl).1
            exact ⟨Or.inr (Or.inl hl), by omega⟩
          · exact ⟨Or.inr (Or.inr hr), hq⟩
        · rintro ⟨(he | hl | hr), hq⟩
          · exact Or.inl he
          · exact Or.inr (Or.inl hl)
          · exact Or.inr (Or.inr ⟨hr, hq⟩)
      · intro e
        simp only [Has, above]
        constructor
        · rintro ⟨hr, hq⟩
          exact ⟨Or.inr (Or.inr hr), hq⟩
        · rintro ⟨(rfl | hl | hr), hq⟩
          · omega
          · have := (bl e hl).1
            omega
          · exact ⟨hr, hq⟩
      · exact Nat.succ_le_succ (Nat.le_trans cost (Nat.le_max_right _ _))
    · obtain ⟨va, vb, below, above, cost⟩ := il vl
      simp only [split, if_neg hk]
      refine ⟨va, ⟨vb, vr, ?_, br⟩, ?_, ?_, ?_⟩
      · intro e he
        exact bl e ((above e).mp he).1
      · intro e
        simp only [Has, below]
        constructor
        · rintro ⟨hl, hq⟩
          exact ⟨Or.inr (Or.inl hl), hq⟩
        · rintro ⟨(rfl | hl | hr), hq⟩
          · exact (hk hq).elim
          · exact ⟨hl, hq⟩
          · have := (br e hr).1
            omega
      · intro e
        simp only [Has, above]
        constructor
        · rintro (rfl | ⟨hl, hq⟩ | hr)
          · exact ⟨Or.inl rfl, by omega⟩
          · exact ⟨Or.inr (Or.inl hl), hq⟩
          · have := (br e hr).1
            exact ⟨Or.inr (Or.inr hr), by omega⟩
        · rintro ⟨(he | hl | hr), hq⟩
          · exact Or.inl he
          · exact Or.inr (Or.inl ⟨hl, hq⟩)
          · exact Or.inr (Or.inr hr)
      · exact Nat.succ_le_succ (Nat.le_trans cost (Nat.le_max_left _ _))

theorem split_meets (q : Nat) (t : Tree) (hv : Valid t) :
    (split q t).Meets
      (fun s => Valid s.1 ∧ Valid s.2 ∧
        (∀ e, Has e s.1 ↔ Has e t ∧ e.1 < q) ∧
        (∀ e, Has e s.2 ↔ Has e t ∧ q ≤ e.1))
      (height t) := by
  obtain ⟨vl, vr, below, above, cost⟩ := split_spec q t hv
  exact ⟨⟨vl, vr, below, above⟩, cost⟩

end TreapTrial
