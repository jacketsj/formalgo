import Trials.Treap

namespace TreapTrial

open Tree CompilerLab

def Separated (a b : Tree) : Prop :=
  ∀ x y, Has x a → Has y b → x.1 < y.1

private theorem left_height (k p : Nat) (l r : Tree) :
    height l < height (node k p l r) :=
  Nat.lt_succ_of_le (Nat.le_max_left _ _)

private theorem right_height (k p : Nat) (l r : Tree) :
    height r < height (node k p l r) :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

/-- Merge by comparing root priorities and descending into just one child. -/
def merge : Tree → Tree → Job Tree
  | empty, b => ⟨b, 0⟩
  | node k p l r, empty => ⟨node k p l r, 0⟩
  | node k p l r, node j q s t =>
    if p ≤ q then
      let m := merge r (node j q s t)
      ⟨node k p l m.result, m.work + 1⟩
    else
      let m := merge (node k p l r) s
      ⟨node j q m.result t, m.work + 1⟩
termination_by a b => height a + height b
decreasing_by
  · exact Nat.add_lt_add_right (right_height _ _ _ _) _
  · exact Nat.add_lt_add_left (left_height _ _ _ _) _

private theorem root_priority {k p l r} (h : Valid (node k p l r)) :
    ∀ e, Has e (node k p l r) → p ≤ e.2 := by
  intro e he
  rcases he with rfl | hl | hr
  · exact Nat.le_refl _
  · exact (h.2.2.1 e hl).2
  · exact (h.2.2.2 e hr).2

theorem merge_spec (a b : Tree) (va : Valid a) (vb : Valid b) (sep : Separated a b) :
    let m := merge a b
    Valid m.result ∧
    (∀ e, Has e m.result ↔ Has e a ∨ Has e b) ∧
    height m.result ≤ height a + height b ∧ m.work ≤ height a + height b := by
  cases ha : a with
  | empty => simpa [merge, Has, height] using vb
  | node k p l r =>
    rw [ha] at va sep
    cases hb : b with
    | empty => simpa [merge, Has, height] using va
    | node j q s t =>
      rw [hb] at vb sep
      by_cases hp : p ≤ q
      · have sub : Separated r (node j q s t) :=
          fun x y hx hy => sep x y (Or.inr (Or.inr hx)) hy
        obtain ⟨vm, mem, ht, cost⟩ := merge_spec r (node j q s t) va.2.1 vb sub
        rw [merge, if_pos hp]
        refine ⟨⟨va.1, vm, va.2.2.1, ?_⟩, ?_, ?_, ?_⟩
        · intro e he
          rcases (mem e).mp he with hr | hb
          · exact va.2.2.2 e hr
          · exact ⟨sep (k,p) e (Or.inl rfl) hb, Nat.le_trans hp (root_priority vb e hb)⟩
        · intro e
          change (e = (k,p) ∨ Has e l ∨ Has e (merge r (node j q s t)).result) ↔ _
          rw [mem]
          simp only [Has]
          tauto
        · change max (height l) (height (merge r (node j q s t)).result) + 1 ≤ _
          have := Nat.le_max_left (height l) (height r)
          have := Nat.le_max_right (height l) (height r)
          simp only [height] at ht ⊢
          omega
        · change (merge r (node j q s t)).work + 1 ≤ _
          have := right_height k p l r
          omega
      · have sub : Separated (node k p l r) s :=
          fun x y hx hy => sep x y hx (Or.inr (Or.inl hy))
        obtain ⟨vm, mem, ht, cost⟩ := merge_spec (node k p l r) s va vb.1 sub
        rw [merge, if_neg hp]
        refine ⟨⟨vm, vb.2.1, ?_, vb.2.2.2⟩, ?_, ?_, ?_⟩
        · intro e he
          rcases (mem e).mp he with ha | hs
          · exact ⟨sep e (j,q) ha (Or.inl rfl), Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hp)) (root_priority va e ha)⟩
          · exact vb.2.2.1 e hs
        · intro e
          change (e = (j,q) ∨ Has e (merge (node k p l r) s).result ∨ Has e t) ↔ _
          rw [mem]
          simp only [Has]
          tauto
        · change max (height (merge (node k p l r) s).result) (height t) + 1 ≤ _
          have := Nat.le_max_left (height s) (height t)
          have := Nat.le_max_right (height s) (height t)
          simp only [height] at ht ⊢
          omega
        · change (merge (node k p l r) s).work + 1 ≤ _
          have := left_height j q s t
          omega
termination_by height a + height b
decreasing_by
  · rw [ha, hb]
    exact Nat.add_lt_add_right (right_height _ _ _ _) _
  · rw [ha, hb]
    exact Nat.add_lt_add_left (left_height _ _ _ _) _

theorem split_height (q : Nat) (t : Tree) :
    height (split q t).result.1 ≤ height t ∧ height (split q t).result.2 ≤ height t := by
  induction t with
  | empty => simp [split, height]
  | node k p l r il ir =>
    by_cases h : k < q
    · simp only [split, if_pos h, height]
      omega
    · simp only [split, if_neg h, height]
      omega

/-- Insert a fresh key using one split and two merges. -/
def insert (k p : Nat) (t : Tree) : Job Tree :=
  (split k t).thenDo fun (l,r) =>
    (merge l (node k p empty empty)).thenDo fun m =>
      merge m r

theorem insert_spec (k p : Nat) (t : Tree) (vt : Valid t)
    (fresh : ∀ e, Has e t → e.1 ≠ k) :
    (insert k p t).Meets
      (fun u => Valid u ∧ ∀ e, Has e u ↔ e = (k,p) ∨ Has e t)
      (4 * height t + 2) := by
  obtain ⟨vl, vr, below, above, splitCost⟩ := split_spec k t vt
  obtain ⟨hl, hr⟩ := split_height k t
  let single := node k p empty empty
  have singleMem (e) : Has e single ↔ e = (k,p) := by simp [single, Has]
  have leftSep : Separated (split k t).result.1 single := by
    intro x y hx hy
    obtain rfl := (singleMem y).mp hy
    exact ((below x).mp hx).2
  obtain ⟨vm, middle, hm, firstCost⟩ := merge_spec _ single vl (by simp [single, Valid, Has]) leftSep
  have rightSep : Separated (merge (split k t).result.1 single).result (split k t).result.2 := by
    intro x y hx hy
    obtain ⟨hy, hky⟩ := (above y).mp hy
    have hne := fresh y hy
    rcases (middle x).mp hx with hx | hx
    · have := ((below x).mp hx).2
      omega
    · obtain rfl := (singleMem x).mp hx
      exact Nat.lt_of_le_of_ne hky (Ne.symm hne)
  obtain ⟨vu, finalMem, _, secondCost⟩ := merge_spec _ _ vm vr rightSep
  refine ⟨⟨vu, ?_⟩, ?_⟩
  · intro e
    change Has e (merge (merge (split k t).result.1 single).result (split k t).result.2).result ↔ _
    rw [finalMem, middle, singleMem, below, above]
    have order := Nat.lt_or_ge e.1 k
    tauto
  · change (split k t).work + ((merge (split k t).result.1 single).work +
      (merge (merge (split k t).result.1 single).result (split k t).result.2).work) ≤ _
    have hs : height single = 1 := rfl
    omega

/-- Search for the key, replacing a matching node by a merge of its children. -/
def erase (k : Nat) : Tree → Job Tree
  | empty => ⟨empty, 0⟩
  | node j p l r =>
    if k < j then
      let d := erase k l
      ⟨node j p d.result r, d.work + 1⟩
    else if j < k then
      let d := erase k r
      ⟨node j p l d.result, d.work + 2⟩
    else
      let m := merge l r
      ⟨m.result, m.work + 2⟩

theorem erase_spec (k : Nat) (t : Tree) (vt : Valid t) :
    (erase k t).Meets (fun u => Valid u ∧ ∀ e, Has e u ↔ Has e t ∧ e.1 ≠ k)
      (2 * height t) := by
  induction t with
  | empty => simp [erase, Job.Meets, Valid, Has, height]
  | node j p l r il ir =>
    obtain ⟨vl, vr, bl, br⟩ := vt
    by_cases hl : k < j
    · obtain ⟨⟨vd, mem⟩, cost⟩ := il vl
      simp only [erase, if_pos hl, Job.Meets]
      refine ⟨⟨⟨vd, vr, fun e he => bl e ((mem e).mp he).1, br⟩, ?_⟩, ?_⟩
      · intro e
        simp only [Has, mem]
        have root : e = (j,p) → e.1 ≠ k := by rintro rfl; exact Nat.ne_of_gt hl
        have right : Has e r → e.1 ≠ k := fun he => by have := (br e he).1; omega
        tauto
      · have := left_height j p l r
        change (erase k l).work + 1 ≤ _
        omega
    · by_cases hr : j < k
      · obtain ⟨⟨vd, mem⟩, cost⟩ := ir vr
        simp only [erase, if_neg hl, if_pos hr, Job.Meets]
        refine ⟨⟨⟨vl, vd, bl, fun e he => br e ((mem e).mp he).1⟩, ?_⟩, ?_⟩
        · intro e
          simp only [Has, mem]
          have root : e = (j,p) → e.1 ≠ k := by rintro rfl; exact Nat.ne_of_lt hr
          have left : Has e l → e.1 ≠ k := fun he => by have := (bl e he).1; omega
          tauto
        · have := right_height j p l r
          change (erase k r).work + 2 ≤ _
          omega
      · have eq : j = k := by omega
        subst j
        have sep : Separated l r := fun x y hx hy => Nat.lt_trans (bl x hx).1 (br y hy).1
        obtain ⟨vm, mem, _, cost⟩ := merge_spec l r vl vr sep
        simp only [erase, Nat.lt_irrefl, if_false, Job.Meets]
        refine ⟨⟨vm, ?_⟩, ?_⟩
        · intro e
          rw [mem]
          simp only [Has]
          have root : e = (k,p) → e.1 = k := by rintro rfl; rfl
          have left : Has e l → e.1 ≠ k := fun h => Nat.ne_of_lt (bl e h).1
          have right : Has e r → e.1 ≠ k := fun h => Nat.ne_of_gt (br e h).1
          tauto
        · have := left_height k p l r
          have := right_height k p l r
          change (merge l r).work + 2 ≤ _
          omega

end TreapTrial
