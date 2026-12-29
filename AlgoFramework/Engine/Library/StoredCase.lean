import Engine.Library.StoredDecision

/-! Execute a represented tree case with a null-address test and a
direct indexed row lookup. -/

namespace Engine.Stored

open BinaryStore
variable {α A B F X Y G D W : Type} [Inhabited α]

/-- A represented node has a positive address and a row representing
its label and both children. -/
private theorem rowAt {rows : Store α} {addr : Nat} {label : α}
    {l r : BinaryTree α} (wf : WellFormed rows)
    (h : Rep rows addr (.node label l r)) :
    addr ≠ 0 ∧ ((plain α α).prod ((tree α).prod (tree α))).rep rows
      ((rows[addr - 1]?).getD default) (label, l, r) := by
  cases addr with
  | zero => cases h.2
  | succ i => exact ⟨Nat.succ_ne_zero i, Rep.inspect wf h⟩

namespace Read

/-- Inspect a represented tree using a null-address test. -/
def caseAt {s : Stored α A X} {t : Stored α B Y}
    {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Read s t n)
    (nodeCase : Read (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g) :
    Read s t (fun a => match f a with
      | .nil => n a
      | .node v l r => g (a, v, l, r)) where
  run rows x :=
    let addr := scrutinee.run rows x
    if addr = 0 then nilCase.run rows x
    else nodeCase.run rows (x, (rows[addr - 1]?).getD default)
  ok := by
    intro rows x a wf h
    have hr : Rep rows (scrutinee.run rows x) (f a) := scrutinee.ok wf h
    cases he : f a with
    | nil =>
      rw [he] at hr
      have hz : scrutinee.run rows x = 0 := Rep.nil_iff.mp hr
      simp only [hz, if_true]
      exact nilCase.ok wf h
    | node v l r =>
      rw [he] at hr
      obtain ⟨hn, hrow⟩ := rowAt wf hr
      simp only [if_neg hn]
      exact nodeCase.ok wf ⟨h, hrow⟩

end Read

namespace Write

/-- Execute an allocating branch using a null-address test. -/
def caseAt {s : Stored α A X} {t : Stored α B Y}
    {f : A → BinaryTree α} {n : A → B}
    {g : A × (α × BinaryTree α × BinaryTree α) → B}
    (scrutinee : Read s (tree α) f) (nilCase : Write s t n)
    (nodeCase : Write (s.prod ((plain α α).prod ((tree α).prod (tree α)))) t g) :
    Write s t (fun a => match f a with
      | .nil => n a
      | .node v l r => g (a, v, l, r)) where
  run rows x :=
    let addr := scrutinee.run rows x
    if addr = 0 then nilCase.run rows x
    else nodeCase.run rows (x, (rows[addr - 1]?).getD default)
  ok := by
    intro rows x a wf h
    have hr : Rep rows (scrutinee.run rows x) (f a) := scrutinee.ok wf h
    cases he : f a with
    | nil =>
      rw [he] at hr
      have hz : scrutinee.run rows x = 0 := Rep.nil_iff.mp hr
      simp only [hz, if_true]
      exact nilCase.ok wf h
    | node v l r =>
      rw [he] at hr
      obtain ⟨hn, hrow⟩ := rowAt wf hr
      simp only [if_neg hn]
      exact nodeCase.ok wf ⟨h, hrow⟩

end Write

namespace DecisionCode

/-- Select a recursive decision using a null-address test. -/
def caseAt {input : Stored α D W} {s : Stored α A X} {frame : Stored α F G}
    {t : Stored α B Y} {f : D → BinaryTree α} {n : D → Decision A F B}
    {g : D × (α × BinaryTree α × BinaryTree α) → Decision A F B}
    (scrutinee : Read input (tree α) f)
    (nilCase : DecisionCode input s frame t n)
    (nodeCase : DecisionCode
      (input.prod ((plain α α).prod ((tree α).prod (tree α)))) s frame t g) :
    DecisionCode input s frame t (fun a => match f a with
      | .nil => n a
      | .node v l r => g (a, v, l, r)) where
  run rows x :=
    let addr := scrutinee.run rows x
    if addr = 0 then nilCase.run rows x
    else nodeCase.run rows (x, (rows[addr - 1]?).getD default)
  ok := by
    intro rows x a wf h
    have hr : Rep rows (scrutinee.run rows x) (f a) := scrutinee.ok wf h
    cases he : f a with
    | nil =>
      rw [he] at hr
      have hz : scrutinee.run rows x = 0 := Rep.nil_iff.mp hr
      simp only [hz, if_true]
      exact nilCase.ok wf h
    | node v l r =>
      rw [he] at hr
      obtain ⟨hn, hrow⟩ := rowAt wf hr
      simp only [if_neg hn]
      exact nodeCase.ok wf ⟨h, hrow⟩

end DecisionCode
end Engine.Stored
