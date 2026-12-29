import Engine.Arena
import Mathlib.Data.Tree.Basic

/-! A persistent binary tree can share previously allocated subtrees.
Each row contains its label and two references to earlier rows. -/
namespace Engine.BinaryStore

abbrev Row (α : Type) := α × Nat × Nat
abbrev Store (α : Type) := List (Row α)

def arena (α : Type) : Arena (Row α) (BinaryTree α) where
  null := .nil
  decode ref row := .node row.1 (ref row.2.1) (ref row.2.2)

variable {α : Type}

/-- Every stored node may read only earlier references. -/
abbrev WellFormed (rows : Store α) : Prop := (arena α).WellFormed rows

/-- A valid reference denotes the indicated mathematical tree. -/
abbrev Rep (rows : Store α) (addr : Nat) (tree : BinaryTree α) : Prop :=
  (arena α).Refers rows addr tree

def empty : Nat := 0

/-- Allocate a node with references to already represented children. -/
def node (rows : Store α) (label : α) (left right : Nat) : Store α × Nat :=
  (rows ++ [(label, left, right)], rows.length + 1)

/-- A nonempty valid reference selects its stored row. -/
def inspect? (rows : Store α) : Nat → Option (Row α)
  | 0 => none
  | i + 1 => rows[i]?

/-- Total inspection with an ordinary row fallback. -/
def inspect [Inhabited α] (rows : Store α) (addr : Nat) : Row α :=
  (inspect? rows addr).getD (default, 0, 0)

@[simp] theorem inspect?_empty (rows : Store α) : inspect? rows empty = none := rfl

@[simp] theorem inspect_empty [Inhabited α] (rows : Store α) :
    inspect rows empty = (default, 0, 0) := rfl

/-- For a binary row, the abstract dependency bound is equivalent to
both child references lying within that bound. -/
theorem depends_iff (label : α) (left right k : Nat) :
    (arena α).Depends (label, left, right) k ↔ left ≤ k ∧ right ≤ k := by
  constructor
  · intro h
    constructor
    · by_contra! hl
      have he := h (fun _ => .nil)
        (fun i => if i = left then .node label .nil .nil else .nil)
        (fun i hi => by simp [show i ≠ left by omega])
      have hleft := (BinaryTree.node.inj he).2.1
      simp at hleft
    · by_contra! hr
      have he := h (fun _ => .nil)
        (fun i => if i = right then .node label .nil .nil else .nil)
        (fun i hi => by simp [show i ≠ right by omega])
      have hright := (BinaryTree.node.inj he).2.2
      simp at hright
  · rintro ⟨hl, hr⟩ f g eq
    change BinaryTree.node label (f left) (f right) = BinaryTree.node label (g left) (g right)
    rw [eq left hl, eq right hr]

namespace WellFormed

theorem empty : WellFormed ([] : Store α) := Arena.WellFormed.nil

/-- The children of a stored row are valid earlier references. -/
theorem children {rows : Store α} {i l r : Nat} {label : α}
    (h : WellFormed rows) (hr : rows[i]? = some (label, l, r)) : l ≤ i ∧ r ≤ i :=
  (depends_iff label l r i).mp (Arena.WellFormed.dependsAt h hr)

end WellFormed

namespace Rep
variable {rows : Store α} {addr left right : Nat} {tree l r : BinaryTree α}

/-- The null reference always denotes the empty tree. -/
theorem empty (rows : Store α) : Rep rows BinaryStore.empty (.nil : BinaryTree α) :=
  (arena α).null_ref rows

/-- A valid reference denotes an empty tree exactly when it is null. -/
@[simp] theorem nil_iff : Rep rows addr (.nil : BinaryTree α) ↔ addr = BinaryStore.empty := by
  constructor
  · intro h
    cases addr with
    | zero => rfl
    | succ i =>
      have hi : i < rows.length := h.1
      have he := (arena α).read_succ (List.getElem?_eq_getElem hi)
      rw [h.2] at he
      cases he
  · rintro rfl
    exact empty rows

theorem unique {other : BinaryTree α} (h : Rep rows addr tree) (g : Rep rows addr other) :
    tree = other := Arena.Refers.unique h g

/-- References remain valid through any extension of the backing table. -/
theorem extend (h : Rep rows addr tree) (rest : Store α) : Rep (rows ++ rest) addr tree :=
  Arena.Refers.extend h rest

theorem retain (h : Rep rows addr tree) (label : α) (l r : Nat) :
    Rep (node rows label l r).1 addr tree :=
  h.extend [(label, l, r)]

/-- Allocation produces the abstract node of the two represented trees. -/
theorem node (label : α) (hl : Rep rows left l) (hr : Rep rows right r) :
    Rep (BinaryStore.node rows label left right).1 (BinaryStore.node rows label left right).2
      (.node label l r) := by
  have h := (arena α).append_ref rows (label, left, right)
  refine ⟨h.1, h.2.trans ?_⟩
  change BinaryTree.node label ((arena α).read rows left) ((arena α).read rows right) = _
  rw [hl.2, hr.2]

/-- Inspect a represented nonempty tree. The selected row contains
its exact label and references representing both children. -/
theorem inspect_some {label : α} (wf : WellFormed rows) (h : Rep rows addr (.node label l r)) :
    ∃ left right, inspect? rows addr = some (label, left, right) ∧
      Rep rows left l ∧ Rep rows right r := by
  cases addr with
  | zero => cases h.2
  | succ i =>
    have hi : i < rows.length := h.1
    rcases hrow : rows[i] with ⟨v, left, right⟩
    have he : rows[i]? = some (v, left, right) := by
      rw [List.getElem?_eq_getElem hi, hrow]
    have read := Arena.WellFormed.read wf he
    have eq := h.2.symm.trans read
    change BinaryTree.node label l r =
      .node v ((arena α).read rows left) ((arena α).read rows right) at eq
    obtain ⟨rfl, hl, hr⟩ := BinaryTree.node.inj eq
    have bounds := WellFormed.children wf he
    exact ⟨left, right, he, ⟨Nat.le_trans bounds.1 (Nat.le_of_lt hi), hl.symm⟩,
      ⟨Nat.le_trans bounds.2 (Nat.le_of_lt hi), hr.symm⟩⟩

/-- The same inspection law for a concrete total row lookup. -/
theorem inspect [Inhabited α] {label : α} (wf : WellFormed rows)
    (h : Rep rows addr (.node label l r)) :
    (BinaryStore.inspect rows addr).1 = label ∧
      Rep rows (BinaryStore.inspect rows addr).2.1 l ∧
      Rep rows (BinaryStore.inspect rows addr).2.2 r := by
  obtain ⟨left, right, he, hl, hr⟩ := h.inspect_some wf
  rw [BinaryStore.inspect, he]
  exact ⟨rfl, hl, hr⟩

end Rep

/-- Creating a new node preserves arena well-formedness and establishes
the node's representation, using only the child representation facts. -/
theorem node_ok {rows : Store α} {left right : Nat} {l r : BinaryTree α}
    (wf : WellFormed rows) (label : α) (hl : Rep rows left l) (hr : Rep rows right r) :
    WellFormed (node rows label left right).1 ∧
      Rep (node rows label left right).1 (node rows label left right).2 (.node label l r) :=
  ⟨Arena.WellFormed.snoc wf ((depends_iff label left right rows.length).2 ⟨hl.1, hr.1⟩),
    Rep.node label hl hr⟩

end Engine.BinaryStore
