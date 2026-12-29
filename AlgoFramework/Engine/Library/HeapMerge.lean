import Engine.Leftist
import Engine.Library.BinaryStore
import Engine.RecursivePlan

/-! The leftist heap merge follows one right spine at a time. Its
representation keeps a flat append-only node table and a stack of
ordinary labels and child references. -/
namespace Engine.Heap

open Priority.Leftist
open BinaryStore
variable {A : Type} [Inhabited A]

abbrev Node (A : Type) := BinaryStore.Row (Nat × A)
abbrev Store (A : Type) := List (Node A)
abbrev Frame (A : Type) := A × Nat
abbrev PairState (A : Type) := (Nat × Nat) × Store A
abbrev RootState (A : Type) := Nat × Store A
abbrev State (A : Type) := RootState A × List (Frame A)

/-- The logical tree retains every node's stored leftist rank. -/
def tree {A : Type} : Priority.Leftist.Heap A → BinaryTree (Nat × A)
  | .empty => .nil
  | .node k x l r => .node (k, x) (tree l) (tree r)

abbrev Rep (rows : Store A) (addr : Nat) (h : Priority.Leftist.Heap A) : Prop :=
  BinaryStore.Rep rows addr (tree h)

/-- Total row lookup; address zero has a zero-rank dummy row. -/
def read (rows : Store A) (addr : Nat) : Node A :=
  if addr = 0 then ((0, default), 0, 0) else (rows[addr - 1]?).getD ((0, default), 0, 0)

def allocate (rows : Store A) (k : Nat) (x : A) (l r : Nat) : RootState A :=
  (rows.length + 1, rows ++ [((k, x), l, r)])

/-- Reconstruct a logical node, exchanging its children when needed
to maintain the leftist rank order. -/
def assemble (x : A) (l r : Priority.Leftist.Heap A) : Priority.Leftist.Heap A :=
  if rank r ≤ rank l then .node (rank r + 1) x l r else .node (rank l + 1) x r l

/-- Mathematical recursion for the first projection of leftist merge. -/
def abstractMerge (key : A → Nat) :
    Recursion (Priority.Leftist.Heap A × Priority.Leftist.Heap A)
      (A × Priority.Leftist.Heap A) (Priority.Leftist.Heap A) where
  done p := p.1 = .empty ∨ p.2 = .empty
  base p := match p.1 with | .empty => p.2 | .node .. => p.1
  child p := match p with
    | (.node _ x _ r, .node _ y _ t) =>
      if key x ≤ key y then (r, p.2) else (p.1, t)
    | _ => p
  save p := match p with
    | (.node _ x l _, .node _ y s _) =>
      if key x ≤ key y then (x, l) else (y, s)
    | _ => (default, .empty)
  combine frame h := assemble frame.1 frame.2 h

theorem abstractMerge_solves (key : A → Nat) :
    (abstractMerge key).Solves (fun p => Valid key p.1 ∧ Valid key p.2)
      (fun p => (merge key p.1 p.2).1) (fun p => rank p.1 + rank p.2) := by
  constructor
  · rintro ⟨a,b⟩ _ hdone
    rcases hdone with rfl | rfl
    · simp [abstractMerge, merge]
    · cases a <;> simp [abstractMerge, merge]
  · rintro ⟨a,b⟩ _ hmore
    cases a with
    | empty => exact False.elim (hmore (Or.inl rfl))
    | node k x l r =>
      cases b with
      | empty => exact False.elim (hmore (Or.inr rfl))
      | node j y s t =>
        by_cases hxy : key x ≤ key y
        · simp only [abstractMerge, hxy, if_true, merge]
          rfl
        · simp only [abstractMerge, hxy, if_false, merge]
          rfl
  · rintro ⟨a,b⟩ ha hmore
    cases a with
    | empty => exact False.elim (hmore (Or.inl rfl))
    | node k x l r =>
      cases b with
      | empty => exact False.elim (hmore (Or.inr rfl))
      | node j y s t =>
        by_cases hxy : key x ≤ key y
        · simpa only [abstractMerge, hxy, if_true] using
            (show Valid key r ∧ Valid key (.node j y s t) from ⟨ha.1.2.2.2.1, ha.2⟩)
        · simpa only [abstractMerge, hxy, if_false] using
            (show Valid key (.node k x l r) ∧ Valid key t from ⟨ha.1, ha.2.2.2.2.1⟩)
  · rintro ⟨a,b⟩ ha hmore
    cases a with
    | empty => exact False.elim (hmore (Or.inl rfl))
    | node k x l r =>
      cases b with
      | empty => exact False.elim (hmore (Or.inr rfl))
      | node j y s t =>
        have hk : k = rank r + 1 := ha.1.1
        have hj : j = rank t + 1 := ha.2.1
        by_cases hxy : key x ≤ key y
        · simp only [abstractMerge, hxy, if_true]
          change rank r + j < k + j
          omega
        · simp only [abstractMerge, hxy, if_false]
          change k + rank t < k + j
          omega

/-- Append a balanced concrete node using only the ranks of its two
child references. -/
def combine (frame : Frame A) (out : RootState A) : RootState A :=
  let left := frame.2
  let right := out.1
  let rl := (read out.2 left).1.1
  let rr := (read out.2 right).1.1
  if rr ≤ rl then allocate out.2 (rr + 1) frame.1 left right
  else allocate out.2 (rl + 1) frame.1 right left

/-- The concrete descent and unwind touch only the current node,
its child references, and the frame stack. -/
def concreteMerge (key : A → Nat) : Recursion (PairState A) (Frame A) (RootState A) where
  done p := p.1.1 = 0 ∨ p.1.2 = 0
  base p := (if p.1.1 = 0 then p.1.2 else p.1.1, p.2)
  child p :=
    let a := read p.2 p.1.1
    let b := read p.2 p.1.2
    if key a.1.2 ≤ key b.1.2 then ((a.2.2, p.1.2), p.2)
    else ((p.1.1, b.2.2), p.2)
  save p :=
    let a := read p.2 p.1.1
    let b := read p.2 p.1.2
    if key a.1.2 ≤ key b.1.2 then (a.1.2, a.2.1) else (b.1.2, b.2.1)
  combine := combine

namespace Rep

variable {rows : Store A} {addr : Nat} {h : Priority.Leftist.Heap A}

omit [Inhabited A] in
/-- A valid root reference is zero exactly for the empty heap. -/
theorem empty_iff (hr : Rep rows addr h) : addr = 0 ↔ h = .empty := by
  cases h with
  | empty =>
    exact ⟨fun _ => rfl, fun _ => BinaryStore.Rep.nil_iff.mp hr⟩
  | node k x l r =>
    constructor
    · rintro rfl
      cases hr.2
    · intro he
      cases he

omit [Inhabited A] in
theorem empty (rows : Store A) : Rep rows 0 .empty :=
  BinaryStore.Rep.empty rows

omit [Inhabited A] in
theorem extend (hr : Rep rows addr h) (rest : Store A) : Rep (rows ++ rest) addr h :=
  BinaryStore.Rep.extend hr rest

end Rep

private theorem read_inspect (rows : Store A) (addr : Nat) :
    read rows addr = BinaryStore.inspect rows addr := by
  cases addr with
  | zero => rfl
  | succ i =>
    simp [read, BinaryStore.inspect, BinaryStore.inspect?]
    rfl

/-- Inspecting a represented nonempty heap yields its label, stored
rank and represented children. -/
theorem read_node {rows : Store A} {addr k : Nat} {x : A} {l r : Priority.Leftist.Heap A}
    (wf : BinaryStore.WellFormed rows) (h : Rep rows addr (.node k x l r)) :
    (read rows addr).1 = (k, x) ∧ Rep rows (read rows addr).2.1 l ∧
      Rep rows (read rows addr).2.2 r := by
  rw [read_inspect]
  exact BinaryStore.Rep.inspect wf h

theorem read_rank {rows : Store A} {addr : Nat} {h : Priority.Leftist.Heap A}
    (wf : BinaryStore.WellFormed rows) (hr : Rep rows addr h) :
    (read rows addr).1.1 = rank h := by
  cases h with
  | empty => rw [(hr.empty_iff).mpr rfl]; rfl
  | node k x l r =>
    exact congrArg Prod.fst (read_node wf hr).1

omit [Inhabited A] in
theorem allocate_ok {rows : Store A} {k : Nat} {x : A} {l r : Nat}
    {a b : Priority.Leftist.Heap A} (wf : BinaryStore.WellFormed rows)
    (hl : Rep rows l a) (hr : Rep rows r b) :
    BinaryStore.WellFormed (allocate rows k x l r).2 ∧
      Rep (allocate rows k x l r).2 (allocate rows k x l r).1 (.node k x a b) :=
  BinaryStore.node_ok wf (k, x) hl hr

/-- Logical and concrete merge inputs agree at both roots. -/
def Input (p : PairState A) (h : Priority.Leftist.Heap A × Priority.Leftist.Heap A) : Prop :=
  BinaryStore.WellFormed p.2 ∧ Rep p.2 p.1.1 h.1 ∧ Rep p.2 p.1.2 h.2

def Output (p : RootState A) (h : Priority.Leftist.Heap A) : Prop :=
  BinaryStore.WellFormed p.2 ∧ Rep p.2 p.1 h

def FrameRep (rows : Store A) (frame : Frame A) (logical : A × Priority.Leftist.Heap A) : Prop :=
  frame.1 = logical.1 ∧ Rep rows frame.2 logical.2

private theorem combine_ok (out : RootState A) (frame : Frame A)
    (b : Priority.Leftist.Heap A) (f : A × Priority.Leftist.Heap A)
    (hr : Output out b) (hf : FrameRep out.2 frame f) :
    Output (combine frame out) (assemble f.1 f.2 b) := by
  simp only [combine, assemble]
  rw [read_rank hr.1 hf.2, read_rank hr.1 hr.2, hf.1]
  split
  · exact allocate_ok hr.1 hf.2 hr.2
  · exact allocate_ok hr.1 hr.2 hf.2

private theorem combine_keeps (out : RootState A) (frame : Frame A)
    (g : Frame A) (f : A × Priority.Leftist.Heap A) (h : FrameRep out.2 g f) :
    FrameRep (combine frame out).2 g f := by
  simp only [combine]
  split <;> exact ⟨h.1, h.2.extend _⟩

private theorem child_store (key : A → Nat) (p : PairState A) :
    ((concreteMerge key).child p).2 = p.2 := by
  simp only [concreteMerge]
  split <;> rfl

private theorem descend_related (key : A → Nat) {p : PairState A}
    {a : Priority.Leftist.Heap A × Priority.Leftist.Heap A}
    (h : Input p a) (more : ¬ (abstractMerge key).done a) :
    Input ((concreteMerge key).child p) ((abstractMerge key).child a) ∧
      FrameRep ((concreteMerge key).child p).2 ((concreteMerge key).save p)
        ((abstractMerge key).save a) := by
  rcases a with ⟨a,b⟩
  cases a with
  | empty => exact False.elim (more (Or.inl rfl))
  | node k x l r =>
    cases b with
    | empty => exact False.elim (more (Or.inr rfl))
    | node j y s t =>
      obtain ⟨wf, hl, hr⟩ := h
      have al := read_node wf hl
      have ar := read_node wf hr
      have el := congrArg Prod.snd al.1
      have er := congrArg Prod.snd ar.1
      simp only [concreteMerge, abstractMerge]
      rw [el, er]
      split
      · exact ⟨⟨wf, al.2.2, hr⟩, rfl, al.2.1⟩
      · exact ⟨⟨wf, hl, ar.2.2⟩, rfl, ar.2.1⟩

/-- Every concrete merge step realizes the corresponding logical step.
Saved references remain valid across all subsequent node allocations. -/
theorem merge_represents (key : A → Nat) :
    (abstractMerge key).PersistentRepresents (concreteMerge key)
      Input (fun p => FrameRep p.2) (fun p => FrameRep p.2) Output where
  test := by
    intro p a h
    change (p.1.1 = 0 ∨ p.1.2 = 0) ↔ (a.1 = .empty ∨ a.2 = .empty)
    rw [h.2.1.empty_iff, h.2.2.empty_iff]
  base := by
    rintro p ⟨a,b⟩ ⟨wf, hl, hr⟩ _
    cases a with
    | empty =>
      have he := hl.empty_iff.mpr rfl
      change Output ((if p.1.1 = 0 then p.1.2 else p.1.1), p.2) b
      rw [if_pos he]
      exact ⟨wf, hr⟩
    | node k x l r =>
      have he : p.1.1 ≠ 0 := fun hz => by cases hl.empty_iff.mp hz
      change Output ((if p.1.1 = 0 then p.1.2 else p.1.1), p.2) (.node k x l r)
      rw [if_neg he]
      exact ⟨wf, hl⟩
  child := fun _ _ hin hg => (descend_related key hin hg).1
  save := fun _ _ hin hg => (descend_related key hin hg).2
  descFrame := by
    intro p a _ _ g f hf
    rw [child_store]
    exact hf
  baseFrame := fun _ _ _ _ _ _ hf => hf
  combine := fun y b g f => combine_ok y g b f
  unwindFrame := fun y _ g _ _ _ g' f' hf => combine_keeps y g g' f' hf

/-- The merge returns a related heap and the now-empty reusable frame stack. -/
theorem merge_meets (key : A → Nat) {p : PairState A}
    {a b : Priority.Leftist.Heap A} (h : Input p (a, b))
    (ha : Valid key a) (hb : Valid key b) :
    (concreteMerge key).planWithFrames.Meets (p, [])
      (fun z => Output z.1 (merge key a b).1 ∧ z.2 = []) (4 * (rank a + rank b) + 3) :=
  (merge_represents key).meetsWithFrames (abstractMerge_solves key) h ⟨ha, hb⟩

end Engine.Heap
