import Engine.FixedGridTrimWord
import Engine.FixedGridTrimIndexed
import Engine.SegmentView

/-! A batch of independent grid trims sharing the resolution and depth.
Group loads and cumulative ends index one flattened member list, whose
entries select rows of a shared coefficient/flow table. The source
traverses the runtime group count and returns multipliers in order. -/

namespace Engine.FixedGridTrim.Batch

abbrev Input := Nat × Nat × List Nat × List FixedGridFraction.Row × (List Nat × List Nat)

def count (x : Input) (j : Nat) : Nat := Segments.rowLength x.2.2.2.2 j

def read (x : Input) (j i : Nat) : FixedGridFraction.Row :=
  x.2.2.2.1.getD (Segments.entry x.2.2.2.2 j i 0) (0,0)

def argument (x : Input) (j : Nat) : FixedGridTrim.Input :=
  (x.1, x.2.2.1.getD j 0, x.2.1, (List.range (count x j)).map (read x j))

def chooseGroup (x : Input) (j : Nat) : Nat :=
  Indexed.choose x.1 (x.2.2.1.getD j 0) x.2.1 (count x j) (read x j)

theorem group_eq (x : Input) (j : Nat) :
    chooseGroup x j = FixedGridTrim.choose (argument x j) := by
  exact Indexed.choose_eq _ _ _ _ _

def choose (x : Input) : List Nat :=
  (List.range x.2.2.1.length).map (chooseGroup x)

def Valid (x : Input) (rs : List Nat) : Prop :=
  List.Forall₂ (fun j r => FixedGridTrim.Valid (argument x j) r)
    (List.range x.2.2.1.length) rs

theorem correct : Method.FunctionSolves choose Valid := by
  intro x
  unfold choose Valid
  induction List.range x.2.2.1.length with
  | nil => exact .nil
  | cons j js ih =>
    apply List.Forall₂.cons _ ih
    rw [group_eq]
    exact FixedGridTrim.correct (argument x j)

/-- The relational machine output is uniquely determined by the source. -/
theorem Valid.eq_choose {x : Input} {rs : List Nat} (h : Valid x rs) : rs = choose x := by
  have he := h.imp (fun j r hr => hr.1.trans (group_eq x j).symm)
  have aux {js rs : List Nat} (h : List.Forall₂ (fun j r => r = chooseGroup x j) js rs) :
      rs = js.map (chooseGroup x) := by
    induction h with
    | nil => rfl
    | cons he _ ih => simp [he, ih]
  exact aux he

end Engine.FixedGridTrim.Batch
