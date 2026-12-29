import BlockFlow.Ipm.Nonlinear.Execution.Validated.Handler
import BlockFlow.Ipm.Nonlinear.Reachable.ValidationFamily
import BlockFlow.Impl.Hierarchy.RoundedFullMeasure

/-! # All-path cut row representation

The actual family is built from layer partitions even on poor
random draws. Every represented row is therefore duplicate-free.
Retaining the original row vector only requires an index cast
when interpreting its cut-list projection. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Validated

open Engine Spec Impl Impl.Sampling Impl.Hierarchy Tape.Installed

variable {n : Nat}

def memberRows : Option (Family n) → List (List (Fin n))
  | none => []
  | some f => f.rows.toList

/-- Every retained vertex row is a valid set enumeration. -/
def RowGood (f : Option (Family n)) : Prop :=
  ∀ row ∈ memberRows f, row.Nodup

def rows (f : Option (Family n)) :
    Vector (List (Fin n)) (familyCuts f).length :=
  match f with
  | none => ⟨#[],rfl⟩
  | some g => g.rows.cast (by simp [familyCuts])

theorem cuts_eq (f : Option (Family n)) :
    familyCuts f = (memberRows f).map List.toFinset := by
  cases f <;> rfl

theorem rows_toList (f : Option (Family n)) :
    (rows f).toList = memberRows f := by
  cases f <;> simp [rows,memberRows,Vector.toList_cast]

-- Sketch: The row's set is given by the corresponding position of
-- the mapped list, and duplicate freedom follows from RowGood.
theorem rows_rep (f : Option (Family n)) (hf : RowGood f) :
    Layout.Rows (familyCuts f) (rows f) := by
  intro i
  have hi : i.val < (memberRows f).length := by
    calc
      i.val < (familyCuts f).length := i.isLt
      _ = (memberRows f).length := by rw [cuts_eq,List.length_map]
  have he : Buckets.row (rows f) i = (memberRows f)[i.val] := by
    have h := congrArg (fun l : List (List (Fin n)) => l[i.val]?) (rows_toList f)
    simpa [Buckets.row,List.getElem?_eq_getElem,hi] using h
  rw [he]
  refine ⟨?_,hf _ (List.getElem_mem hi)⟩
  have h := congrArg (fun l : List (Finset (Fin n)) => l[i.val]?) (cuts_eq f)
  simpa [List.getElem?_eq_getElem,hi] using h.symm

theorem data_rowGood {s : PrefixData n} (x : RefinementData s) :
    RowGood (some x.family) := by
  intro row hr
  change row ∈ x.family.rows.toList at hr
  have he : x.family.rows.toList = x.rows := by simp [RefinementData.family]
  exact x.rows_nodup row (he ▸ hr)

-- Sketch: The builder always constructs the final family from
-- the represented prefix. No quality event is needed here.
theorem rounded_rows {V : Type} [Inhabited V] {m : Nat}
    (round : Nat → V → Method (OpRet V) V) (G : Digraph n m)
    (c : Fin m → V) (B a : Nat) :
    (roundedBuilderM round G c B a).Ensures RowGood := by
  unfold roundedBuilderM
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro s
  exact data_rowGood (refinementDataPlan s).value

theorem measured_rows {V : Type} [Inhabited V] {m : Nat}
    (round : Nat → V → Method (OpRet V) V) (G : Digraph n m)
    (c : Fin m → V) (B a : Nat) :
    (roundedFullMeasuredBuilderM round G c B a).Ensures (fun z => RowGood z.1) := by
  rw [← Method.ensures_map,roundedFullMeasuredBuilderM_value]
  exact rounded_rows round G c B a

end BlockFlow.Ipm.Nonlinear.Execution.Validated
