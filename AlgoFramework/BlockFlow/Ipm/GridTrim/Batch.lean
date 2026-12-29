import BlockFlow.Ipm.GridTrim.Active
import Engine.FixedGridTrimBatch
import Engine.SegmentView

/-! Structural encoding of the actual grouped IPM fields for one runtime
batch. Coefficient and flow values are stored once per edge. The member
payload contains only edge indices, with one cumulative end per group.
All arithmetic used for the fraction and trim is performed by the batch
source itself. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.FixedGridTrim BlockFlow.Impl BlockFlow.Ipm.Loop Finset

variable {I : BlockInstance} {L : Nat}

/-- The group member lists in group-index order, storing natural edge indices. -/
def memberRows (x : IpmIn Nat n m J L K) : List (List Nat) :=
  List.ofFn (fun j => (x.members j).map Fin.val)

def batchInput (x : IpmIn Nat n m J L K) (S nb : Nat) : Batch.Input :=
  (S, nb, List.ofFn x.load, List.ofFn (fun e => (x.coeff e,x.flow e)),
    Segments.encode (memberRows x))

private theorem getD_ofFn {A : Type} (f : Fin n → A) (i : Fin n) (fallback : A) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt]),
    List.getElem_ofFn, Option.getD_some]

/-- The row index describes exactly the original group member count. -/
theorem batch_count (x : IpmIn Nat n m J L K) (S nb : Nat) (j : Fin J) :
    Batch.count (batchInput x S nb) j.val = (x.members j).length := by
  unfold Batch.count batchInput
  rw [Segments.rowLength_encode, ← List.getD_eq_getElem?_getD]
  simp [memberRows]

/-- The indexed batch row observation reads the original coefficient and
flow of the edge at that member position. -/
theorem batch_read (x : IpmIn Nat n m J L K) (S nb : Nat) (j : Fin J)
    (i : Nat) (hi : i < (x.members j).length) :
    Batch.read (batchInput x S nb) j.val i =
      (x.coeff (x.members j)[i], x.flow (x.members j)[i]) := by
  change (List.ofFn (fun e => (x.coeff e,x.flow e))).getD
    (Segments.entry (Segments.encode (memberRows x)) j.val i 0) (0,0) = _
  rw [Segments.entry_encode]
  have hmem : ((memberRows x)[j.val]?).getD [] = (x.members j).map Fin.val := by
    simp [memberRows]
  rw [hmem]
  have hlook : (((x.members j).map Fin.val)[i]?).getD 0 = (x.members j)[i].val := by
    rw [List.getElem?_eq_getElem (by simpa using hi),
      List.getElem_map, Option.getD_some]
  rw [hlook, getD_ofFn]

/-- The mathematical list of observations for each group is the same
as the one used in the original rounded contract. -/
theorem batch_argument (x : IpmIn Nat n m J L K) (S nb : Nat) (j : Fin J) :
    Batch.argument (batchInput x S nb) j.val = (S,x.load j,nb,rows x j) := by
  unfold Batch.argument
  have hload : (batchInput x S nb).2.2.1.getD j.val 0 = x.load j := getD_ofFn _ _ _
  rw [hload]
  congr 3
  rw [batch_count]
  apply List.ext_getElem
  · simp [rows]
  · intro i hi hj
    have hlt : i < (x.members j).length := by simpa [rows] using hj
    simp [rows, batch_read x S nb j i hlt]

/-- The finite multiplier array can be read as the original coordinate
family in group order. -/
noncomputable def decodeBatch (S : Nat) (rs : List Nat) : Fin J → ℝ :=
  fun j => GridBracket.point S (rs.getD j.val 0)

theorem batch_decode_eq (x : IpmIn Nat n m J L K) (S nb : Nat) (rs : List Nat)
    (hr : Batch.Valid (batchInput x S nb) rs) :
    decodeBatch S rs = decode x S nb := by
  rw [hr.eq_choose]
  funext j
  unfold decodeBatch decode chooseIndices Batch.choose
  have hj : j.val < ((batchInput x S nb).2.2.1.length) := by simp [batchInput]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
    List.getElem_map, List.getElem_range, Option.getD_some, Batch.group_eq, batch_argument]
  rfl

/-- A correctly represented active state may consume the batch machine's
output directly in the original trim contract. -/
theorem active_batch_good {f0 : Fin I.m → ℝ} {ℒ ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : Gen.Curvature.CurvatureBound ℒ I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : Driver.DataBounds I f0 ℒ ε δ R)
    {p : Driver.Phase} {r : Nat} {s : IpmState I}
    (hs : Driver.ActiveInv (Driver.chosenSchedule I f0 ℒ R)
      (Gen.Curvature.costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J L I.K} (hr : Rounded I s.X x (gridScale R))
    (rs : List Nat) (hv : Batch.Valid (batchInput x (gridScale R) (depth R)) rs) :
    Driver.TrimOK s (decodeBatch (gridScale R) rs) := by
  rw [batch_decode_eq x (gridScale R) (depth R) rs hv]
  exact active_decode_good hf0 hcurv hm h hs hr

end BlockFlow.Ipm.GridTrim
