import BlockFlow.Ipm.GridTrim.Packed
import BlockFlow.Ipm.GridTrim.ApplyBounds
import Engine.FixedGridTrimCompleteWord

/-! The composed finite trim returns multipliers and updated edge-flow
numerators. It uses the original coefficient / flow table and an additional
edge-to-group index column. Its mathematical result is compared with the
actual `trimState` at the same decoded multipliers. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- Original counted batch input with one group index per edge. -/
def completeInput (x : IpmIn Nat n m J C K) (S nb : Nat) : FixedGridTrim.Complete.Input :=
  (countedInput x S nb, List.ofFn (fun e => (x.group e).val))

def multiplierIndices (rs : List Nat) : Fin J → Nat := fun j => rs.getD j.val 0

private theorem getD_ofFn {A : Type} (f : Fin n → A) (i : Fin n) (fallback : A) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt]),
    List.getElem_ofFn, Option.getD_some]

/-- Both returned lists have the correct runtime dimensions. -/
theorem complete_lengths {x : IpmIn Nat n m J C K} {S nb : Nat}
    {out : FixedGridTrim.Complete.Output}
    (hv : FixedGridTrim.Complete.Valid (completeInput x S nb) out) :
    out.1.length = J ∧ out.2.length = m := by
  have h := hv.1
  change FixedGridTrim.Batch.Valid (FixedGridTrim.Batch.packInput (countedInput x S nb)) out.1 at h
  rw [pack_countedInput] at h
  have h1 := h.length_eq.symm
  have h2 := congrArg List.length hv.2.1
  rw [FixedGridTrim.Apply.update_length] at h2
  exact ⟨by simpa [batchInput] using h1, by simpa
    [FixedGridTrim.Complete.applyInput, FixedGridTrim.Complete.context,
      completeInput, countedInput] using h2⟩

/-- The returned edge word exactly equals the one-quotient update of
the original edge's two scalar words and its returned group multiplier. -/
theorem complete_flow_eq {x : IpmIn Nat I.n I.m I.J C I.K} {S nb : Nat}
    {out : FixedGridTrim.Complete.Output}
    (hv : FixedGridTrim.Complete.Valid (completeInput x S nb) out)
    (e : Fin I.m) : out.2.getD e.val 0 = flowIndices x S (multiplierIndices out.1) e := by
  rw [hv.2.1, FixedGridTrim.Apply.update_entry]
  · unfold FixedGridTrim.Apply.entry FixedGridTrim.Apply.multiplier FixedGridTrim.Apply.rowAt
    change FixedGridTrim.Apply.index S (out.1.getD
      ((List.ofFn (fun k => (x.group k).val)).getD e.val 0) 0)
      ((List.ofFn (fun k => (x.coeff k,x.flow k))).getD e.val (0,0)) = _
    rw [getD_ofFn, getD_ofFn]
    rfl
  · simp [FixedGridTrim.Complete.applyInput, FixedGridTrim.Complete.context,
      completeInput, countedInput]

/-- A full rounded trim produces the original admissible parameter
contract and a positive updated edge vector, with absolute and relative
error bounds measured against the actual trim of the active state. -/
theorem active_complete_good {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    (hg : x.group = I.group) (out : FixedGridTrim.Complete.Output)
    (hv : FixedGridTrim.Complete.Valid (completeInput x (gridScale R) (depth R)) out) :
    let lam := decodeBatch (gridScale R) out.1
    TrimOK s lam ∧ ∀ e : Fin I.m,
      let t := (trimState s lam).X (.inl e)
      let q := out.2.getD e.val 0
      |point (gridScale R) q - t| ≤ 1 / (dyadicScale R) ^ 40 ∧
        |point (gridScale R) q - t| ≤ (1 / (dyadicScale R) ^ 15) * t ∧
        0 < q ∧ q ≤ x.flow e := by
  have hlam := active_packed_good hf0 hcurv hm h hs hr out.1 hv.1
  refine ⟨hlam, ?_⟩
  intro e
  dsimp only
  rw [complete_flow_eq hv e]
  exact active_apply_bounds hf0 hcurv hm h hs hr hg (multiplierIndices out.1) hlam e

end BlockFlow.Ipm.GridTrim
