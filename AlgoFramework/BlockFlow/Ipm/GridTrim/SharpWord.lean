import BlockFlow.Ipm.GridTrim.SharpTrim
import BlockFlow.Ipm.GridTrim.Complete
import Engine.FixedGridTrimLowerComplete

/-! The conservative trim machine produces all lifted coordinate arrays.
The returned state is exactly the mathematical sharper-grid trim, whose
invariant is the original driver's `TrimmedInv`. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- The original complete input with the slack numerator family. -/
def lowerInput (x : IpmIn Nat n m J C K) (S nb : Nat) : FixedGridTrim.LowerComplete.Input :=
  (completeInput x S nb,List.ofFn x.slack)

private theorem getD_ofFn {A : Type} (f : Fin n → A) (i : Fin n) (fallback : A) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt]),
    List.getElem_ofFn, Option.getD_some]

/-- The machine result's multiplier array is exactly the original
finite source, in group order. -/
theorem lower_multipliers_eq {x : IpmIn Nat n m J C K} {S nb : Nat}
    {out : FixedGridTrim.LowerComplete.Output}
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x S nb) out) :
    multiplierIndices out.1 = chooseIndices x S nb := by
  have h := hv.1
  change FixedGridTrim.Batch.Valid (FixedGridTrim.Batch.packInput (countedInput x S nb)) out.1 at h
  rw [pack_countedInput] at h
  rw [h.eq_choose]
  funext j
  unfold multiplierIndices chooseIndices FixedGridTrim.Batch.choose
  have hj : j.val < (batchInput x S nb).2.2.1.length := by simp [batchInput]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
    List.getElem_map, List.getElem_range, Option.getD_some,
    FixedGridTrim.Batch.group_eq, batch_argument]
  rfl

/-- Read the returned three arrays as a single finite coordinate family. -/
def outputIndices (out : FixedGridTrim.LowerComplete.Output) : I.Coord → Nat
  | .inl e => out.2.1.getD e.val 0
  | .inr (.inl e) => out.2.2.1.getD e.val 0
  | .inr (.inr j) => out.2.2.2.getD j.val 0

/-- Each returned coordinate is the conservative grid source evaluated
at the returned multiplier array. -/
theorem lower_output_eq {x : IpmIn Nat I.n I.m I.J C I.K} {S nb : Nat}
    {out : FixedGridTrim.LowerComplete.Output}
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x S nb) out) :
    outputIndices (I := I) out = lowerIndices x S (multiplierIndices out.1) := by
  funext i
  rcases i with e | (e | j)
  · change out.2.1.getD e.val 0 = _
    rw [hv.2.1.1, FixedGridTrim.Apply.lowerUpdate_entry]
    · unfold FixedGridTrim.Apply.lowerEntry FixedGridTrim.Apply.rowAt FixedGridTrim.Apply.multiplier
      change FixedGridTrim.Apply.lowerIndex S (out.1.getD
        ((List.ofFn (fun k => (x.group k).val)).getD e.val 0) 0)
        ((List.ofFn (fun k => (x.coeff k,x.flow k))).getD e.val (0,0)) = _
      rw [getD_ofFn, getD_ofFn]
      rfl
    · simp [FixedGridTrim.LowerComplete.applyInput, FixedGridTrim.LowerComplete.context,
        FixedGridTrim.Complete.applyInput, FixedGridTrim.Complete.context,
        lowerInput, completeInput, countedInput]
  · change out.2.2.1.getD e.val 0 = _
    rw [hv.2.2.1]
    change ((List.ofFn x.slack).map FixedGrid.lower).getD e.val 0 = _
    rw [List.map_ofFn, getD_ofFn]
    rfl
  · change out.2.2.2.getD j.val 0 = _
    rw [hv.2.2.2]
    change ((List.ofFn x.load).map FixedGrid.lower).getD j.val 0 = _
    rw [List.map_ofFn, getD_ofFn]
    rfl

/-- Decode the word output as the next refinement input, keeping the
stage and mathematical price vector. -/
noncomputable def lowerOutputState (s : IpmState I) (S : Nat)
    (out : FixedGridTrim.LowerComplete.Output) : IpmState I :=
  ⟨fun i => point S (outputIndices out i),s.y,s.st,5 * s.Γ⟩

theorem lowerOutputState_eq (s : IpmState I) {x : IpmIn Nat I.n I.m I.J C I.K} {R : ℝ}
    {out : FixedGridTrim.LowerComplete.Output}
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x (sharpGrid R) (depth R)) out) :
    lowerOutputState s (sharpGrid R) out = sharpTrimState s x R := by
  unfold lowerOutputState sharpTrimState lowerTrimState lowerPoint
  rw [lower_output_eq hv, lower_multipliers_eq hv]

/-- Any output of the checked lower-complete word machine on a rounded
active input establishes the frozen refinement-input invariant. -/
theorem active_sharp_word_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (sharpGrid R))
    (hg : x.group = I.group)
    (hslack : ∀ e, |point (sharpGrid R) (x.slack e) - I.slackOf s.X e| ≤ 1 / (sharpGrid R : ℝ))
    (out : FixedGridTrim.LowerComplete.Output)
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x (sharpGrid R) (depth R)) out) :
    TrimmedInv (costGrad I.totalCost) ε (lowerOutputState s (sharpGrid R) out) := by
  rw [lowerOutputState_eq s hv]
  exact active_sharp_trimmed_inv hf0 hcurv hm h w hlin hs hr hg hslack

end BlockFlow.Ipm.GridTrim
