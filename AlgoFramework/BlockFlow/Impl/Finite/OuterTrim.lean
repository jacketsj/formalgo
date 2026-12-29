import BlockFlow.Impl.Finite.OuterPoint
import BlockFlow.Impl.Finite.TrimmedCall

/-! The finite trim writes exactly the three updated primal vectors.
Shape checks and the retained price vectors connect the checked trim
word output to the post-trim scalar-call invariant. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.GridBracket BlockFlow.Ipm.GridTrim BlockFlow.Impl
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Gen.Curvature

/-- The valid conservative trim returns precisely the original
three coordinate counts. -/
-- Sketch: Use the checked application pass and the lengths of the
-- retained slack/load lists.
theorem lower_lengths {n m J L K S nb : ℕ} {x : IpmIn ℕ n m J L K}
    {out : FixedGridTrim.LowerComplete.Output}
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput x S nb) out) :
    out.2.1.length = m ∧ out.2.2.1.length = m ∧ out.2.2.2.length = J := by
  have hf := congrArg List.length hv.2.1.1
  rw [FixedGridTrim.Apply.lowerUpdate_length] at hf
  refine ⟨?_,?_,?_⟩
  · simpa [FixedGridTrim.LowerComplete.applyInput,FixedGridTrim.LowerComplete.context,
      FixedGridTrim.Complete.applyInput,FixedGridTrim.Complete.context,
      lowerInput,completeInput,countedInput] using hf
  · rw [hv.2.2.1]
    simp [lowerInput]
  · rw [hv.2.2.2]
    simp [lowerInput,completeInput,countedInput]

variable {I : BlockInstance}

/-- The returned vectors decode to the actual conservative trim
state, including its exactly retained prices and inflated target. -/
-- Sketch: Read each frozen list at its valid index, compare with
-- the trim output's decoding and retain the old price fields.
theorem loadTrim_model (p : PointData I.n I.m I.J) (S : ℕ)
    (st : I.Stage) (Γ : ℝ) (out : FixedGridTrim.LowerComplete.Output)
    (hf : out.2.1.length=I.m) (hs : out.2.2.1.length=I.m) (hz : out.2.2.2.length=I.J) :
    ∃ q, (p.loadTrimPlan out).value = some q ∧
      q.model S st (5*Γ) = lowerOutputState (p.model S st Γ) S out := by
  let q : PointData I.n I.m I.J := { p with
    flow := ⟨out.2.1.toArray,by simpa using hf⟩
    slack := ⟨out.2.2.1.toArray,by simpa using hs⟩
    load := ⟨out.2.2.2.toArray,by simpa using hz⟩ }
  refine ⟨q,p.loadTrimPlan_value out hf hs hz,?_⟩
  unfold PointData.model lowerOutputState
  congr 1
  funext i
  rcases i with e | (e | j)
  · have he : e.val < out.2.1.length := by rw [hf]; exact e.isLt
    rw [show q.primal S (.inl e) = point S out.2.1[e.val] from rfl]
    simp [outputIndices,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  · have he : e.val < out.2.2.1.length := by rw [hs]; exact e.isLt
    rw [show q.primal S (.inr (.inl e)) = point S out.2.2.1[e.val] from rfl]
    simp [outputIndices,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  · have hj : j.val < out.2.2.2.length := by rw [hz]; exact j.isLt
    rw [show q.primal S (.inr (.inr j)) = point S out.2.2.2[j.val] from rfl]
    simp [outputIndices,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- A checked trim on the represented active state produces the
post-trim invariant needed for the finite saddle solver. -/
-- Sketch: Apply the existing finer-grid trim theorem at the
-- exact decoded input, then identify the stored output vectors.
theorem loadTrim_correct (d : LinearProblem I) (p : PointData I.n I.m I.J)
    (S : ℕ) (hS : sharpGrid d.R ≤ S) {phase : Phase} {r : ℕ}
    {st : I.Stage} {Γ : ℝ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r (p.model S st Γ))
    {L : ℕ} (base : IpmIn ℕ I.n I.m I.J L I.K)
    (hm : Members I base.members)
    (hc : ∀ e, |point S (base.coeff e)-I.coeff e| ≤ 1/(S:ℝ))
    (hg : base.group=I.group)
    (out : FixedGridTrim.LowerComplete.Output)
    (hv : FixedGridTrim.LowerComplete.Valid (lowerInput (p.trimInput base) S (depth d.R)) out) :
    ∃ q, (p.loadTrimPlan out).value = some q ∧
      TrimmedInv (costGrad I.totalCost) d.ε (q.model S st (5*Γ)) := by
  obtain ⟨hf,hsl,hz⟩ := lower_lengths hv
  obtain ⟨q,hq,he⟩ := loadTrim_model p S st Γ out hf hsl hz
  refine ⟨q,hq,?_⟩
  rw [he]
  apply active_finer_word_inv d.feasible d.curvature d.edges d.data d.w d.linear hs hS
    (p.trimInput_rounded S base hm hc) hg _ out hv
  intro e
  rw [p.trimInput_slack S base e]
  change |I.slackOf (p.primal S) e-I.slackOf (p.primal S) e| ≤ _
  rw [sub_self,abs_zero]
  positivity

end BlockFlow.Impl.Finite.Outer
