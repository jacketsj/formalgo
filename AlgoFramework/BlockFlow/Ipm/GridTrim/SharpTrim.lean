import BlockFlow.Ipm.GridTrim.LowerTrimInv
import BlockFlow.Ipm.GridTrim.UpperMargin

/-! The actual finite trim source on the sharper grid selects the
multipliers and updates the state used by the existing refinement model.
The updated input coordinates are exactly represented at that grid. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- Run the sharper finite trim and interpret its conservative output
as the original refinement input state. -/
noncomputable def sharpTrimState (s : IpmState I) (x : IpmIn Nat I.n I.m I.J C I.K)
    (R : ℝ) : IpmState I :=
  lowerTrimState s x (sharpGrid R) (chooseIndices x (sharpGrid R) (depth R))

/-- No new refinement premise is needed for the conservative grid trim. -/
theorem active_sharp_trimmed_inv {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (sharpGrid R))
    (hg : x.group = I.group)
    (hslack : ∀ e, |point (sharpGrid R) (x.slack e) - I.slackOf s.X e| ≤ 1 / (sharpGrid R : ℝ)) :
    TrimmedInv (costGrad I.totalCost) ε (sharpTrimState s x R) := by
  have htrim := active_finer_margin hf0 hcurv hm h hs (sharpGrid_ge R) hr
  exact active_lower_trimmed_inv hf0 hcurv hm h w hlin hs hr hg hslack
    (chooseIndices x (sharpGrid R) (depth R)) htrim.1 htrim.2

/-- Update exactly the three coordinate families of the finite storage.
The coefficient and member lists keep their established representation. -/
def lowerGridInput (x : IpmIn Nat I.n I.m I.J C I.K) (S : Nat) (lam : Fin I.J → Nat) :
    IpmIn Nat I.n I.m I.J C I.K :=
  { x with
    flow := fun e => lowerIndices x S lam (.inl e)
    slack := fun e => lowerIndices x S lam (.inr (.inl e))
    load := fun j => lowerIndices x S lam (.inr (.inr j)) }

theorem lowerGridInput_rounded {X : I.Coord → ℝ} {x : IpmIn Nat I.n I.m I.J C I.K}
    {S : Nat} (hr : Rounded I X x S) (lam : Fin I.J → Nat) :
    Rounded I (lowerPoint x S lam) (lowerGridInput x S lam) S := by
  have hq : 0 ≤ 1 / (S : ℝ) := by positivity
  refine ⟨hr.members, hr.coeff, ?_, ?_, ?_⟩
  · intro e
    change |point S (lowerIndices x S lam (.inl e)) - point S (lowerIndices x S lam (.inl e))| ≤ _
    simp
  · intro j
    rfl
  · intro j
    change point S (lowerIndices x S lam (.inr (.inr j))) ≤ _ + 1 / (S : ℝ)
    exact le_add_of_nonneg_right hq

/-- Every stored slack coordinate is now exact, as are the flow and
load coordinates in the rounded-input relation. -/
theorem lowerGridInput_slack (x : IpmIn Nat I.n I.m I.J C I.K) (S : Nat)
    (lam : Fin I.J → Nat) (e : Fin I.m) :
    point S ((lowerGridInput x S lam).slack e) = I.slackOf (lowerPoint x S lam) e := rfl

end BlockFlow.Ipm.GridTrim
