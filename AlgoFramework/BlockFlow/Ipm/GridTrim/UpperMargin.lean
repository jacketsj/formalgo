import BlockFlow.Ipm.GridTrim.Finer
import Engine.FixedGridTrimMargin

/-! The interior comparison target reserves enough upper-load margin to
round the already trimmed point downward afterward. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

private theorem rowAgreement' {X : I.Coord → ℝ} {x : IpmIn Nat I.n I.m I.J C I.K}
    {S : Nat} {ep M : Fin I.J → ℝ} (h : Agreement I X x S ep M) (j : Fin I.J) :
    List.Forall₂ (FixedGridFraction.RowApprox S (ep j) (M j))
      (rows x j) (products I X (x.members j)) := by
  let a : Fin I.m → FixedGridFraction.Row := fun e => (x.coeff e,x.flow e)
  let b : Fin I.m → ℝ := fun e => I.coeff e * I.flowOf X e
  change List.Forall₂ _ ((x.members j).map a) ((x.members j).map b)
  have each : ∀ e ∈ x.members j, FixedGridFraction.RowApprox S (ep j) (M j) (a e) (b e) :=
    h.products j
  generalize x.members j = es at each ⊢
  induction es with
  | nil => exact .nil
  | cons e rest ih =>
    exact .cons (each e (List.mem_cons_self ..))
      (ih (fun k hk => each k (List.mem_cons_of_mem _ hk)))

/-- Refined upper-load guarantee for the finite trim. -/
theorem decode_upper_margin {X : I.Coord → ℝ} (hX : I.Pos X)
    {x : IpmIn Nat I.n I.m I.J C I.K} {S nb : Nat} {ep M : Fin I.J → ℝ}
    (h : Agreement I X x S ep M) (ha : Accuracy I X S nb ep M) (j : Fin I.J) :
    I.P (I.flowOf (Trim.trimmed I X (decode x S nb))) j ≤ (23 / 8 : ℝ) * I.loadOf X j := by
  have hz : 0 < I.loadOf X j := hX (.inr (.inr j))
  have hlen : (rows x j).length = I.groupSize j := by simp [rows, h.members.length j]
  have hp := products_sum X h.members j
  have he := ha.estimation j
  rw [← hlen] at he
  have hg := ha.spacing j
  rw [← hp] at hg
  have hm := FixedGridTrim.choose_upper_margin S (x.load j) nb ha.scale_pos hz
    (h.loadLower j) (h.loadUpper j) (rowAgreement' h j) he hg
  change NonnegativeFraction.sum (products I X (x.members j)) (decode x S nb j) ≤ _ at hm
  rwa [group_sum X (decode x S nb) h.members j] at hm

/-- On a finer active-state grid the original trim admissibility and
strict upper-load margin both hold. -/
theorem active_finer_margin {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {S : Nat} (hS : gridScale R ≤ S) {x : IpmIn Nat I.n I.m I.J C I.K}
    (hr : Rounded I s.X x S) :
    TrimOK s (decode x S (depth R)) ∧ ∀ j,
      I.P (I.flowOf (Trim.trimmed I s.X (decode x S (depth R)))) j ≤
        (23 / 8 : ℝ) * I.loadOf s.X j := by
  obtain ⟨ha,hac⟩ := active_agreement_accuracy hf0 hcurv hm h hs hS hr
  exact ⟨decode_good hs.ipm.2.1 x S (depth R) ha hac,
    decode_upper_margin hs.ipm.2.1 ha hac⟩

end BlockFlow.Ipm.GridTrim
