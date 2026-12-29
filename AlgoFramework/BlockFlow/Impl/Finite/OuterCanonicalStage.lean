import BlockFlow.Impl.Finite.OuterPhysicalSeed
import BlockFlow.Impl.Finite.OuterRationalInput

/-! Proof-only bounded representatives of exact stage fractions.
The actual controller's unreduced words are bounded on every path.
For the abstract live contract, redundant representations of an
equal rational stage have the same canonical rational input
fields. This permits a guard on canonical payload width without
restricting the abstract stage-representation contract. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings

variable (P : Input) (F : ℕ) (hF : F≤P.capSum) (hcap : ∀ e, 0<P.cap e)

/-- Produce a bounded reference representation for each legal
mathematical stage. This is used only in proofs about canonical
rational inputs, never in the actual refinement program. -/
-- Sketch: The exact initialized stage with the finite word bound
-- is a seed. Induct through penalty halvings and objective doublings.
theorem existsStageFits (b : P.Setup) (hb : Setup.Rep P F b) (phase : Phase)
    (hv : (P.thresholdProblem F hF hcap).schedule.Valid phase) :
    ∃ s : StageData P.redEdges, P.StageRep F hF hcap s phase ∧ s.Fits (stageBits b.ell phase) := by
  let orig : Euler.Input P.n P.m := ⟨Vector.ofFn P.G.tail,Vector.ofFn P.G.head,Vector.replicate P.m true⟩
  let cap := Vector.ofFn P.cap
  have ho : storedGraph orig=P.G := by
    change Digraph.mk (fun e => (Vector.ofFn P.G.tail)[e.val])
      (fun e => (Vector.ofFn P.G.head)[e.val])=P.G
    simp only [Vector.getElem_ofFn,Fin.eta]
  have hc : vectorFn cap=P.cap := by funext e; simp [vectorFn,cap]
  let seed := (P.finiteFirstPlan orig cap F 1 b).value.stage
  have hs : P.StageRep F hF hcap seed (.penalty 0) :=
    P.finiteSeedPlan_stage F hF hcap orig cap ho hc 1 b hb
  have hw : seed.Fits (8*b.ell) :=
    (P.finiteFirst_physicalStage F hF hcap orig cap ho hc 1 b hb).2.1
  have hpen (k : ℕ) : ∃ s : StageData P.redEdges, P.StageRep F hF hcap s (.penalty k) ∧
      s.Fits (8*b.ell+k) := by
    induction k with
    | zero => exact ⟨seed,hs,hw⟩
    | succ k ih =>
      obtain ⟨s,hs,hw⟩ := ih
      exact ⟨s.halve.value,P.stageRep_halve F hF hcap s k hs,s.halve_width _ hw⟩
  have hobj (k : ℕ) : ∃ s : StageData P.redEdges, P.StageRep F hF hcap s (.objective k) ∧
      s.Fits (16*b.ell+k) := by
    induction k with
    | zero =>
      obtain ⟨s,hs,hw⟩ := hpen (8*b.ell)
      have he : 8*b.ell=(P.thresholdProblem F hF hcap).schedule.halvings := by rw [hb.bits]; rfl
      rw [he] at hs
      exact ⟨s.drop.value,P.stageRep_drop F hF hcap s hs,(s.drop_width _ hw).mono (by omega)⟩
    | succ k ih =>
      obtain ⟨s,hs,hw⟩ := ih
      exact ⟨s.double.value,P.stageRep_double F hF hcap s k hs,s.double_width _ hw⟩
  cases phase with
  | penalty k =>
    obtain ⟨s,hs,hws⟩ := hpen k
    exact ⟨s,hs,hws⟩
  | objective k =>
    obtain ⟨s,hs,hws⟩ := hobj k
    exact ⟨s,hs,hws⟩

/-- Two representations of the same exact scheduled stage have
identical canonical rational input fields. -/
-- Sketch: Cast is injective on rationals, so equal real tau and
-- penalty values imply equality of all rational field reads.
theorem stageRational_eq {s t : StageData P.redEdges} {phase : Phase}
    (hs : P.StageRep F hF hcap s phase) (ht : P.StageRep F hF hcap t phase) :
    s.rational=t.rational := by
  have he (a b : Fraction) (h : a.model=b.model) : fractionRat a=fractionRat b := by
    apply Rat.cast_injective (α:=ℝ)
    rw [fractionRat_real,fractionRat_real,h]
  unfold StageData.rational
  rw [BlockFlow.Impl.Layout.Stage.mk.injEq]
  refine ⟨?_,?_,?_,he _ _ (hs.1.trans ht.1.symm)⟩
  · funext e
    exact he _ _ ((hs.2 (.inl e)).trans (ht.2 (.inl e)).symm)
  · funext e
    exact he _ _ ((hs.2 (.inr (.inl e))).trans (ht.2 (.inr (.inl e))).symm)
  · funext j
    exact he _ _ ((hs.2 (.inr (.inr j))).trans (ht.2 (.inr (.inr j))).symm)

end BlockFlow.MaxFlow.Input
