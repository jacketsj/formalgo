import BlockFlow.Impl.Hierarchy.GraphRequest
import BlockFlow.Impl.Finite.StageWords.Controller.Split
import BlockFlow.Impl.Finite.OuterGraphGuard
import BlockFlow.Impl.Finite.OuterFamilyVolumeWidth
import BlockFlow.Impl.Services.RationalGraphGridInput

/-! Source representation of the actual physical hierarchy request
and its exact split endpoint and numerator order. This module
depends only on the raw refinement boundary. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl.Finite
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver
open BlockFlow.Impl.Services BlockFlow.MaxFlow.Input
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
/-- The actual split fill uses the exact endpoint and numerator
order of the fixed common-grid source representation. -/
theorem split_source :
    Split.output (BuilderRows.sourceInput P b S c q)=
      (NaturalIncidence.Endpoint.finiteInput (P.graphInput b).tail (P.graphInput b).head,
        List.ofFn q.splitNum) := by
  unfold Split.output NaturalIncidence.Endpoint.finiteInput
  rw [Split.source_edges,Split.source_nums]
  change ((P.n+P.redEdges,2*P.redEdges,_),_) = _
  rw [show 2*P.redEdges=P.redEdges+P.redEdges by omega]

theorem source_dimensions (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0<P.cap e)
    (hb : Setup.Rep P F b) :
    P.n+P.redEdges ≤ Online.bound b.ell ∧ P.redEdges+P.redEdges ≤ Online.bound b.ell := by
  have hsize := P.reduced_sizePow F hF hcap b hb
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hB : 2^(b.ell+1) ≤ Online.bound b.ell :=
    Nat.pow_le_pow_right (by decide : 0<2) (show b.ell+1 ≤ 35*b.ell by omega)
  have h := Nat.mul_le_mul_left 2 hsize
  rw [← pow_succ'] at h
  exact ⟨(show P.n+P.redEdges ≤ 2^(b.ell+1) by omega).trans hB,
    (show P.redEdges+P.redEdges ≤ 2^(b.ell+1) by omega).trans hB⟩

theorem numerator_bits (hq : (splitGuardPlan q S b.ell).value=true) :
    ∀ e, q.splitNum e ≤ 2^(graphInputBits S b.ell) := by
  obtain ⟨_,h⟩ := (splitGuardPlan_value q S b.ell).mp hq
  intro e
  have hz : 1 ≤ (2:Nat)^(25*b.ell) := Nat.one_le_two_pow
  have hb : Online.bound b.ell+1 ≤ 2^(35*b.ell+1) := by
    unfold Online.bound
    rw [pow_succ]
    have : 1 ≤ (2:Nat)^(35*b.ell) := Nat.one_le_two_pow
    omega
  calc
    _ ≤ 2^(25*b.ell)*q.splitNum e := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ S*(Online.bound b.ell+1) := (h e).2
    _ ≤ 2^(Nat.clog 2 S)*2^(35*b.ell+1) := Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hb
    _ = _ := by rw [← pow_add]; unfold graphInputBits; congr 1

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
