import BlockFlow.Impl.Level.EnvelopeWords
import BlockFlow.Impl.Level.EnvelopeArithmetic

/-! The retained public width table has a fixed number of words.
Each exact source exponent and count is at most the common
hierarchy exponent, which therefore also bounds its input metric
once the caller supplies the large magnitude cap. -/
namespace BlockFlow.Impl.Level.EnvelopeCaps

open Engine Formalgo Formalgo.Lib.IR BlockFlow.Approx.Level
open BlockFlow.Impl.Fair BlockFlow.Impl.Fair.PairWords

private theorem mass_outer (b N : Nat) : N ≤ 128*(b+1)^2*(N+1) := by
  have h : 0 < 128*(b+1)^2 := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h)

set_option maxHeartbeats 1500000 in
-- The public formula contains several nested count polynomials.
theorem source_fits (B r q : Nat) :
    WordMetric.Fits (hierarchyWidthPolynomial B r q) (EnvelopeWords.source B r q) := by
  let a := publicCounts B r
  let b := fairInputBits B r q
  let M := Trace.fairMassBits b a
  let p := beforeFairBits B r q
  let W := publicFairBits B r q
  let E := publicFairOutputBits B r q
  let node := publicNodeBits B r q
  let H := hierarchyWidthPolynomial B r q
  have hnode : node ≤ H := node_le_hierarchy B r q
  have hb : b ≤ node := by unfold node publicNodeBits b; omega
  have hM : M ≤ node := by unfold M node publicNodeBits b a; omega
  have hW : W ≤ node := by unfold W node publicNodeBits; omega
  have hE : E ≤ node := by unfold E node publicNodeBits; omega
  have hp : p ≤ b := by unfold p b fairInputBits; omega
  have hk : a.residual ≤ p := by
    change residualMWUBound B r ≤ p
    unfold p beforeFairBits
    omega
  have hK : a.correction ≤ p := by
    change correctionMWUBound B r ≤ p
    unfold p beforeFairBits
    omega
  have hN : a.outer ≤ M := mass_outer b a.outer
  have hl : logCount B ≤ p := by unfold p beforeFairBits; omega
  have ht : roundBound B r ≤ p := by unfold p beforeFairBits; omega
  have hd : depthBound B r ≤ p := by unfold p beforeFairBits publicConstantBits; omega
  have hr : fairOverlap B ≤ p := by
    unfold p beforeFairBits publicConstantBits fairOverlap
    omega
  have hw := EnvelopeWords.physical_le_hierarchy B r q
  simp only [EnvelopeWords.source,Counts.encode,WordMetric.prod_iff,WordMetric.nat_iff]
  change ((a.outer ≤ H ∧ a.residual ≤ H ∧ a.correction ≤ H) ∧
    logCount B ≤ H ∧ roundBound B r ≤ H ∧ depthBound B r ≤ H ∧ fairOverlap B ≤ H ∧
    p ≤ H ∧ b ≤ H) ∧ M ≤ H ∧ W ≤ H ∧
    ScheduleFormula.fairWidth b (fairOverlap B) a ≤ H ∧ E ≤ H ∧ node ≤ H ∧ H ≤ H
  exact ⟨⟨⟨hN.trans (hM.trans hnode),hk.trans (hp.trans (hb.trans hnode)),
    hK.trans (hp.trans (hb.trans hnode))⟩,hl.trans (hp.trans (hb.trans hnode)),
    ht.trans (hp.trans (hb.trans hnode)),hd.trans (hp.trans (hb.trans hnode)),
    hr.trans (hp.trans (hb.trans hnode)),hp.trans (hb.trans hnode),hb.trans hnode⟩,
    hM.trans hnode,hW.trans hnode,hw,hE.trans hnode,hnode,le_rfl⟩

theorem source_metric_le {B r q W : Nat} (h : hierarchyWidthPolynomial B r q ≤ W) :
    inputMetric ((EnvelopeWords.output (B,r,q),2^W) : EnvelopeWords.Output × Nat) ≤ 2^(W+4) := by
  rw [EnvelopeWords.output_source]
  have hZ := source_fits B r q
  have hcap : hierarchyWidthPolynomial B r q ≤ 2^(W+4) :=
    h.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply WordMetric.metric_le
  · exact WordMetric.prod (fun i hi => (hZ i hi).trans hcap)
      (WordMetric.nat (Nat.pow_le_pow_right (by decide) (by omega)))
  · change 16 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^W := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Level.EnvelopeCaps
