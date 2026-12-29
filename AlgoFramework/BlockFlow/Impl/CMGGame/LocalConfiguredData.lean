import BlockFlow.Impl.CMGGame.LocalConfiguredFields
import BlockFlow.Impl.CMGGame.LocalPreparedValid
import BlockFlow.Impl.Level.EnvelopeArithmetic

/-! Public validation of the local frame, using abstract width guard transport. -/
namespace BlockFlow.Impl.CMGGame.LocalReplayData
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.CMGPrep NaturalDegree
open LocalSetupWords BlockFlow.Impl.Projection
variable {n m : Nat} (G : Digraph n m)

attribute [local irreducible] rationalConstants cmgGrid hierarchyWidthPolynomial fairInputBits beforeFairBits publicNodeBits publicCounts roundBound depthBound
attribute [local irreducible] GameWidth.selectBits GameWidth.recordGrid GameWidth.recordMass GameWidth.weights matchingWidth ReplayWords.guardWidth replayGrowth
-- Sketch: Project through a symbolic register before substituting
-- the public powers, so the kernel only needs tuple reduction.
private theorem cap_proj (D T depth F C : ℕ) (u : Words × Words × Words × Words) (l : ℕ × ℕ × ℕ × ℕ × ℕ) :
    cap (D,T,depth,F,C,u,l) = C := rfl

private theorem mass_proj (D T depth F C : ℕ) (u : Words × Words × Words × Words)
    (i j k M W d m p f g b t : ℕ) :
    (GameWidth.mk d m p f ⟨g,M,b⟩ t).fair.mass =
      fairMass (D,T,depth,F,C,u,i,j,k,M,W) := rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 600 in
-- Sketch: Prepared weights inherit the capacity grid. The
-- concrete envelope covers the selector, all replay prefixes,
-- and the restricted matching guard with the public shared cap.
theorem configured_valid (D B r q T depth : Nat) (c : Constants ℚ) (u : Fin m → Nat) (P : Fin n → Nat) (on : Fin n → Bool)
    (sh : Shared) (p : Prepared ℚ n)
    (hD : 0<D) (hDb : D≤2^q) (hn : n≤B) (hm : m≤B)
    (hT : T≤roundBound B r) (hb : c.Bound (beforeFairBits B r q))
    (hφ0 : 0≤c.φ) (hφp : 0<T → 0<c.φ) (hε0 : 0≤c.ε)
    (hc : ∀ e, GridBound D (2^q) (numValue D (u e)))
    (hp : evalRat (prepareWeights G (numValue D ∘ u) P on T)=some p)
    (ha : ∀ v, numValue D (NaturalWeightsWords.actualNum G D u P on v)=p.weights.actual v)
    (ht : numValue D (NaturalWeightsWords.totalNum G D u P on)=p.weights.total)
    (hth : p.threshold=p.weights.total/(6*T:ℚ))
    (hpos : ∀ v, p.positive v=decide (0<p.weights.actual v)) :
    (configuredData G D B r q T depth c u P on sh p).Valid := by
  let w := concreteGameWidth D (2^q) B r q T n m c.φ c.ε
  have hprep := (prepareWeights_bound G (numValue D ∘ u) P on T hc hD).2 p hp
  have hF : 0<w.projectionGrid := by change 0<cmgGrid B r T; unfold cmgGrid; exact Nat.pow_pos (by decide : 0<2)
  have hE := @concreteEnvelope B r T D (2^q) q n m
    c.φ c.ε hDb (Nat.le_refl (2^q)) hn hm hT hb.phi hb.eps
  have hbit : n≤2^(hierarchyWidthPolynomial B r q) :=
    hE.vertices.trans (Nat.pow_le_pow_right (by decide) (node_le_hierarchy B r q))
  have hg := @concreteFairGrid_pos B r T D (2^q) q n m c.φ c.ε hD
  apply valid_abstract (configuredData G D B r q T depth c u P on sh p)

  · exact hD
  · rfl
  · rfl
  · rfl
  · exact hF
  · rw [configured_bits]
    exact cap_proj D T depth (cmgGrid B r T) (2^hierarchyWidthPolynomial B r q)
      (ConstantsWords.encode c) (configuredControl D B r q T depth c).2.2.2.2.2.2
  · rfl
  · rfl
  · exact hφ0
  · exact hφp
  · exact hε0
  · rw [configured_width,configured_phi]
    exact hb.phi
  · rw [configured_width,configured_eps]
    exact hb.eps
  · rw [configured_width]
    exact hg
  · let a := publicCounts B r
    let e := fairInputBits B r q
    exact mass_proj D T depth (cmgGrid B r T) (2^hierarchyWidthPolynomial B r q)
      (ConstantsWords.encode c) a.outer a.residual a.correction
      (2^Trace.fairMassBits e a) (2^PairWords.ScheduleFormula.fairWidth e (fairOverlap B) a)
      D (2^q) (beforeFairBits B r q) (cmgGrid B r T) w.fair.grid (publicFairBits B r q) T
  · exact hc
  · exact hprep
  · exact fun v => (ha v).symm
  · exact ht.symm
  · exact hth
  · exact hpos
  · exact configured_guards G D B r q T depth c u P on sh p hDb hn hm hT hb
  · rw [configured_bits]
    exact hbit

end BlockFlow.Impl.CMGGame.LocalReplayData
