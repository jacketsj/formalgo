import BlockFlow.Impl.Finite.OuterFamilyVolumeWidth

/-! Every actual reduced builder row has the static incidence
and singleton member lengths. These length bounds apply to
all family replies; only the actual cut rows use the measured
hierarchy volume bound. -/

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling

variable (P : Input) (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)
variable {L : ℕ} (rows : Vector (List (Fin (P.n+P.redEdges))) L)

/-- Incidence and member list lengths and group sizes are
bounded by the actual reduced edge count. -/
-- Sketch: Each incidence is a filtered finite edge enumeration;
-- members and stored group sizes come from the identity fiber.
theorem familyInput_lengths :
    let x := P.familyInput b S a c q rows
    (∀ v,(x.inc v).length ≤ P.redEdges) ∧
    (∀ j,(x.members j).length ≤ P.redEdges) ∧ (∀ j,x.groupSize j=1) := by
  let x := P.familyInput b S a c q rows
  let t := (P.rationalIndexPlan b).value
  have ht : t=Layout.build (P.rationalBase b).tail (P.rationalBase b).head id id Function.surjective_id := by
    unfold t rationalIndexPlan
    rw [Layout.indexPlan_value]
  refine ⟨fun v => ?_,fun j => ?_,fun j => ?_⟩
  · change (Buckets.row t.inc v).length ≤ P.redEdges
    rw [ht,Layout.build,Buckets.row_transpose]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  · have h := (P.familyInput_staticVolume b S a c q ⟨L,rows⟩).2
    have he : (x.members j).length ≤ Build.memberVolume x := by
      unfold Build.memberVolume
      exact Finset.single_le_sum (f:=fun i => (x.members i).length) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    exact he.trans h
  · change Method.readVector t.sizes j=1
    rw [ht,Layout.sizes]
    have h : Finset.univ.filter (fun i : Fin P.redEdges => id i=j) = {j} := by ext i; simp
    rw [h,Finset.card_singleton]

/-- Uniform static row-width hypotheses for the actual builder,
given any exponent that already bounds the reduced edge count. -/
-- Sketch: The list upper bounds are weaker than the same edge
-- cap, and the singleton size word is one.
theorem familyInput_lengthWidth (W : ℕ) (hm : P.redEdges ≤ 2^W) :
    let x := P.familyInput b S a c q rows
    (∀ v,(x.inc v).length ≤ 2^W) ∧
    (∀ j,(x.members j).length ≤ 2^W) ∧ (∀ j,x.groupSize j ≤ 2^W) := by
  obtain ⟨hi,hmem,hgroup⟩ := P.familyInput_lengths b S a c q rows
  exact ⟨fun v => (hi v).trans hm,fun j => (hmem j).trans hm,
    fun j => (hgroup j).symm ▸ Nat.one_le_pow _ _ (by decide)⟩

end BlockFlow.MaxFlow.Input
