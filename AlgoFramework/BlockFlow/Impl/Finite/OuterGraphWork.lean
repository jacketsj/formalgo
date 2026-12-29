import BlockFlow.Impl.Finite.OuterDigits
import BlockFlow.Impl.Finite.OuterFamilyVolume
import BlockFlow.Impl.Level.RationalSignsWithin

/-! All-reply work, sparse record sizes and fair-digit requests
of the actual installed finite graph channel. These bounds are
independent of the numerical weights and cut-family correctness. -/

namespace BlockFlow.Impl.Services
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling

variable {n m : ℕ}

/-- The actual sign requests of the split-metered graph computation
are bounded even before any failed interpreter terminal. -/
-- Sketch: Erase the local structural output charge to recover the
-- existing request-budget theorem; the interpreter keeps sign fees.
theorem finiteGraphSplitMeasuredM_within (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    (finiteGraphSplitMeasuredM G w ell a).Within Level.signFee
      (hierarchyPolynomial (Online.bound ell) (a+1)*(1+n+2*m)) := by
  unfold finiteGraphSplitMeasuredM
  simp only [(dyadicPlan_spec _).1]
  by_cases h : n≤2^(35*ell) ∧ m≤2^(35*ell)
  · rw [if_pos h]
    let B := Online.bound ell
    let round := fun D z => (pure (gridFloorRat D z) : Method (OpRet ℚ) ℚ)
    let c := Method.readVector (rationalScalePlan w ell).value
    let p := roundedFullMeasuredBuilderM round G c B (a+1)
    have hw : p.Within (Level.queryFee 1) (hierarchyPolynomial B (a+1)*(1+n+2*m)) := by
      apply (Method.within_map_iff p Prod.fst _ _).mp
      rw [roundedFullMeasuredBuilderM_value]
      exact roundedBuilderM_within round G c B (a+1) 1 (fun _ _ => Method.within_pure _ _) h.1 h.2
    exact (Level.rationalSignsMeasured_within p _ hw).bind (m:=0) (fun out => by cases out <;> exact Method.within_pure _ _)
  · rw [if_neg h]
    exact Method.within_pure _ _

end BlockFlow.Impl.Services

namespace BlockFlow.MaxFlow.Input
open Engine BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level

variable (P : Input)

/-- Uniform graph-call envelope for all three work coordinates. -/
def graphBill (ell a : ℕ) : FiniteWork :=
  let W := finiteGraphWorkPolynomial ell a*(1+P.n+5*P.redEdges)
  ⟨W,W,0⟩

/-- Every observable hierarchy family fits the actual sparse input
volume and count estimates. -/
def FamilyWithin (b : P.Setup) (f : Family (P.n+P.redEdges)) : Prop :=
  f.count ≤ levelCountBound (Online.bound b.ell)*(P.n+P.redEdges) ∧
    familyWeight (P.familyWeightAt b) f ≤ levelCountBound (Online.bound b.ell)*(2*P.n+5*P.redEdges)

/-- Actual installed graph work and family-volume bound on every
reply, including a failed or inaccurate hierarchy output. -/
-- Sketch: The eager hierarchy already has unconditional weighted
-- size and split-meter bounds; the left-channel injection preserves
-- the original reply property.
theorem finiteGraphCall_work (b : P.Setup) (w : Fin (P.redEdges+P.redEdges)→ℚ) (a : ℕ) :
    (P.finiteGraphCall (P.graphInput b) w b.ell a).Ensures (fun z =>
      z.work≤P.graphBill b.ell a ∧ ∀ f, z.value=some f → P.FamilyWithin b f) := by
  let G := P.graphInput b
  let p := finiteGraphSplitMeasuredM G w b.ell a
  have hwork := finiteGraphSplitMeasuredM_work G w b.ell a
  have hsize := finiteGraphSplitMeasuredM_size_weight G w b.ell a (P.familyWeightAt b)
  have h := Method.ensures_both hwork hsize
  have hl := h.link (fun j => Method.ask (R:=FiniteRandomRet) (Sum.inl j))
  unfold finiteGraphCall
  rw [Method.ensures_map]
  refine hl.weaken ?_
  intro z hz
  refine ⟨⟨?_,?_,le_rfl⟩,?_⟩
  · have hw := hz.1
    change z.2.1 ≤ finiteGraphWorkPolynomial b.ell a*(1+P.n+5*P.redEdges)
    have he : (1+(P.n+P.redEdges)+2*(P.redEdges+P.redEdges))=1+P.n+5*P.redEdges := by omega
    rw [he] at hw
    omega
  · have hw := hz.1
    change z.2.2 ≤ finiteGraphWorkPolynomial b.ell a*(1+P.n+5*P.redEdges)
    have he : (1+(P.n+P.redEdges)+2*(P.redEdges+P.redEdges))=1+P.n+5*P.redEdges := by omega
    rw [he] at hw
    omega
  · intro f hf
    obtain ⟨hcount,_,hvol⟩ := hz.2 f hf
    exact ⟨hcount,hvol.trans (Nat.mul_le_mul_left _ (P.familyWeightAt_sum b))⟩

/-- The installed graph's binary request allowance at the actual
split dimensions, with no successful hierarchy premise. -/
def graphBitBill (ell a : ℕ) : ℕ := hierarchyPolynomial (Online.bound ell) (a+1)*(1+P.n+5*P.redEdges)

-- Sketch: Inject the sign service on the left and retain the same
-- sign digit charge in the combined random-price function.
theorem finiteGraphCall_within (b : P.Setup) (w : Fin (P.redEdges+P.redEdges)→ℚ) (a : ℕ) :
    (P.finiteGraphCall (P.graphInput b) w b.ell a).Within randomPrice (P.graphBitBill b.ell a) := by
  have h := finiteGraphSplitMeasuredM_within (P.graphInput b) w b.ell a
  have hl := h.link (fun j => Method.ask (R:=FiniteRandomRet) (Sum.inl j))
    (fun j => Method.within_ask (R:=FiniteRandomRet) (Sum.inl j) randomPrice)
  unfold finiteGraphCall
  apply (hl.map _).mono
  unfold graphBitBill
  apply Nat.mul_le_mul_left _
  omega

end BlockFlow.MaxFlow.Input
