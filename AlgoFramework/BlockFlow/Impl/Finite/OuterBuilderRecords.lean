import BlockFlow.Impl.Finite.OuterFamilyVolume
import BlockFlow.Impl.Finite.Serialization.PayloadWordsSize

/-! The singleton reduced layout has one block per coordinate,
even before numerical correctness. Thus the raw serializer visits
each stored row exactly once on every actual rational builder
output, including an inaccurate hierarchy family. -/

namespace BlockFlow.Impl
open Engine BlockFlow.Spec
variable {V : Type} {n m L : ℕ}

/-- Identity inverse group map gives the identity numbered block
enumeration independently of the scalar fields. -/
-- Sketch: Split the numbered index into its three finite summands.
theorem coordOfBlock_id (x : IpmIn V n m m L m) (h : x.blockInv=id) :
    l3a_coordOfBlock x=id := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [l3a_coordOfBlock,l3a_cFlow]
  | right i =>
    induction i using Fin.addCases with
    | left i => simp [l3a_coordOfBlock,l3a_cSlack]
    | right i =>
      simp only [l3a_coordOfBlock,finSumFinEquiv_symm_apply_natAdd,l3a_cLoad,h,id_eq]

/-- Actual output's coordinate map is independent of every
numerical operation and actual cut value. -/
-- Sketch: The exact builder's terminal simply reads the static
-- coordinate map from its supplied frame.
theorem buildVal_coord (x : IpmIn ℝ n m m L m) : (buildVal x).1.coord=l3a_coordOfBlock x := by
  with_unfolding_all simp only [buildVal,buildDataM,l3a_buildDataM,l3a_mkOut,
    evalExact_bind,evalExact_pure,evalExact_ask]

/-- The measured rational builder has the identical coordinate map. -/
-- Sketch: Relate the actual builder result to the exact builder;
-- casting preserves all combinatorial fields.
theorem BuildRat.build_coord_id (x : IpmIn ℚ n m m L m) (h : x.blockInv=id)
    {z} (hz : BuildRat.build x=some z) : z.value.1.coord=id := by
  obtain ⟨y,hy,hd,_,_,_⟩ := BuildRat.build_spec x
  have he := Option.some.inj (hy.symm.trans hz)
  subst z
  have hc := congrArg SysData.coord hd
  change y.value.1.coord=(buildVal x.real).1.coord at hc
  rw [hc,buildVal_coord]
  exact coordOfBlock_id x.real h

end BlockFlow.Impl

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Sampling

variable (P : Input)

/-- The actual rational input has the identity block inverse. -/
-- Sketch: The prepared inverse table comes from the identity
-- group enumeration; use the exact inverse-fiber law.
theorem familyInput_blockInv {L : ℕ} (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L) :
    (P.familyInput b S a c q rows).blockInv=id := by
  unfold familyInput rationalInput rationalIndexPlan
  rw [Layout.indexPlan_value]
  funext i
  exact Fibers.right id Function.surjective_id i

/-- Count all raw serialized row and column records exactly once
against the counted rational builder's all-path capacity. -/
-- Sketch: The coordinate map is identity; convert the two list
-- totals into the same finite sums as Build.records.
theorem familyBuild_records {L : ℕ} (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    {z} (hz : BuildRat.build (P.familyInput b S a c q rows)=some z) :
    PayloadWords.columnCells z.value.1+PayloadWords.rowCells z.value.1≤
      Build.capacity (P.familyInput b S a c q rows) := by
  let x := P.familyInput b S a c q rows
  have hc := BuildRat.build_coord_id x (P.familyInput_blockInv b S a c q rows) hz
  obtain ⟨y,hy,_,_,_,hsize⟩ := BuildRat.build_spec x
  have he := Option.some.inj (hy.symm.trans hz)
  subst z
  unfold PayloadWords.columnCells PayloadWords.rowCells Build.records at *
  simp only [hc,id_eq,List.sum_ofFn] at *
  change (∑ j, y.value.1.colLen j)+(∑ c, y.value.1.rowLen c) ≤ Build.capacity x
  omega

end BlockFlow.MaxFlow.Input
