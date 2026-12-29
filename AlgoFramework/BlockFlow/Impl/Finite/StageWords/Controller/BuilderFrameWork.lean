import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameRegion
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowWork
import BlockFlow.Impl.Finite.StageWords.Controller.IncidenceCorrect
import Engine.Library.FlatRuns.ExpandVolume
import Engine.StructuralWordWork
import Engine.WordMetricPairs
import MachineKit.VerifiedRegionWork

/-! Physical builder input preparation has a linear row charge
in the stored size and a logarithmic arithmetic charge per
actual normalized rational word. The original endpoint table
expands exactly two events per represented source edge. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Incidence
open Engine Engine.Library

-- Sketch: The actual generated row for each finite edge has
-- exactly two endpoint labels. The sparse expansion visits
-- every represented row once, before deduplication.
theorem sourceVolume {n m : ℕ} (G : BlockFlow.Digraph n m) :
    FamilyTranspose.volume (transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head))=2*m := by
  rw [transpose_source G]
  let rs := List.ofFn (fun e : Fin m=>[G.tail e,G.head e])
  let ys := FamilyTranspose.finiteRows rs
  change FamilyTranspose.volume (FamilyTranspose.source n ys)=2*m
  have hv := FlatRuns.Expand.volume_rows (n+1) 0 ys
  change FlatRuns.Expand.volume (n+1,Segments.encode ys,
    (List.range ys.length).map (fun i=>(0+i,i)))=ys.flatten.length at hv
  simp only [Nat.zero_add] at hv
  change FlatRuns.Expand.volume (n+1,Segments.encode ys,
    (List.range ys.length).map (fun i=>(i,i)))=2*m
  rw [hv]
  unfold ys FamilyTranspose.finiteRows rs
  simp [List.map_ofFn,List.length_flatten,List.map_map,Function.comp_def,List.sum_ofFn,Nat.mul_comm]

/-- Actual incidence preparation price for the represented
finite original source. It is one stable integer radix pass
and the linear endpoint expansion. -/
def sourceFee (n m : ℕ) :=
  ((n*(m+1)+m).log2+1)*(10*m+18)+70*m+2*n+77

-- Sketch: Substitute the exact endpoint expansion length
-- and public key bound into the physical transpose work.
theorem sourceWork {n m : ℕ} (G : BlockFlow.Digraph n m) :
    FamilyTranspose.work (transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head)) ≤ sourceFee n m := by
  have hv := sourceVolume G
  unfold FamilyTranspose.work sourceFee
  rw [hv]
  have hn : FamilyTranspose.vertexCount (transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head))=n := rfl
  have hm : FamilyTranspose.cutCount (transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head))=m := rfl
  have hk : FamilyTranspose.keyBound (transposeInput (NaturalIncidence.Endpoint.finiteInput G.tail G.head))=n*(m+1)+m := rfl
  rw [hn,hm]
  simp only [hk]
  rw [show 5*(2*m)=10*m by omega]
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Incidence

namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Engine.RationalWords Formalgo Formalgo.Lib.IR MachineKit.Control

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: The three actual row passes are the only variable
-- work in this region. The two interleaved ownership actions
-- have their fixed unit source charge.
theorem rowsCost (x : Boundary.Input) :
    rowsRegion.plan.cost x=BuilderRows.vertexOwned.cost x+BuilderRows.edgeOwned.cost x+
      BuilderRows.groupOwned.cost x+2 := by
  change BuilderRows.vertexOwned.cost x+BuilderRows.edgeOwned.cost x+1+
    BuilderRows.groupOwned.cost x+1=_
  omega

-- Sketch: The topology copy, endpoint materialization, sparse
-- transpose and final retained projection each pay their fee.
theorem incidenceCost (x : Input) : incidenceRegion.plan.cost x=
    incCopyFee x+Incidence.transposePrepFee x.1.1.1.1+
      FamilyTranspose.work (Incidence.transposeInput x.1.1.1.1)+1 := by
  simp only [incidenceRegion,incCopyRegion,Incidence.region,Incidence.prepRegion,
    Incidence.transposeRegion,Incidence.transposeFinish,VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost,VerifiedRegion.ofBound_cost,VerifiedRegion.action_cost]
  omega

-- Sketch: Unfold just the named regions, preserving the
-- actual sparse transpose and the three owned row prices.
theorem regionCost (x : Input) :
    region.plan.cost x=ClonePlan.work x+FamilyTranspose.work (Incidence.transposeInput x.1.1.1.1)+
      BuilderRows.vertexOwned.cost x.1+BuilderRows.edgeOwned.cost x.1+BuilderRows.groupOwned.cost x.1+
      24*Boundary.m x.1+28+reduceWork (BuilderRows.frac x.2.1.2.2)+
      reduceWork (BuilderRows.frac x.1.2.2.2.1) := by
  simp only [region,VerifiedRegion.thenDo_cost,incidenceCost,
    rowRegion,rowPrep,VerifiedRegion.first_cost,VerifiedRegion.action_cost,rowsCost,
    endsRegion,idsRegion,coordsRegion,VerifiedRegion.ofBound_cost,
    scalarRegion,scalarPrep,pairRegion,finishRegion]
  try dsimp only
  unfold Incidence.transposePrepFee incCopyFee endsFee idsFee coordsFee pairFee Boundary.m
  try dsimp only
  omega

private theorem projectedFrac {A : Type} [Code A ℕ] (f : A→FractionWords)
    [h : Growth.MetricPath f] (x : A) (w : ℕ) (hx : inputMetric x ≤ 2^w) :
    WordMetric.Fits (2^w) (BuilderRows.frac (f x)) := by
  have hf : WordMetric.Fits (2^w) (f x) := fun a ha=>(le_inputMetric _ ha).trans ((h.le x).trans hx)
  obtain ⟨hn,hd⟩ := (WordMetric.prod_iff _ _ _).mp hf
  exact WordMetric.prod (WordMetric.prod hn (WordMetric.nat (Nat.zero_le _))) hd

/-- Complete actual frame preparation work. Every sparse
structural term and GCD operand is explicit. The transpose
term may be specialized by sourceWork on represented inputs. -/
-- Sketch: Apply the local normalization bounds and the exact
-- linear clone fee, then add the constant scalar reductions.
theorem workBound (x : Input) (w : ℕ) (hx : inputMetric x ≤ 2^w) :
    region.plan.cost x ≤ 8*(Code.encode (Value:=ℕ) x).length+
      FamilyTranspose.work (Incidence.transposeInput x.1.1.1.1)+
      Boundary.n x.1*(2*BuilderRows.reductionFee w+7)+
      Boundary.m x.1*(6*BuilderRows.reductionFee w+12)+
      Boundary.m x.1*(4*BuilderRows.reductionFee w+11)+
      24*Boundary.m x.1+2*BuilderRows.reductionFee w+41 := by
  have hb := (WordMetric.metric_fst_le x.1 x.2).trans hx
  have hv := BuilderRows.vertexOwned_le x.1 w hb
  have he := BuilderRows.edgeOwned_le x.1 w hb
  have hg := BuilderRows.groupOwned_le x.1 w hb
  have h₁ := BuilderRows.reduceBound _ w (projectedFrac (fun z : Input=>z.2.1.2.2) x w hx)
  have h₂ := BuilderRows.reduceBound _ w (projectedFrac (fun z : Input=>z.1.2.2.2.1) x w hx)
  have hc := StructuralWordWork.Bounded.clone x
  rw [regionCost]
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Frame
