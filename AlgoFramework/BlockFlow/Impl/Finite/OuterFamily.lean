import BlockFlow.Impl.Finite.OuterRationalInput
import BlockFlow.Impl.Finite.Serialization.BuiltKernel
import BlockFlow.Impl.Finite.OuterRefineService
import BlockFlow.Impl.Layout.IndexPlan
import BlockFlow.Gen.DyadicTape

/-! A finite numerical call uses the exact ordered sparse family
returned by the current hierarchy. The only newly computed layout
is the static incidence and group index. Public settings depend on
the currently observed family size and the retained countdown. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Engine.Independent
open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Sampling
open scoped ENNReal

variable (P : Input)

/-- Static index of the retained integral reduced graph. -/
def rationalIndexPlan (b : P.Setup) : Charged (Layout.Index P.n P.redEdges P.redEdges P.redEdges) :=
  let z := P.rationalBase b
  Layout.indexPlan z.tail z.head id id Function.surjective_id

/-- Actual shape from the reduced graph, public bits, current
countdown and size of the hierarchy's output. -/
def familyShape (b : P.Setup) (c : P.FiniteCursor) (L : ℕ) : Sampling.Shape :=
  ⟨P.redEdges,b.ell,c.left,L⟩

/-- Borrow actual rational point and stage fields at the sparse
layout, using the newly computed deterministic settings. -/
def familyInput {L : ℕ} (b : P.Setup) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (rows : Vector (List (Fin (P.n+P.redEdges))) L) :=
  P.rationalInput b (P.rationalIndexPlan b).value q S c.stage rows
    (settingsPlan a (P.familyShape b c L)).value.param

/-- Actual numerical tape count and settings at a present sparse
family. Both are completely determined before drawing fresh bits. -/
def familyTapeSize (b : P.Setup) (a : ℕ) (c : P.FiniteCursor) (L : ℕ) : ℕ :=
  tapeSize b.ell a (settingsPlan a (P.familyShape b c L)).value

variable (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)

-- Sketch: Substitute the actual incidence/head arrays from the exact
-- retained setup. All group and block indices are identities.
theorem rationalIndexPlan_value (b : P.Setup) (hb : Setup.Rep P F b) :
    (P.rationalIndexPlan b).value=Layout.build (P.reduced F hcap).G.tail
      (P.reduced F hcap).G.head (P.reduced F hcap).group (P.reduced F hcap).block
      (P.reduced_block_bijective F hcap).2 := by
  unfold rationalIndexPlan
  rw [Layout.indexPlan_value]
  have ht := congrArg Digraph.tail hb.grid.graph
  have hh := congrArg Digraph.head hb.grid.graph
  change vectorFn b.data.graph.source=_ at ht
  change vectorFn b.data.graph.target=_ at hh
  change Layout.build (vectorFn b.data.graph.source) (vectorFn b.data.graph.target) id id _ = _
  rw [ht,hh]
  rfl

-- Sketch: Each dimension is a retained public field of the exact setup.
theorem familyShape_eq (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor) (L : ℕ) :
    P.familyShape b c L = reducedShape (P.thresholdProblem F hF hcap) c.left L := by
  unfold familyShape reducedShape
  rw [hb.bits]
  rfl

variable (a g S : ℕ) (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges)
variable (cuts : List (Finset (Fin (P.n+P.redEdges))))
variable (rows : Vector (List (Fin (P.n+P.redEdges))) cuts.length) (hr : Layout.Rows cuts rows)

include hb hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Representation of the actual rational input to the numerical builder.
The scalar fields come from the valid finite stage and shape settings. -/
-- Sketch: Use the finite field-view theorem, then substitute the three
-- shape parameters from the exact computed settings record.
theorem familyInput_rep (hst : P.StageRep F hF hcap c.stage c.phase) :
    let d := P.thresholdProblem F hF hcap
    let u := shapeParams a (reducedShape d c.left cuts.length)
    (P.familyInput b S a c q rows).real.Rep (P.reduced F hcap) (q.primal S) (q.prices S)
      (d.schedule.stage c.phase) d.w cuts u.alpha u.h u.mu := by
  intro d u
  let z := (settingsPlan a (P.familyShape b c cuts.length)).value
  have hx := P.rationalInput_rep F hcap hF b hb (P.rationalIndexPlan b).value
    (P.rationalIndexPlan_value F hcap b hb) q S c.stage c.phase hst cuts rows hr z.param
  have hp : z.model = modelOptions a (reducedShape d c.left cuts.length) :=
    (settingsPlan_model a (P.familyShape b c cuts.length)).trans
      (congrArg (modelOptions a) (P.familyShape_eq F hF hcap b hb c cuts.length))
  have ha : (z.param.alpha:ℝ)=u.alpha := congrArg Sampling.Settings.alpha hp
  have hh : z.param.h.model=u.h := congrArg Sampling.Settings.h hp
  have hm : z.param.mu.model=u.mu := congrArg Sampling.Settings.mu hp
  rw [ha,hh,hm] at hx
  exact hx

/-- All mathematical obligations of a certified numerical solve on
the actual hierarchy rows and current finite cursor. -/
def FamilySparse : Prop :=
  let d := P.thresholdProblem F hF hcap
  CutCoords.SparseGuarantee (splitGraph (P.reduced F hcap).G) (splitWeights (P.reduced F hcap) (q.primal S))
    cuts (cutQuality d.R a) (cutOverlap d.R)

set_option maxHeartbeats 1000000 in
/-- Exact finite kernel on the actual sparse family satisfies the
conditional retry failure bound and successful scheduled invariant.
Every accepted tape also preserves the public price-word reserve. -/
-- Sketch: Instantiate the represented kernel at the exact static
-- setup and finite point; transform its target Γ/10 to the next
-- scheduled Γ and combine the separate price-bound theorem.
theorem familyKernel_almost (r : ℕ) (hl : c.left=r+1)
    (hs : P.FiniteLive F hF hcap a g S c) (ht : P.FiniteTrimReady F hF hcap a g S c q)
    (hS : sharpGrid P.decisionScale ≤ S) (hW : S ≤ 2^(g*b.ell))
    (hc : P.FamilySparse F hF hcap a S q cuts) :
    let x := P.familyInput b S a c q rows
    let u := (settingsPlan a (P.familyShape b c cuts.length)).value
    Almost (tapePMF (Law.uniform (Fin 2)) (P.familyTapeSize b a c cuts.length))
      (fun xs => ∃ p, (builtKernel q x S b.ell a u xs).value=some p ∧
        P.FiniteLive F hF hcap a g S (FiniteCursor.advance P c r p))
      (ENNReal.ofReal ((1/4:ℝ)^((a+15)*b.ell))) := by
  intro x u
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let s := P.finiteModel F hF hcap S c
  let st := d.schedule.stage c.phase
  let Γ := 5*d.schedule.gamma c.left
  have hactive : ActiveInv d.schedule (costGrad I.totalCost) d.ε c.phase c.left s := hs.1
  rw [hl] at hactive
  have htrim : TrimmedInv (costGrad I.totalCost) d.ε (q.model S st Γ) := ht.1
  have hrep := P.familyInput_rep F hF hcap a S b hb c q cuts rows hr hs.2.1
  change (let u := shapeParams a (reducedShape d c.left cuts.length);
    x.real.Rep I (q.model S st Γ).X (q.model S st Γ).y st d.w cuts u.alpha u.h u.mu) at hrep
  rw [hl] at hrep
  have hshape : P.familyShape b c cuts.length = reducedShape d (r+1) cuts.length := by
    rw [P.familyShape_eq F hF hcap b hb,hl]
  have hsize := P.reduced_graphSize_le F hF hcap
  have hk := builtKernel_spec d rfl rfl rfl hactive q S st Γ htrim rfl cuts a hc x hrep
    rfl hS rfl hsize
  have hpold : q.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) c.phase c.left) := ht.2
  rw [hl] at hpold
  have hW' : S ≤ 2^(g*scaleBits d.R) := by rw [hb.bits] at hW; exact hW
  have hprice := builtKernel_prices d rfl rfl rfl hactive q S st Γ htrim rfl cuts a hc x hrep
    rfl g hsize hW' hpold
  have heU : u=(settingsPlan a (reducedShape d (r+1) cuts.length)).value := congrArg (fun z => (settingsPlan a z).value) hshape
  have heT : P.familyTapeSize b a c cuts.length = tapeSize b.ell a u := rfl
  rw [heT,heU,hb.bits]
  apply Almost.monoOn (tapePMF_almost _ _ (fun xs => (builtKernel q x S (scaleBits d.R) a _ xs).value≠none) ?_)
  · intro xs hxs hne
    obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨p,hp,?_,hs.2.1,hprice xs p hp⟩
    have ha := hk.valid xs (tapePMF_length _ _ hxs) p hp
    have hγ : Γ/10 = d.schedule.gamma r := by
      unfold Γ
      rw [hl,d.schedule.gamma_refine r hactive.refinements_le]
      ring
    rw [hγ] at ha
    exact ha
  · have hf := hk.failure
    simp only [not_ne_iff]
    have hc := (Rat.cast_le (K:=ℝ)).mpr hf
    push_cast at hc
    exact hc

end BlockFlow.MaxFlow.Input
