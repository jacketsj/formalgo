import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect
import BlockFlow.Impl.Finite.OuterStageWidth
import BlockFlow.Impl.Finite.OuterPointGuard
import MachineKit.RowChanges
import MachineKit.LayoutMetric

/-! Uniform word width of the actual physical boundary interface.
All primitive fields are supplied through finite source words.
The packed row payloads and the concatenated point intervals
need only a constant number of framing bits beyond a common
source-field magnitude exponent. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings MachineKit.Control

variable (P : BlockFlow.MaxFlow.Input)

/-- Explicit width obligations at the actual represented
completed-stage cursor. The stage and point bounds are the
same independently maintained physical envelopes used by
the live finite controller. -/
structure SourceFits (b : P.Setup) (S : ℕ) (c : P.FiniteCursor) (W : ℕ) : Prop where
  vertices : NatFits P.n W
  edges : NatFits P.redEdges W
  denom : NatFits b.data.denom W
  demand : ∀ v : Fin P.n,NatFits b.data.demand[v.val].natAbs W
  lower : ∀ e : Fin P.redEdges,NatFits b.data.lower[e.val].natAbs W
  upper : ∀ e : Fin P.redEdges,NatFits b.data.upper[e.val].natAbs W
  cost : ∀ e : Fin P.redEdges,NatFits b.data.cost[e.val].natAbs W
  scale : NatFits S W
  bits : NatFits b.ell W
  phase : NatFits (phaseIndex c.phase) W
  remaining : NatFits c.left W
  point : c.point.WordFits W
  stage : c.stage.Fits W

private theorem nat_size {B x : ℕ} (hB : 0 < B) (h : x ≤ B) :
    SizeOK (16*B) x := SizeOK.nat_iff.mpr (by omega)

private theorem natArray_size {B k : ℕ} (hB : 0 < B) (hk : k ≤ 4*B) (f : Fin k → ℕ)
    (h : ∀ i,f i ≤ B) : SizeOK (16*B) (List.ofFn f) := by
  apply SizeOK.list_iff.mpr
  constructor
  · simp only [List.length_ofFn]
    omega
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have := h i
    omega

private theorem pairArray_size {B k : ℕ} (hB : 0 < B) (hk : k ≤ 4*B) (f : Fin k → Parts)
    (h : ∀ i,(f i).1 ≤ B ∧ (f i).2 ≤ B) : SizeOK (16*B) (List.ofFn f) := by
  apply Layout.RowForm.size_iff.mpr
  simp only [List.length_ofFn]
  refine ⟨by omega,?_ ,?_⟩
  · change 2*k < 16*B
    omega
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact SizeOK.pair_iff.mpr ⟨nat_size hB (h i).1,nat_size hB (h i).2⟩

private theorem integerParts_le (z : ℤ) : (integerParts z).1≤z.natAbs ∧ (integerParts z).2≤z.natAbs := by
  unfold integerParts
  split
  · rename_i h
    have h₁ := Int.toNat_of_nonneg h
    have h₂ := Int.natAbs_of_nonneg h
    change z.toNat≤z.natAbs ∧ 0≤z.natAbs
    omega
  · rename_i h
    have h' : 0≤-z := by omega
    have h₁ := Int.toNat_of_nonneg h'
    have h₂ : ((-z).natAbs:ℤ)=-z := Int.natAbs_of_nonneg h'
    rw [Int.natAbs_neg] at h₂
    change 0≤z.natAbs ∧ (-z).toNat≤z.natAbs
    omega

private theorem signedArray_size {B k : ℕ} (hB : 0 < B) (hk : k ≤ 4*B) (v : Vector ℤ k)
    (h : ∀ i : Fin k,v[i.val].natAbs ≤ B) :
    SizeOK (16*B) (List.ofFn fun i : Fin k => integerParts v[i.val]) :=
  pairArray_size hB hk _ (fun i =>
    ⟨(integerParts_le v[i.val]).1.trans (h i),(integerParts_le v[i.val]).2.trans (h i)⟩)

private theorem frac_size {W : ℕ} (f : Fraction) (h : f.Fits W) :
    SizeOK (16*2^W) (encodeFraction f) :=
  SizeOK.pair_iff.mpr ⟨nat_size (by positivity) h.num,nat_size (by positivity) h.den⟩

-- Sketch: All primitive static arrays are canonical integer
-- encodings of the declared source vectors. The original
-- endpoint records read finite vertex indices.
theorem sourceEnv_size {b : P.Setup} {S : ℕ} {c : P.FiniteCursor} {W : ℕ}
    (h : SourceFits P b S c W) :
    SizeOK (16*2^W) (sourceEnv P b.data b.ell S) := by
  let B := 2^W
  have hB : 0 < B := by unfold B; positivity
  have hn : P.n ≤ B := h.vertices
  have hm : P.redEdges ≤ B := h.edges
  have horig : P.m ≤ B := by have he : P.m≤P.redEdges := by unfold BlockFlow.MaxFlow.Input.redEdges; omega
                             exact he.trans hm
  have hg : SizeOK (16*B) (ArcRowsWords.sourceInput b.data.graph) := by
    unfold ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
    refine SizeOK.pair_iff.mpr ⟨nat_size hB hn,SizeOK.pair_iff.mpr ⟨nat_size hB hm,?_⟩⟩
    apply pairArray_size hB (by omega)
    intro e
    exact ⟨(b.data.graph.graph.src e).isLt.le.trans hn,(b.data.graph.graph.dst e).isLt.le.trans hn⟩
  have hD := signedArray_size hB (by omega : P.n ≤ 4*B) b.data.demand h.demand
  have hL := signedArray_size hB (by omega : P.redEdges ≤ 4*B) b.data.lower h.lower
  have hU := signedArray_size hB (by omega : P.redEdges ≤ 4*B) b.data.upper h.upper
  have hC := signedArray_size hB (by omega : P.redEdges ≤ 4*B) b.data.cost h.cost
  have hroot : P.s.val ≤ B := P.s.isLt.le.trans hn
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hg,SizeOK.pair_iff.mpr
    ⟨nat_size hB h.denom,SizeOK.pair_iff.mpr ⟨hD,SizeOK.pair_iff.mpr ⟨hL,SizeOK.pair_iff.mpr ⟨hU,hC⟩⟩⟩⟩⟩,
    SizeOK.pair_iff.mpr ⟨nat_size hB h.bits,SizeOK.pair_iff.mpr ⟨nat_size hB h.scale,
      SizeOK.pair_iff.mpr ⟨nat_size hB hroot,nat_size hB horig⟩⟩⟩⟩

-- Sketch: Concatenated point intervals retain the original
-- field bounds, and their packed payload lengths at most
-- six times the common source dimension allowance.
theorem point_size {b : P.Setup} {S : ℕ} {c : P.FiniteCursor} {W : ℕ}
    (h : SourceFits P b S c W) :
    SizeOK (16*2^W) (encodePoint c.point) := by
  let B := 2^W
  have hB : 0 < B := by unfold B; positivity
  have hn : P.n ≤ B := h.vertices
  have hm : P.redEdges ≤ B := h.edges
  refine SizeOK.pair_iff.mpr ⟨natArray_size hB (by omega) (primalRead c.point) ?_,
    pairArray_size hB (by omega) (priceRead c.point) ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro e
      have hh := h.point.1 (.inl e)
      change c.point.flow[e.val]≤B at hh
      simpa only [primalRead,Fin.addCases_left] using hh
    · intro e
      refine Fin.addCases ?_ ?_ e
      · intro j
        have hh := h.point.1 (.inr (.inl j))
        change c.point.slack[j.val]≤B at hh
        simpa only [primalRead,Fin.addCases_right,Fin.addCases_left] using hh
      · intro j
        have hh := h.point.1 (.inr (.inr j))
        change c.point.load[j.val]≤B at hh
        simpa only [primalRead,Fin.addCases_right] using hh
  · have fit (a : Parts) (ha : magnitude a ≤ B) : a.1 ≤ B ∧ a.2 ≤ B := by unfold magnitude at ha; omega
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro v
      apply fit
      simpa only [priceRead,Fin.addCases_left,PointData.priceNum,B] using h.point.2 (.inl v)
    · intro e
      refine Fin.addCases ?_ ?_ e
      · intro j
        apply fit
        simpa only [priceRead,Fin.addCases_right,Fin.addCases_left,PointData.priceNum,B] using h.point.2 (.inr (.inl j))
      · intro j
        apply fit
        simpa only [priceRead,Fin.addCases_right,PointData.priceNum,B] using h.point.2 (.inr (.inr j))

-- Sketch: The exact retained fractions need two words per
-- penalty coordinate. Their source width is already maintained
-- by the physical stage invariant.
theorem stage_size {b : P.Setup} {S : ℕ} {c : P.FiniteCursor} {W : ℕ}
    (h : SourceFits P b S c W) :
    SizeOK (16*2^W) (encodeStage c.stage) := by
  let B := 2^W
  have hB : 0 < B := by unfold B; positivity
  have hm : P.redEdges ≤ B := h.edges
  refine SizeOK.pair_iff.mpr ⟨frac_size c.stage.tau h.stage.1,SizeOK.pair_iff.mpr
    ⟨pairArray_size hB (by omega) _ (fun e => ⟨(h.stage.2.1 e).num,(h.stage.2.1 e).den⟩),
      pairArray_size hB (by omega) _ (fun e => ⟨(h.stage.2.2 e).num,(h.stage.2.2 e).den⟩)⟩⟩

/-- All actual source interface words and packed lengths fit
the uniform boundary machine layout cap. -/
-- Sketch: Combine the exact static, flat point, exact stage
-- and public phase counter envelopes.
theorem source_size {b : P.Setup} {S : ℕ} {c : P.FiniteCursor} {W : ℕ}
    (h : SourceFits P b S c W) :
    SizeOK (16*2^W) (sourceInput P b S c) := by
  have htag : phaseTag c.phase ≤ 2^W := by
    cases c.phase <;> simp [phaseTag]
    exact Nat.one_le_pow _ _ (by decide)
  exact SizeOK.pair_iff.mpr ⟨sourceEnv_size P h,SizeOK.pair_iff.mpr
    ⟨SizeOK.pair_iff.mpr ⟨nat_size (by positivity) htag,SizeOK.pair_iff.mpr
      ⟨nat_size (by positivity) h.phase,nat_size (by positivity) h.remaining⟩⟩,
      SizeOK.pair_iff.mpr ⟨point_size P h,stage_size P h⟩⟩⟩

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
