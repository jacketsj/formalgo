import BlockFlow.Impl.Finite.StageWords.BoundaryWidth
import BlockFlow.Impl.Finite.StageWords.BoundaryWork
import BlockFlow.Impl.Finite.OuterPhysicalCursor
import BlockFlow.MaxFlow.GridDataRange

/-! Reachable physical completed-stage word bound. The exact
retained static reduction has its public dyadic integer range.
The point and unreduced fractions use the already established
all-reply cursor envelopes. The flat machine input therefore
has a uniform polynomial magnitude/length metric. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Boundary
open Formalgo Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings
open BlockFlow.Gen BlockFlow.Ipm.Driver MachineKit.Control

variable (P : BlockFlow.MaxFlow.Input)

/-- Common source-field exponent including the exit denominator,
its demand numerator, every live point and stage word. -/
def boundaryBits (a ell g : ℕ) : ℕ := pointBits a ell g+120*ell+16

private theorem natAbs_fit (z : ℤ) (W : ℕ) (h : |z|≤(2:ℤ)^W) : NatFits z.natAbs W := by
  unfold NatFits
  have hh : (z.natAbs:ℤ)≤((2:ℕ)^W:ℤ) := by
    simpa [Int.natCast_natAbs] using h
  exact_mod_cast hh

/-- Reachable cursor and actual stored exact grid data discharge
all source field-width obligations independently of a particular
outward test result. -/
-- Sketch: Convert the uniform integer grid range to natural
-- magnitude bounds. Widen the actual all-reply point and stage
-- envelopes, and use the public phase and countdown caps.
theorem sourceFits_public (F a g S : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0 < P.cap e)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a b.ell g c) (hS : NatFits S (g*b.ell)) :
    SourceFits P b S c (boundaryBits a b.ell g) := by
  let W := boundaryBits a b.ell g
  have hdata : BlockFlow.MaxFlow.Input.ExactGridData.Range P b.data ((2:ℤ)^b.ell) := by
    have hd := hb.grid
    rw [hb.bits] at hd
    have hh := BlockFlow.MaxFlow.Input.ExactGridData.Rep.range P hcap hF hd
    rwa [←hb.bits] at hh
  have hN : NatFits P.n b.ell := by
    unfold NatFits
    exact_mod_cast hdata.vertices
  have hM : NatFits P.redEdges b.ell := by
    unfold NatFits
    exact_mod_cast hdata.edges
  have hμ : NatFits b.data.denom (100*b.ell) := by
    unfold NatFits
    have h := hdata.denom
    rw [←pow_mul,Nat.mul_comm] at h
    exact_mod_cast h
  have hD (v : Fin P.n) : NatFits b.data.demand[v.val].natAbs (101*b.ell) := by
    have h := hdata.demand v
    rw [←pow_mul,Nat.mul_comm] at h
    exact natAbs_fit _ _ h
  have hL (e : Fin P.redEdges) : NatFits b.data.lower[e.val].natAbs 0 := by
    have h := hdata.lower e
    change b.data.lower[e.val]=0 at h
    simp [h,NatFits]
  have hU (e : Fin P.redEdges) : NatFits b.data.upper[e.val].natAbs b.ell := natAbs_fit _ _ (hdata.upper e)
  have hCost (e : Fin P.redEdges) : NatFits b.data.cost[e.val].natAbs 0 := natAbs_fit _ _ (by simpa [BlockFlow.Gen.BinaryRounding.vectorFn] using hdata.cost e)
  have hW : 101*b.ell≤W := by unfold W boundaryBits; omega
  have hscale : g*b.ell≤W := by
    unfold W boundaryBits pointBits publicWidth
    have h := Nat.le_add_left g (localCoeff a)
    have h' := Nat.mul_le_mul_right b.ell (show g≤localCoeff a+g+32 by omega)
    omega
  have hk : phaseIndex c.phase≤12*b.ell := by
    have hp := hc.1.2.2
    cases he : c.phase <;> simp [phaseIndex,he] at hp ⊢ <;> omega
  have hleft := hc.1.1
  have hk' : NatFits (phaseIndex c.phase) (4+b.ell) :=
    ((show NatFits 12 4 from by unfold NatFits; decide).mul (NatFits.self b.ell)).of_le hk
  have hl' : NatFits c.left (8+b.ell) :=
    ((show NatFits 169 8 from by unfold NatFits; decide).mul (NatFits.self b.ell)).of_le hleft
  have hs : c.stage.Fits (28*b.ell) := by
    apply hc.1.2.1.mono
    have hp := hc.1.2.2
    cases he : c.phase <;> simp only [BlockFlow.MaxFlow.Input.stageBits,he] at hp ⊢ <;> omega
  exact ⟨hN.mono (by omega),hM.mono (by omega),hμ.mono (by omega),
    fun v => (hD v).mono hW,fun e => (hL e).mono (by omega),fun e => (hU e).mono (by omega),
    fun e => (hCost e).mono (by omega),hS.mono hscale,(NatFits.self b.ell).mono (by omega),
    hk'.mono (by unfold boundaryBits; omega),hl'.mono (by unfold boundaryBits; omega),
    (P.physicalCursor_width a b.ell g c hc).mono (by unfold boundaryBits; omega),
    hs.mono (by omega)⟩

/-- Uniform physical packed-layout cap for the original static
data and any actual reachable finite cursor. -/
-- Sketch: Discharge the source-field bounds and apply the exact
-- flat row-layout size theorem.
theorem source_size_public (F a g S : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0 < P.cap e)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a b.ell g c) (hS : NatFits S (g*b.ell)) :
    SizeOK (16*2^(boundaryBits a b.ell g)) (sourceInput P b S c) :=
  source_size P (sourceFits_public P F a g S hF hcap b hb c hc hS)

/-- The complete encoded word metric has the same polynomial
magnitude envelope, with fixed extra framing bits. -/
-- Sketch: The row-layout metric theorem adds only the fixed
-- shape width of this primitive input type.
theorem source_metric_public (F a g S : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0 < P.cap e)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (c : P.FiniteCursor)
    (hc : P.PhysicalCursor a b.ell g c) (hS : NatFits S (g*b.ell)) :
    Formalgo.Lib.IR.inputMetric (sourceInput P b S c)≤2^(boundaryBits a b.ell g+12) := by
  have h := Layout.MetricBound.bound (source_size_public P F a g S hF hcap b hb c hc hS)
  have hh : Layout.width (A:=Input)≤256 := by decide
  calc
    _ ≤ Layout.width (A:=Input)*(16*2^(boundaryBits a b.ell g)) := h
    _ ≤ 256*(16*2^(boundaryBits a b.ell g)) := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [pow_add]; ring

/-- Public structural work at every represented source stage.
The estimate depends only on the static reduction dimensions
and the public common scale, even on a retry. -/
-- Sketch: Apply the same exact grid-data dimensions bound
-- used by the source-field width proof.
theorem source_work_public (F S : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0 < P.cap e)
    (b : P.Setup) (hb : BlockFlow.MaxFlow.Input.Setup.Rep P F b) (c : P.FiniteCursor) :
    work (sourceInput P b S c)≤4000*(b.ell+1)*(P.n+P.redEdges+1) := by
  have hdata : BlockFlow.MaxFlow.Input.ExactGridData.Range P b.data ((2:ℤ)^b.ell) := by
    have hd := hb.grid
    rw [hb.bits] at hd
    have hh := BlockFlow.MaxFlow.Input.ExactGridData.Rep.range P hcap hF hd
    rwa [←hb.bits] at hh
  exact source_work_le P b S c (by exact_mod_cast hdata.vertices) (by exact_mod_cast hdata.edges)

end BlockFlow.Impl.Finite.Outer.StageWords.Boundary
