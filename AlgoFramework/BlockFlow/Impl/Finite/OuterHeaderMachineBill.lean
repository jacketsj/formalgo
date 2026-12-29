import BlockFlow.Impl.Finite.OuterNumericalGuards
import BlockFlow.Impl.Finite.OuterGuardedBill

/-! Uniform machine-header bill on every actual bounded family,
including families whose numerical header or later retry is
rejected. Only the sparse record and public count envelopes
enter this cost transfer. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid.Storage BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.Impl.Runtime

variable (P : Input)

/-- On every actual bounded family, the compiled header serializer's
local bill is covered by the already public numerical preparation
allowance, independently of whether the retry check passes. -/
-- Sketch: Substitute the actual returned builder-record capacity,
-- family count and prechecked settings digits into the raw header bill.
theorem familyHeader_bill (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hbits : b.ell=scaleBits P.decisionScale) (hf : P.FamilyWithin b f)
    (u : SettingsData) (hu : u.trial.bits ≤ digitCap a b.ell)
    {z} (hz : BuildRat.build (P.familyInput b S a c q f.rows)=some z) :
    checkedHeaderBill z.value.1 b.ell a (serializerWidth a b.ell g) u ≤
      P.numericalPrepBill b.ell a g := by
  obtain ⟨hc,hvol⟩ := P.familyWithin_caps b hbits f hf
  have hr := (P.familyBuild_records b S a c q f.rows hz).trans
    (P.familyInput_capacity b S a c q f (112*b.ell) hvol)
  let C := P.familyCapacity (112*b.ell)
  let col := PayloadWords.columnCells z.value.1
  let row := PayloadWords.rowCells z.value.1
  let p := f.count+P.redEdges
  let p' := P.familyCountCap b.ell+P.redEdges
  let q' := P.redEdges+(P.redEdges+P.redEdges)
  let W := serializerWidth a b.ell g
  have hC : col+row≤C := hr
  have hp : p≤p' := by unfold p p'; omega
  have hm := Nat.mul_le_mul_right (64*(W+2)+3) (show col+p+row+q'≤C+p'+q' by omega)
  unfold checkedHeaderBill numericalPrepBill rawPackBill
  dsimp only
  refine ⟨?_,Nat.zero_le _,?_⟩
  · change 20*(1+p+q'+col+row)+6+(5*(32+4*p+11*q'+7*col+4*row)+2*W+5) ≤
      buildReserve P.n P.redEdges P.redEdges P.redEdges (P.familyCountCap b.ell) (112*b.ell)+
        20*(1+p'+q'+C)+6+5*(32+4*p'+11*q'+7*C)+2*W+5+_
    omega
  · change 2*((106*cutDegree a+3286)*b.ell)+1+2*u.trial.bits+1+6+
      (col+p+row+q')*(64*(W+2)+3)+2*W+512*(W+1)+19 ≤
        2*((106*cutDegree a+3286)*b.ell)+1+2*digitCap a b.ell+1+6+
        (C+p'+q')*(64*(W+2)+3)+2*W+512*(W+1)+19
    omega

end BlockFlow.MaxFlow.Input
