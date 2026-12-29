import BlockFlow.Impl.Finite.OuterGuardedFamily
import BlockFlow.Impl.Finite.OuterCheckedPrepWork
import BlockFlow.Impl.Finite.OuterFamilyVolumeWidth

/-! Uniform numerical work bill using the actual hierarchy's
all-reply sparse-family envelope. Structural and rational counts
are linear in degree-weighted family volume. The integer
serializer work is bounded before it runs, and the retry work
is bounded by its separate pre-execution cap. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.Approx.Level
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Runtime

variable (P : Input)

/-- All-path count and volume cap of the hierarchy at scale ell. -/
def familyCountCap (ell : ℕ) : ℕ := 112*ell*(P.n+P.redEdges)

/-- Complete public bound for builder, checked header and retry
pre-execution check, before drawing the first binary digit. -/
def numericalPrepBill (ell a g : ℕ) : FiniteWork :=
  let D := 112*ell
  let L := P.familyCountCap ell
  let m := P.redEdges
  let p := L+m
  let q := m+(m+m)
  let C := P.familyCapacity D
  let B := buildReserve P.n m m m L D
  let W := serializerWidth a ell g
  ⟨B+20*(1+p+q+C)+6+5*(32+4*p+11*q+7*C)+2*W+5+
    checkBill p q C (localCoeff a*ell),
    B,2*((106*cutDegree a+3286)*ell)+1+2*digitCap a ell+1+6+
      (C+p+q)*(64*(W+2)+3)+2*W+512*(W+1)+19⟩

/-- The static index and deterministic shape settings cost precede
the capped numerical preparation. -/
def familyPrepBill (ell a g : ℕ) : FiniteWork :=
  ⟨P.n+44*P.redEdges+13,0,1000000000000*(112*ell+Nat.clog 2 (a+1))⟩+
    P.numericalPrepBill ell a g

/-- Every emitted family at the public graph scale has the
explicit logarithmic count and weighted volume bound. -/
-- Sketch: Substitute the 112ell level-count bound into the
-- actual hierarchy's all-path family envelope.
theorem familyWithin_caps (b : P.Setup) (hbits : b.ell=scaleBits P.decisionScale)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f) :
    f.count ≤ P.familyCountCap b.ell ∧
    familyWeight (P.familyWeightAt b) f ≤ (112*b.ell)*(2*P.n+5*P.redEdges) := by
  have hD : levelCountBound (Online.bound b.ell) ≤ 112*b.ell := by
    rw [hbits]
    exact cutOverlap_le P.decisionScale_two_le
  exact ⟨hf.1.trans (Nat.mul_le_mul_right _ hD),hf.2.trans (Nat.mul_le_mul_right _ hD)⟩

/-- The checked numerical preparation, entered after the public
count guard, always fits its public work allowance at the actual
finite sparse input. -/
-- Sketch: Use the all-reply rational builder record count and
-- the pre-execution-capped serializer charge. Substitute the
-- actual sparse count and volume into the uniform work formulas.
theorem numericalPrepBill_valid (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hc : f.count ≤ P.familyCountCap b.ell)
    (hv : familyWeight (P.familyWeightAt b) f ≤ (112*b.ell)*(2*P.n+5*P.redEdges))
    (hbits : (settingsPlan a (P.familyShape b c f.count)).value.trial.bits ≤ digitCap a b.ell) :
    (P.checkedNumericalPrepare b a g (P.familyInput b S a c q f.rows)
      (settingsPlan a (P.familyShape b c f.count)).value).work ≤ P.numericalPrepBill b.ell a g := by
  let x := P.familyInput b S a c q f.rows
  let u := (settingsPlan a (P.familyShape b c f.count)).value
  let D := 112*b.ell
  let C := P.familyCapacity D
  have hr : ∀ z, BuildRat.build x=some z →
      PayloadWords.columnCells z.value.1+PayloadWords.rowCells z.value.1 ≤ C :=
    fun z hz => (P.familyBuild_records b S a c q f.rows hz).trans
      (P.familyInput_capacity b S a c q f D hv)
  have hw := P.checkedNumericalPrepare_work b a g x u C hr
  apply FiniteWork.le_trans hw
  have hB := P.familyInput_buildWork b S a c q f D hv
  have hR := P.familyInput_arithmeticWork b S a c q f D hv
  have hBc : buildReserve P.n P.redEdges P.redEdges P.redEdges f.count D ≤
      buildReserve P.n P.redEdges P.redEdges P.redEdges (P.familyCountCap b.ell) D := by
    unfold buildReserve; omega
  have hbld := hB.trans hBc
  have hrat := hR.trans hBc
  unfold checkedNumericalBill prepareBill numericalPrepBill checkBill
  dsimp only
  change Build.dataWorkFee x ≤ buildReserve P.n P.redEdges P.redEdges P.redEdges (P.familyCountCap b.ell) D at hbld
  change BuildRat.arithmeticFee x ≤ buildReserve P.n P.redEdges P.redEdges P.redEdges (P.familyCountCap b.ell) D at hrat
  refine ⟨?_,?_,?_⟩
  · change Build.dataWorkFee x+20*(1+(f.count+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges))+C)+6+
      5*(32+4*(f.count+P.redEdges)+11*(P.redEdges+(P.redEdges+P.redEdges))+7*C)+
      2*serializerWidth a b.ell g+5+
      (20*(1+2*(f.count+P.redEdges)+2*(P.redEdges+(P.redEdges+P.redEdges))+2*C)+2*(localCoeff a*b.ell)+101) ≤
      buildReserve P.n P.redEdges P.redEdges P.redEdges (P.familyCountCap b.ell) D+
      20*(1+(P.familyCountCap b.ell+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges))+C)+6+
      5*(32+4*(P.familyCountCap b.ell+P.redEdges)+11*(P.redEdges+(P.redEdges+P.redEdges))+7*C)+
      2*serializerWidth a b.ell g+5+
      (20*(1+2*(P.familyCountCap b.ell+P.redEdges)+2*(P.redEdges+(P.redEdges+P.redEdges))+2*C)+2*(localCoeff a*b.ell)+101)
    omega
  · change BuildRat.arithmeticFee x+0 ≤ _
    rw [Nat.add_zero]
    exact hrat
  · have hL : C+(f.count+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges)) ≤
      C+(P.familyCountCap b.ell+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges)) := by omega
    have h := Nat.mul_le_mul_right (64*(serializerWidth a b.ell g+2)+3) hL
    change 2*((106*cutDegree a+3286)*b.ell)+1+2*u.trial.bits+1+6+
      (C+(f.count+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges)))*(64*(serializerWidth a b.ell g+2)+3)+
      2*serializerWidth a b.ell g+512*(serializerWidth a b.ell g+1)+19+0 ≤
      2*((106*cutDegree a+3286)*b.ell)+1+2*digitCap a b.ell+1+6+
      (C+(P.familyCountCap b.ell+P.redEdges)+(P.redEdges+(P.redEdges+P.redEdges)))*(64*(serializerWidth a b.ell g+2)+3)+
      2*serializerWidth a b.ell g+512*(serializerWidth a b.ell g+1)+19
    change u.trial.bits ≤ _ at hbits
    omega

end BlockFlow.MaxFlow.Input
