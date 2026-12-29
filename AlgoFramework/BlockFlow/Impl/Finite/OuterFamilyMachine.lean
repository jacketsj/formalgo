import BlockFlow.Impl.Finite.OuterHeaderMachineBill

/-! Actual numerical family calls linked to the compiled header
and owned-retry regions. Each region is selected once and used
uniformly at every threshold, phase, observed cut family and tape.
A rejected raw header executes no serializer; a rejected retry
check executes no retry program. The passing-region certificates
do not require a valid cut-quality or IPM hypothesis. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.FixedGrid.Storage BlockFlow.Gen BlockFlow.Impl
open BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open Formalgo MachineKit.Control MachineKit.Portable

variable (P : Input)

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
/-- One common compiled header program realizes every actual
passing family-header preparation. Its local uniform bound is
the public numerical preparation allowance. -/
-- Sketch: Extract the exact raw builder output and passing
-- metric test, then specialize the compiled header law using
-- the actual sparse family record bound.
theorem familyHeader_word :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (prog : TDAlgorithm AttemptSpec.Instruction PC PayloadHeader.Input Retry.Header),
      ∀ (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
        (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
        (u : SettingsData) (h : Retry.Header),
        b.ell=scaleBits P.decisionScale → P.FamilyWithin b f →
        u.trial.bits ≤ digitCap a b.ell →
        (prepareChecked (P.familyInput b S a c q f.rows) b.ell a (serializerWidth a b.ell g) u).value=some h →
        ∃ z, BuildRat.build (P.familyInput b S a c q f.rows)=some z ∧
          let x := (rawHeaderPlan z.value.1 z.value.2 b.ell a u).value
          Outputs prog (tdWordRAM wordArithmetic) x h ∧
          ∃ t ≤ C*(2*((P.numericalPrepBill b.ell a g).structural+
            (P.numericalPrepBill b.ell a g).integer)), HaltsWithin prog (tdWordRAM wordArithmetic) x t := by
  obtain ⟨C,PC,inst,prog,hword⟩ := guardedHeader_word
  refine ⟨C,PC,inst,prog,?_⟩
  intro b S a g c q f u h hbits hf hu hh
  obtain ⟨z,hz,hc,he⟩ := prepareChecked_guards _ _ _ _ _ _ hh
  obtain ⟨⟨hdr,hout,hval⟩,t,ht,hrun⟩ := hword z.value.1 z.value.2 b.ell a
    (serializerWidth a b.ell g) u hc
  have heq : hdr=h := by
    unfold headerChecked at hval
    rw [if_pos hc] at hval
    exact (Option.some.inj hval).symm.trans he.symm
  have hw := P.familyHeader_bill b S a g c q f hbits hf u hu hz
  refine ⟨z,hz,heq ▸ hout,t,?_,hrun⟩
  exact ht.trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_left 2 (Nat.add_le_add hw.1 hw.2.2)))

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
/-- One common compiled retry machine realizes every actual
prepared family call on its observed tape. Its returned buffer
satisfies the raw checked width even when the family or tape is
mathematically inaccurate, and its physical readout agrees
exactly with the source controller. -/
-- Sketch: Extract the positive retry guard from the retained
-- prepared call, then use the exact machine output for the
-- same sparse integer readout. Length bounds pay for the launch.
theorem familyRetry_word :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (prog : AttemptSpec.RetryMachine PC),
      ∀ (b : P.Setup) (S a g : ℕ) (c : P.FiniteCursor)
        (q : PointData P.n P.redEdges P.redEdges) {L : ℕ}
        (rows : Vector (List (Fin (P.n+P.redEdges))) L) (v : P.CheckedCall L)
        (xs : List (Fin 2)),
        0<b.ell → (P.checkedFamilyPrepare b S a g c q rows).value=some v →
        xs.length=tapeSize b.ell a v.settings →
        let x : Retry.Input := (v.header,(a+15)*b.ell,v.settings.trial.K*2*v.settings.trial.bits,xs.map Fin.val)
        (∃ y, Outputs prog (tdWordRAM wordArithmetic) x y ∧
          (preparedRun q v.input S b.ell a v.settings v.header xs).value =
            (readout q v.input S v.header.1.2.1.1 v.settings.param y).value ∧
          ∀ z, AttemptSpec.readFlag y=some z → CoordinatesWithin (2^(localCoeff a*b.ell)) z) ∧
        ∃ t ≤ C*(2*retryCap a b.ell (P.n+P.redEdges)+tapeCap a b.ell (P.n+P.redEdges)+4),
          HaltsWithin prog (tdWordRAM wordArithmetic) x t := by
  obtain ⟨C,PC,inst,prog,hword⟩ := Retry.guardedRetry_word
  refine ⟨C,PC,inst,prog,?_⟩
  intro b S a g c q L rows v xs he hv hl x
  have hcheck := (P.checkedFamilyPrepare_guards b S a g c q rows v hv).2.2.2
  have htape := (P.checkedFamilyPrepare_limits b S a g c q rows v hv).1
  have hr : 0<(a+15)*b.ell := Nat.mul_pos (by omega) he
  obtain ⟨⟨y,hout,hy,hcoord⟩,t,ht,hrun⟩ := hword v.header ((a+15)*b.ell)
    (v.settings.trial.K*2*v.settings.trial.bits) v.settings.geom.mass (localCoeff a*b.ell)
    (retryCap a b.ell (P.n+P.redEdges)) (xs.map Fin.val) hcheck hr
  constructor
  · refine ⟨y,hout,?_,hcoord⟩
    rw [hy]
    rfl
  · refine ⟨t,ht.trans (Nat.mul_le_mul_left C ?_),hrun⟩
    rw [List.length_map,hl]
    omega

end BlockFlow.MaxFlow.Input
