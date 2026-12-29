import BlockFlow.Impl.Finite.Serialization.CheckedPrepare
import BlockFlow.Impl.Finite.OwnedWord
import BlockFlow.Impl.Finite.Serialization.PayloadHeaderWord

/-! The actual raw header check funds the compiled serializer,
including its complete primitive input launch. The compiler's
total cost is a constant multiple of the pre-execution allowance
already charged by the finite guarded callback. -/

namespace BlockFlow.Impl.Finite.Serialization
open Engine Engine.FixedGrid.Storage BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Outer BlockFlow.Ipm.Driver
open Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable

variable {N p q : ℕ}

/-- Exact primitive encoded length of the actual raw header. -/
-- Sketch: The scalar frame has 24 words, and the sparse payload's
-- fixed record widths give its existing exact length formula.
theorem rawHeader_words_length (d : SysData ℚ N p q) (f : FCoefs ℚ N)
    (ell a : ℕ) (u : SettingsData) :
    (words (rawHeaderPlan d f ell a u).value).length =
      32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d := by
  let x := (rawHeaderPlan d f ell a u).value
  have h := PayloadWords.pack_words_length d f (HeaderWords.grid x.1)
  change ([HeaderWords.grid x.1]++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length = _ at h
  rw [List.length_append,List.length_singleton] at h
  change (Code.encode (Value:=ℕ) x.1++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length = _
  have hh : (Code.encode (Value:=ℕ) x.1).length=24 := rfl
  rw [List.length_append,hh]
  omega

/-- Whenever the actual raw guard passes, the full compiled
header budget is bounded by twice the corresponding local
structural plus integer allowance. -/
-- Sketch: The raw complete input's metric bounds its logarithm.
-- Pay for the fixed additional bit in the serializer certificate,
-- and include the exact primitive input length.
theorem rawHeader_total (d : SysData ℚ N p q) (f : FCoefs ℚ N)
    (ell a W : ℕ) (u : SettingsData)
    (hc : (checkMetricPlan (rawHeaderPlan d f ell a u).value W).value=true) :
    total PayloadHeader.work (rawHeaderPlan d f ell a u).value ≤
      2*((checkedHeaderBill d ell a W u).structural+(checkedHeaderBill d ell a W u).integer) := by
  let x := (rawHeaderPlan d f ell a u).value
  let C := PayloadWords.columnCells d+PayloadWords.rowCells d+p+q
  have hm := (checkMetricPlan_ok x W).mp hc
  have hlog := Nat.log_mono_right (b:=2) hm
  rw [←Nat.log2_eq_log_two,←Nat.log2_eq_log_two,Nat.log2_two_pow] at hlog
  have hcount : PayloadWords.count (PayloadHeader.request x)=C := by
    have h := PayloadWords.pack_count d f (HeaderWords.grid x.1)
    change PayloadWords.count (PayloadHeader.request x) =
      PayloadWords.columnCells d+p+PayloadWords.rowCells d+q at h
    rw [h]
    unfold C
    omega
  have hw : PayloadHeader.work x ≤ C*(64*(W+3)+3)+2*(W+1)+512*(W+2)+19 := by
    unfold PayloadHeader.work
    rw [hcount]
    dsimp only
    have hp : C*(64*((inputMetric x).log2+1+2)+3) ≤ C*(64*(W+3)+3) :=
      Nat.mul_le_mul_left C (by omega)
    omega
  have hprod : C*(64*(W+3)+3) ≤ 2*(C*(64*(W+2)+3)) := by
    calc
      _ ≤ C*(2*(64*(W+2)+3)) := Nat.mul_le_mul_left C (by omega)
      _ = _ := by ring
  unfold total
  rw [rawHeader_words_length]
  change PayloadHeader.work x + (32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d)+1 ≤ _
  have hbill : (checkedHeaderBill d ell a W u).integer ≥ C*(64*(W+2)+3)+2*W+512*(W+1)+19 := by
    change 2*((106*cutDegree a+3286)*ell)+1+2*u.trial.bits+1+6+
      (PayloadWords.columnCells d+p+PayloadWords.rowCells d+q)*(64*(W+2)+3)+2*W+512*(W+1)+19 ≥ _
    rw [show C=PayloadWords.columnCells d+p+PayloadWords.rowCells d+q by unfold C; omega]
    omega
  have hstruct : (checkedHeaderBill d ell a W u).structural ≥
      5*(32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d)+5 := by
    change rawPackBill d+6+(5*(32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d)+2*W+5) ≥ _
    omega
  omega

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 2000000 in
/-- One common compiled serializer implements every actually
passing header check, with the exact source header and its
pre-execution funded machine time. -/
-- Sketch: Use the checked machine certificate at the actually
-- packed primitive input, and transfer its output by the guard.
theorem guardedHeader_word :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC)
      (prog : TDAlgorithm BlockFlow.Impl.Finite.AttemptSpec.Instruction PC PayloadHeader.Input Retry.Header),
      ∀ {N p q : ℕ} (d : SysData ℚ N p q) (f : FCoefs ℚ N) (ell a W : ℕ) (u : SettingsData),
        let x := (rawHeaderPlan d f ell a u).value
        (checkMetricPlan x W).value=true →
        (∃ hdr, Outputs prog (tdWordRAM wordArithmetic) x hdr ∧
          (headerChecked d f ell a W u).value=some hdr) ∧
        ∃ t ≤ C*(2*((checkedHeaderBill d ell a W u).structural+
          (checkedHeaderBill d ell a W u).integer)), HaltsWithin prog (tdWordRAM wordArithmetic) x t := by
  obtain ⟨C,PC,inst,prog,hs,ht⟩ := PayloadHeader.compiled
  refine ⟨C,PC,inst,prog,?_⟩
  intro N p q d f ell a W u x hc
  obtain ⟨hdr,hout,he⟩ := hs x
  constructor
  · refine ⟨hdr,hout,?_⟩
    rw [he]
    unfold headerChecked
    change (if (checkMetricPlan x W).value then _ else _ :
      FiniteMeter (Option Retry.Header)).value=some (PayloadHeader.build x)
    rw [if_pos hc]
  · exact ⟨_,Nat.mul_le_mul_left C (rawHeader_total d f ell a W u hc),ht x⟩

end BlockFlow.Impl.Finite.Serialization
