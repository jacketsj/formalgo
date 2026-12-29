import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderRegion
import Engine.StructuralWordWork
import BlockFlow.Impl.Finite.Serialization.PayloadHeaderPublic

/-! Packed header storage and actual checked serializer work.
The bounds use only raw array dimensions, so every permitted
source builder reply is covered before any numerical retry. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.HeaderGuard
open Engine Engine.Library Engine.FixedGrid.Storage Formalgo Formalgo.Lib.IR BlockFlow.Impl
open BlockFlow.Impl.Finite.Serialization MachineKit.Control

variable {N p q : ℕ} (d : SysData ℚ N p q) (f : FCoefs ℚ N) (s : HeaderWords.Scalars)

-- Sketch: The header prepends twenty-four scalar words to
-- the actual sparse payload, whose exact length is already
-- computed by the packed payload theorem.
theorem packed_span : (Code.encode (Value:=ℕ) (s,PayloadWords.pack d f)).length=
    32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d := by
  have h := PayloadWords.pack_words_length d f (HeaderWords.grid s)
  change ([HeaderWords.grid s]++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length=_ at h
  rw [List.length_append,List.length_singleton] at h
  change (Code.encode (Value:=ℕ) s++Code.encode (Value:=ℕ) (PayloadWords.pack d f)).length=_
  rw [List.length_append]
  have hs : (Code.encode (Value:=ℕ) s).length=24 := rfl
  omega

-- Sketch: Every word in the actual payload and scalar
-- header is charged once by the metric scan.
theorem packed_guard_work (B : ℕ) : work ((s,PayloadWords.pack d f),B)≤
    4*(32+4*p+11*q+7*PayloadWords.columnCells d+4*PayloadWords.rowCells d) := by
  have h := StructuralWordWork.Bounded.scan (s,PayloadWords.pack d f)
  rw [packed_span d f s] at h
  exact h

-- Sketch: The physical width guard is precisely the input
-- metric comparison at the supplied scalar cap.
theorem accepted_metric (x : PayloadHeader.Input) (W : ℕ) (h : ok (x,2^W)=1) : inputMetric x≤2^W := by
  unfold ok at h
  dsimp only at h
  rw [RawMetricPlan.metric_eq] at h
  split at h
  · assumption
  · contradiction

-- Sketch: The explicit serializer allowance is linear in the
-- actual column/row counts and the logarithmic scanned metric.
theorem packed_serializer_work (W : ℕ) (h : inputMetric (s,PayloadWords.pack d f)≤2^W) :
    PayloadHeader.work (s,PayloadWords.pack d f)≤
      (PayloadWords.columnCells d+p+PayloadWords.rowCells d+q)*(64*(W+3)+3)+
      2*(W+1)+512*(W+2)+19 := by
  have hlog := (Nat.log_mono_right (b:=2) h).trans_eq (Nat.log_pow (by decide) W)
  rw [←Nat.log2_eq_log_two] at hlog
  unfold PayloadHeader.work PayloadHeader.request
  dsimp only
  rw [PayloadWords.pack_count]
  have hm := Nat.mul_le_mul_left (PayloadWords.columnCells d+p+PayloadWords.rowCells d+q)
    (show 64*((inputMetric (s,PayloadWords.pack d f)).log2+1+2)+3≤64*(W+3)+3 by omega)
  omega

-- Sketch: The serializer retains the row count array from
-- the packed payload and maps only its fixed-width entries.
theorem packed_retry_rows : (PayloadHeader.build (s,PayloadWords.pack d f)).1.1.2.1.1.length=q := by
  unfold PayloadHeader.build HeaderWords.build PayloadHeader.request PayloadWords.build
  dsimp only
  simp [PayloadWords.pack,Engine.Segments.countEncode]

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.HeaderGuard
