import BlockFlow.Impl.Fair.PairWords.CapsExact
import Engine.WordMetricRows

/-! Work and input metric of the physical runtime cap constructor.
All retained scalar words are included in the code length and
the cost charges both logarithm traversals and all guarded fractions. -/
namespace BlockFlow.Impl.Fair.PairWords.Caps

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Fair
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {m₀ E₀ B W N₀ k₀ K₀ w : Nat} {e : ℚ}
local notation "I" => sourceInput m₀ E₀ B W N₀ k₀ K₀ e

theorem log2_le_bits {a b : Nat} (h : a ≤ 2^b) : a.log2 ≤ b := by
  have hl := Nat.log_mono_right (b := 2) h
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  exact hl

theorem sourceWords_length : (words I).length=10 := rfl

theorem source_work_le (hm : m₀ ≤ 2^w) (hN : N₀ ≤ 2^w) :
    work I ≤ 100*W+4*B+10*w+400 := by
  have hm' := log2_le_bits hm
  have hN' := log2_le_bits hN
  have hg := log2_le_bits (sourceMass_le (B := B) hm)
  change 4*m₀.log2+2*N₀.log2+8*(2^W : Nat).log2+4*(sourceMass m₀ B).log2+
    3*FinalizeWords.fee (2^W)+100 ≤ _
  unfold FinalizeWords.fee Guard.work Guard.cap
  dsimp only
  rw [max_eq_right (Nat.pow_pos (by decide)),Nat.log2_two_pow]
  omega

theorem source_total_le (hm : m₀ ≤ 2^w) (hN : N₀ ≤ 2^w) :
    total work I ≤ 100*W+4*B+10*w+411 := by
  unfold total
  rw [sourceWords_length]
  have h := source_work_le (E₀ := E₀) (B := B) (W := W) (k₀ := k₀) (K₀ := K₀)
    (e := e) hm hN
  omega

theorem source_metric_le (hm : m₀ ≤ 2^w) (hN : N₀ ≤ 2^w)
    (hk : k₀ ≤ 2^w) (hK : K₀ ≤ 2^w) (hE : E₀ ≤ 2^w) (he : RatWidth w e)
    (hw : w ≤ W) (hB : B ≤ W) :
    inputMetric I ≤ 2^(W+4) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) hw
  have hf : WordMetric.Fits (2^W) I := by
    unfold sourceInput
    exact WordMetric.prod (WordMetric.nat (hm.trans h)) (WordMetric.prod
      (WordMetric.ratio (width_fits (he.mono hw)) le_rfl) (WordMetric.prod
        (WordMetric.nat (hE.trans h)) (WordMetric.prod
          (WordMetric.nat (Nat.pow_le_pow_right (by decide) hB)) (WordMetric.prod
            (WordMetric.nat le_rfl) (WordMetric.prod
              (WordMetric.nat (hN.trans h)) (WordMetric.prod
                (WordMetric.nat (hk.trans h)) (WordMetric.nat (hK.trans h))))))))
  apply WordMetric.metric_le
  · exact fun i hi => (hf i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · change (words I).length ≤ _
    rw [sourceWords_length,pow_add]
    have h1 : 1 ≤ 2^W := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Fair.PairWords.Caps
