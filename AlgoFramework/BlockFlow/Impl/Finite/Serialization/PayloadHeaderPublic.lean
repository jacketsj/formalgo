import BlockFlow.Impl.Finite.Serialization.PayloadHeader
import BlockFlow.Impl.Finite.Serialization.PayloadWordsPublic
import BlockFlow.Impl.Settings.PlanWidth

/-! Public width specialization for the composed rational payload and
header serializer. Existing exact settings widths feed the raw
configuration without additional numerical assumptions. -/

namespace BlockFlow.Impl.Finite.Serialization.HeaderWords
open Engine BlockFlow.Impl.Settings

structure PackWidth (cap ell k g n : Nat) (z : SettingsData) (w : Nat) : Prop where
  cap : NatFits cap w
  ell : NatFits ell w
  k : NatFits k w
  g : NatFits g w
  grid : NatFits n w
  settings : z.Fits w

theorem pack_fits {cap ell k g n w : Nat} {z : SettingsData}
    (h : PackWidth cap ell k g n z w) :
    WordMetric.Fits (2 ^ w) (pack cap ell k g n z) := by
  have ht {a : Nat} (ha : a ≤ w) : a ≤ 2 ^ w :=
    ha.trans Nat.lt_two_pow_self.le
  refine WordMetric.prod ?_ (WordMetric.prod ?_ (WordMetric.prod ?_ ?_))
  · exact WordMetric.prod (WordMetric.nat h.grid)
      (WordMetric.prod (WordMetric.nat h.ell)
        (WordMetric.prod (WordMetric.nat h.k)
          (WordMetric.prod (WordMetric.nat h.g) (WordMetric.nat h.cap))))
  · exact WordMetric.prod (Fraction.words_fits h.settings.param.mu)
      (WordMetric.prod (Fraction.words_fits h.settings.param.h)
        (Fraction.words_fits h.settings.param.eta))
  · exact WordMetric.prod (WordMetric.nat h.settings.geom.N)
      (WordMetric.prod (WordMetric.nat h.settings.geom.p)
        (WordMetric.prod (WordMetric.nat h.settings.geom.q)
          (WordMetric.prod (WordMetric.nat h.settings.geom.U)
            (WordMetric.prod (WordMetric.nat h.settings.geom.mass)
              (WordMetric.prod (Fraction.words_fits h.settings.geom.lo)
                (Fraction.words_fits h.settings.geom.hi))))))
  · exact WordMetric.prod (WordMetric.nat (ht h.settings.trial.bits))
      (WordMetric.prod (WordMetric.nat (ht h.settings.trial.up))
        (WordMetric.prod (WordMetric.nat (ht h.settings.trial.down))
          (WordMetric.nat h.settings.trial.K)))

end BlockFlow.Impl.Finite.Serialization.HeaderWords

namespace BlockFlow.Impl.Finite.Serialization.PayloadHeader
open Engine BlockFlow.Impl.Settings Formalgo.Lib.IR

variable {N p q : Nat} {d : SysData ℚ N p q} {f : FCoefs ℚ N}
variable {cap ell k g n w : Nat} {z : SettingsData}

theorem pack_fits (hp : PayloadWords.PackWidth d f n w)
    (hz : HeaderWords.PackWidth cap ell k g n z w) :
    WordMetric.Fits (2 ^ w) (HeaderWords.pack cap ell k g n z, PayloadWords.pack d f) :=
  WordMetric.prod (HeaderWords.pack_fits hz)
    ((WordMetric.prod_iff _ _ _).mp (PayloadWords.pack_fits hp)).2

/-- Every encoded word fits the public width and the total number of
words requires at most six additional bits. -/
theorem pack_metric_le (hp : PayloadWords.PackWidth d f n w)
    (hz : HeaderWords.PackWidth cap ell k g n z w) :
    inputMetric (HeaderWords.pack cap ell k g n z, PayloadWords.pack d f) ≤ 2 ^ (w + 6) := by
  apply WordMetric.metric_le
  · intro a ha
    exact (pack_fits hp hz a ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have hlen := PayloadWords.pack_words_length d f n
    change ([n] ++ Formalgo.Code.encode (Value := Nat) (PayloadWords.pack d f)).length = _ at hlen
    rw [List.length_append, List.length_singleton] at hlen
    have hcard : (Formalgo.Code.encode (Value := Nat) (HeaderWords.pack cap ell k g n z)).length =
        24 := rfl
    change (Formalgo.Code.encode (Value := Nat) (HeaderWords.pack cap ell k g n z) ++
      Formalgo.Code.encode (Value := Nat) (PayloadWords.pack d f)).length ≤ _
    rw [List.length_append, hcard, Nat.pow_add]
    have h₁ := hp.prices
    have h₂ := hp.blocks
    have h₃ := hp.columns
    have h₄ := hp.rows
    have hw : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    omega

theorem pack_work_le (hp : PayloadWords.PackWidth d f n w)
    (hz : HeaderWords.PackWidth cap ell k g n z w) :
    work (HeaderWords.pack cap ell k g n z, PayloadWords.pack d f) ≤
      (PayloadWords.columnCells d + p + PayloadWords.rowCells d + q) *
        (64 * (w + 9) + 3) + 2 * (w + 7) + 512 * (w + 8) + 19 := by
  let x : Input := (HeaderWords.pack cap ell k g n z, PayloadWords.pack d f)
  have hm := Nat.log_mono_right (b := 2) (pack_metric_le hp hz)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hm
  change (inputMetric x).log2 ≤ w + 6 at hm
  have hc : PayloadWords.count (request x) =
      PayloadWords.columnCells d + p + PayloadWords.rowCells d + q :=
    PayloadWords.pack_count d f n
  change work x ≤ _
  unfold work
  rw [hc]
  dsimp only
  have hprod := Nat.mul_le_mul_left (PayloadWords.columnCells d + p + PayloadWords.rowCells d + q)
    (show 64 * ((inputMetric x).log2 + 1 + 2) + 3 ≤ 64 * (w + 9) + 3 by omega)
  omega

end BlockFlow.Impl.Finite.Serialization.PayloadHeader
