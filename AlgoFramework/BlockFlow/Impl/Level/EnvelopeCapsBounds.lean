import BlockFlow.Impl.Level.EnvelopeCaps
import BlockFlow.Impl.Level.EnvelopeMetric

/-! All four public exponent words are covered by the same
hierarchy envelope, so the clipped powers recover exact caps. -/
namespace BlockFlow.Impl.Level.EnvelopeCaps

open Engine Engine.Library
open BlockFlow.Impl.Fair BlockFlow.Impl.CMGPrep

/-- A covered input recovers every requested dyadic power. -/
theorem exact_fields (z : EnvelopeWords.Output) (C : Nat)
    (hm : 2^(EnvelopeWords.fairMass z) ≤ C)
    (hf : 2^(EnvelopeWords.fairGuard z) ≤ C)
    (hr : 2^(rawBits z) ≤ C) (hs : 2^(EnvelopeWords.hierarchy z) ≤ C) :
    output (z,C)=(EnvelopeWords.counts z,2^(EnvelopeWords.fairMass z),
      2^(EnvelopeWords.fairGuard z),2^(rawBits z),2^(EnvelopeWords.hierarchy z)) := by
  unfold output mass fair raw shared
  dsimp only
  rw [cappedPower_of_le hm,cappedPower_of_le hf,cappedPower_of_le hr,cappedPower_of_le hs]

theorem mass_le {z : EnvelopeWords.Output} {H : Nat} (h : WordMetric.Fits H z) :
    EnvelopeWords.fairMass z ≤ H := by
  have h1 := ((WordMetric.prod_iff H z.1 z.2).mp h).2
  exact (WordMetric.nat_iff _ _).mp ((WordMetric.prod_iff H z.2.1 z.2.2).mp h1).1

theorem fair_le {z : EnvelopeWords.Output} {H : Nat} (h : WordMetric.Fits H z) :
    EnvelopeWords.fairGuard z ≤ H := by
  have h1 := ((WordMetric.prod_iff H z.1 z.2).mp h).2
  have h2 := ((WordMetric.prod_iff H z.2.1 z.2.2).mp h1).2
  have h3 := ((WordMetric.prod_iff H z.2.2.1 z.2.2.2).mp h2).2
  exact (WordMetric.nat_iff _ _).mp ((WordMetric.prod_iff H z.2.2.2.1 z.2.2.2.2).mp h3).1

theorem shared_le {z : EnvelopeWords.Output} {H : Nat} (h : WordMetric.Fits H z) :
    EnvelopeWords.hierarchy z ≤ H := by
  have h1 := ((WordMetric.prod_iff H z.1 z.2).mp h).2
  have h2 := ((WordMetric.prod_iff H z.2.1 z.2.2).mp h1).2
  have h3 := ((WordMetric.prod_iff H z.2.2.1 z.2.2.2).mp h2).2
  have h4 := ((WordMetric.prod_iff H z.2.2.2.1 z.2.2.2.2).mp h3).2
  have h5 := ((WordMetric.prod_iff H z.2.2.2.2.1 z.2.2.2.2.2).mp h4).2
  exact (WordMetric.nat_iff _ _).mp
    ((WordMetric.prod_iff H z.2.2.2.2.2.1 z.2.2.2.2.2.2).mp h5).2

/-- The three caps consumed by the hierarchy preamble are exact
whenever their own exponent bounds are covered. The extra raw
mass cap can be interpreted independently. -/
theorem exact_used (z : EnvelopeWords.Output) (C : Nat)
    (hm : 2^(EnvelopeWords.fairMass z) ≤ C)
    (hf : 2^(EnvelopeWords.fairGuard z) ≤ C)
    (hs : 2^(EnvelopeWords.hierarchy z) ≤ C) :
    output (z,C)=(EnvelopeWords.counts z,2^(EnvelopeWords.fairMass z),
      2^(EnvelopeWords.fairGuard z),raw (z,C),2^(EnvelopeWords.hierarchy z)) := by
  unfold output mass fair shared
  dsimp only
  rw [cappedPower_of_le hm,cappedPower_of_le hf,cappedPower_of_le hs]

end BlockFlow.Impl.Level.EnvelopeCaps
