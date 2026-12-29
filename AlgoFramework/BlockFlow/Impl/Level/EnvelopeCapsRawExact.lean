import BlockFlow.Impl.Level.EnvelopeCapsExact

/-! The extra raw matching magnitude cap is also exact.
Establish the natural exponent identity with an abstract table
first, then use the existing public exponent inequality. -/
namespace BlockFlow.Impl.Level.EnvelopeCaps

open Engine Engine.Library
open BlockFlow.Impl.CMGPrep

private theorem raw_tuple (z : EnvelopeWords.Base) (M W P E N H : Nat) :
    rawBits (z,M,W,P,E,N,H)=rawScaleBits z.2.2.2.2.2.1+M := rfl

theorem raw_source_eq (B r q : Nat) :
    rawBits (EnvelopeWords.source B r q)=rawMassBits B r q := by
  unfold EnvelopeWords.source rawMassBits
  apply raw_tuple

theorem source_raw_le (B r q : Nat) :
    rawBits (EnvelopeWords.source B r q) ≤ hierarchyWidthPolynomial B r q :=
  (raw_source_eq B r q).le.trans (rawMassBits_le_hierarchy B r q)

theorem source_fields (B r q C : Nat) (hC : 2^(hierarchyWidthPolynomial B r q) ≤ C) :
    output (EnvelopeWords.source B r q,C) =
      (EnvelopeWords.counts (EnvelopeWords.source B r q),
        2^(EnvelopeWords.fairMass (EnvelopeWords.source B r q)),
        2^(EnvelopeWords.fairGuard (EnvelopeWords.source B r q)),
        2^(rawBits (EnvelopeWords.source B r q)),2^(EnvelopeWords.hierarchy (EnvelopeWords.source B r q))) := by
  let z := EnvelopeWords.source B r q
  let H := hierarchyWidthPolynomial B r q
  have h : WordMetric.Fits H z := source_fits B r q
  refine exact_fields z C ?_ ?_ ?_ ?_
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (mass_le (z:=z) (H:=H) h)).trans hC
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (fair_le (z:=z) (H:=H) h)).trans hC
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (source_raw_le B r q)).trans hC
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (shared_le (z:=z) (H:=H) h)).trans hC

theorem output_source (B r q C : Nat) (hC : 2^(hierarchyWidthPolynomial B r q) ≤ C) :
    output (EnvelopeWords.output (B,r,q),C) =
      (EnvelopeWords.counts (EnvelopeWords.source B r q),
        2^(EnvelopeWords.fairMass (EnvelopeWords.source B r q)),
        2^(EnvelopeWords.fairGuard (EnvelopeWords.source B r q)),
        2^(rawBits (EnvelopeWords.source B r q)),2^(EnvelopeWords.hierarchy (EnvelopeWords.source B r q))) :=
  (congrArg (fun u => output (u,C)) (EnvelopeWords.output_source B r q)).trans (source_fields B r q C hC)

end BlockFlow.Impl.Level.EnvelopeCaps
