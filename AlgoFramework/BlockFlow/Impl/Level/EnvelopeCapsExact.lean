import BlockFlow.Impl.Level.EnvelopeCapsBounds

/-! Exact consumed physical caps at the represented source
width table. The preamble retains only these three powers. -/
namespace BlockFlow.Impl.Level.EnvelopeCaps

open Engine Engine.Library

theorem source_used (B r q C : Nat) (hC : 2^(hierarchyWidthPolynomial B r q) ≤ C) :
    output (EnvelopeWords.source B r q,C) =
      (EnvelopeWords.counts (EnvelopeWords.source B r q),
        2^(EnvelopeWords.fairMass (EnvelopeWords.source B r q)),
        2^(EnvelopeWords.fairGuard (EnvelopeWords.source B r q)),
        raw (EnvelopeWords.source B r q,C),2^(EnvelopeWords.hierarchy (EnvelopeWords.source B r q))) := by
  let z := EnvelopeWords.source B r q
  let H := hierarchyWidthPolynomial B r q
  have h : WordMetric.Fits H z := source_fits B r q
  refine exact_used z C ?_ ?_ ?_
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (mass_le (z:=z) (H:=H) h)).trans hC
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (fair_le (z:=z) (H:=H) h)).trans hC
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (shared_le (z:=z) (H:=H) h)).trans hC

theorem output_used (B r q C : Nat) (hC : 2^(hierarchyWidthPolynomial B r q) ≤ C) :
    output (EnvelopeWords.output (B,r,q),C) =
      (EnvelopeWords.counts (EnvelopeWords.source B r q),
        2^(EnvelopeWords.fairMass (EnvelopeWords.source B r q)),
        2^(EnvelopeWords.fairGuard (EnvelopeWords.source B r q)),
        raw (EnvelopeWords.source B r q,C),2^(EnvelopeWords.hierarchy (EnvelopeWords.source B r q))) :=
  (congrArg (fun u => output (u,C)) (EnvelopeWords.output_source B r q)).trans (source_used B r q C hC)

end BlockFlow.Impl.Level.EnvelopeCaps
